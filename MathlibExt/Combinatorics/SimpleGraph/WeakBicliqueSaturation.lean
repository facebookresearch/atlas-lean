/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic.Ring

/-!
# Weak bisaturation in a complete bipartite host

We keep the two classes labeled: an edge is a pair, not an unordered pair of host vertices.
The lower bound uses polynomial interpolation on rectangles. A sum of one low-degree
polynomial per row and one per column is determined at a missing corner by the other entries.
-/

namespace SimpleGraph

open Finset Polynomial

variable {L R : Type*} [DecidableEq L] [DecidableEq R]

/-- **One labeled biclique completion.** In a bipartite host with classes $L, R$, add one
missing edge $(i, j)$ to the edge set. It must complete a rectangle with $a+1$ left and
$b+1$ right vertices: choose $a$ other rows and $b$ other columns, with all their cross
edges and all the other edges incident to the new corner already present. The parts may
not be interchanged.

Source: N. Alon, *An Extremal Problem for Sets with Applications to Graph Theory*,
[§3, p. 85](https://doi.org/10.1016/0097-3165(85)90048-2), for the part-respecting
one-edge step. The pair representation is used here. -/
@[expose] public def BicliqueStep (a b : ℕ) (E F : Finset (L × R)) : Prop :=
  ∃ (i : L) (j : R) (A : Finset L) (B : Finset R), (i, j) ∉ E ∧ F = insert (i, j) E ∧
    i ∉ A ∧ j ∉ B ∧ A.card = a ∧ B.card = b ∧
    (∀ x ∈ A, (x, j) ∈ E) ∧ (∀ y ∈ B, (i, y) ∈ E) ∧ ∀ x ∈ A, ∀ y ∈ B, (x, y) ∈ E

variable [Fintype L] [Fintype R]

/-- **Weak bisaturation with labeled parts.** A finite bipartite edge set is weakly
bisaturated for $K_{a+1, b+1}$ if a sequence of single missing-edge completions reaches the
complete bipartite host. An existing copy is allowed initially; a completed copy must use
the new edge. A full host needs no steps.

Source: N. Alon, *An Extremal Problem for Sets with Applications to Graph Theory*,
[§3, p. 85](https://doi.org/10.1016/0097-3165(85)90048-2), definition of weak bisaturation. -/
@[expose] public def IsWeaklyBisaturated (a b : ℕ) (E : Finset (L × R)) : Prop :=
  Relation.ReflTransGen (BicliqueStep a b) E univ

private noncomputable def label (T : Type*) [Fintype T] (x : T) : ℚ := (Fintype.equivFin T x).val
private lemma label_inj (T : Type*) [Fintype T] : Function.Injective (label T) := by
  intro x y eq; unfold label at eq
  apply (Fintype.equivFin T).injective; apply Fin.ext; exact_mod_cast eq

private noncomputable abbrev Poly (k : ℕ) := degreeLT ℚ k
private abbrev ev {k : ℕ} (p : Poly k) (z : ℚ) := (p : ℚ[X]).eval z

-- A linear combination of the values at k distinct nodes evaluates any polynomial of degree < k.
private lemma reconstruct {T : Type*} [Fintype T] (A : Finset T) (z : T) :
    ∃ c : T → ℚ, ∀ p : Poly A.card, ev p (label T z) = ∑ t ∈ A, c t * ev p (label T t) := by
  classical
  refine ⟨fun t => (Lagrange.basis A (label T) t).eval (label T z), fun p => ?_⟩
  have h := congrArg (Polynomial.eval (label T z))
    (Lagrange.eq_interpolate ((label_inj T).injOn (s := (A : Set T))) (mem_degreeLT.mp p.prop))
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, mul_comm] using h

private lemma zero_nodes {T : Type*} [Fintype T] (A : Finset T) {k} (p : Poly k) (hk : k ≤ A.card)
    (zero : ∀ t ∈ A, ev p (label T t) = 0) : p = 0 := by
  apply Subtype.ext; exact eq_zero_of_degree_lt_of_eval_index_eq_zero A (label_inj T).injOn
    (lt_of_lt_of_le (mem_degreeLT.mp p.prop) (by exact_mod_cast hk)) zero

-- Subtracting the interpolation of the other columns kills the row polynomial. What
-- remains is a column polynomial; its vanishing at the other rows forces this corner.
private lemma propagate {a b : ℕ} (p : L → Poly b) (q : R → Poly a)
    {E F : Finset (L × R)} (step : BicliqueStep a b E F)
    (zero : ∀ e ∈ E, ev (p e.1) (label R e.2) + ev (q e.2) (label L e.1) = 0) :
    ∀ e ∈ F, ev (p e.1) (label R e.2) + ev (q e.2) (label L e.1) = 0 := by
  obtain ⟨i, j, A, B, _, rfl, _, _, rfl, rfl, side, col, rect⟩ := step
  intro e he; rcases mem_insert.mp he with rfl | old
  · obtain ⟨w, h⟩ := reconstruct B j
    let diff : Poly A.card := q j - ∑ t ∈ B, w t • q t
    have val (x) : ev diff (label L x) = ev (q j) (label L x) -
        ∑ t ∈ B, w t * ev (q t) (label L x) := by
      simp [diff, ev, Polynomial.eval_finsetSum]
    have id (x) : ev (p x) (label R j) + ev (q j) (label L x) = ev diff (label L x) +
        ∑ t ∈ B, w t * (ev (p x) (label R t) + ev (q t) (label L x)) := by
      rw [h (p x), val]; simp only [mul_add, sum_add_distrib]; ring
    have zd : diff = 0 := zero_nodes A diff le_rfl (fun x hx => by
      have he := id x
      have all (t) (ht : t ∈ B) := zero (x, t) (rect x hx t ht)
      have zeros : (∑ t ∈ B, w t * (ev (p x) (label R t) + ev (q t) (label L x))) = 0 :=
        sum_eq_zero fun t ht => mul_eq_zero.mpr (Or.inr (all t ht))
      rw [zeros, add_zero] at he
      exact he.symm.trans (zero (x, j) (side x hx)))
    have all (t) (ht : t ∈ B) := zero (i, t) (col t ht)
    change ev (p i) (label R j) + ev (q j) (label L i) = 0
    rw [id i, zd]; simp only [ev, ZeroMemClass.coe_zero, eval_zero, zero_add]
    exact sum_eq_zero fun t ht => mul_eq_zero.mpr (Or.inr (all t ht))
  · exact zero e old

private abbrev Data (L : Type*) {R : Type*} (a b : ℕ) (B : Finset R) :=
  (L → Poly b) × ({j // j ∉ B} → Poly a)

private noncomputable def column {a b : ℕ} {B : Finset R} (v : Data L a b B) (j : R) : Poly a :=
  if h : j ∈ B then 0 else v.2 ⟨j, h⟩

private noncomputable def observe {a b : ℕ} (B : Finset R) (E : Finset (L × R)) :
    Data L a b B →ₗ[ℚ] (E → ℚ) where
  toFun v e := ev (v.1 e.val.1) (label R e.val.2) + ev (column v e.val.2) (label L e.val.1)
  map_add' u v := by ext e; by_cases h : e.val.2 ∈ B <;> simp [column, h, ev]; ring
  map_smul' c v := by ext e; by_cases h : e.val.2 ∈ B <;> simp [column, h, ev, mul_add]

private lemma lower {a b : ℕ} {E : Finset (L × R)} (sat : IsWeaklyBisaturated a b E)
    (ha : a ≤ Fintype.card L) (B : Finset R) (hb : B.card = b) :
    Fintype.card L * b + (Fintype.card R - b) * a ≤ E.card := by
  have inj : Function.Injective (observe (a := a) (b := b) B E) := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr; intro v hv
    let f (e : L × R) := ev (v.1 e.1) (label R e.2) + ev (column v e.2) (label L e.1)
    have base : ∀ e ∈ E, f e = 0 := fun e he => congrFun hv ⟨e, he⟩
    have seq {F} (chain : Relation.ReflTransGen (BicliqueStep a b) E F) : ∀ e ∈ F, f e = 0 := by
      induction chain with
      | refl => exact base
      | tail _ step ih => exact propagate v.1 (column v) step ih
    have full := seq sat
    have row (x) : v.1 x = 0 := zero_nodes B _ hb.ge (by
      intro y hy; simpa [f, ev, column, hy] using full (x, y) (mem_univ _))
    apply Prod.ext
    · exact funext row
    · funext y; apply zero_nodes (univ : Finset L) _ (by simpa using ha)
      intro x _; simpa [f, ev, row, column, y.prop] using full (x, y.val) (mem_univ _)
  have dim (k) : Module.finrank ℚ (Poly k) = k :=
    (degreeLTEquiv ℚ k).finrank_eq.trans (Module.finrank_fin_fun ..)
  have hdim := (observe (a := a) (b := b) B E).finrank_le_finrank_of_injective inj
  simpa only [Data, Module.finrank_prod, Module.finrank_pi_fintype, dim, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_subtype_compl, Fintype.card_coe, hb, Module.finrank_self, mul_one,
    Nat.cast_id] using hdim


-- The seed comprises all edges incident to any of the selected rows or columns.
private abbrev frame (A : Finset L) (B : Finset R) : Finset (L × R) :=
  univ ×ˢ B ∪ A ×ˢ Bᶜ

private lemma mem_frame (A : Finset L) (B : Finset R) (x : L) (y : R) :
    (x, y) ∈ frame A B ↔ x ∈ A ∨ y ∈ B := by simp [frame]; tauto

private lemma frame_card (A : Finset L) (B : Finset R) :
    (frame A B).card = Fintype.card L * B.card + (Fintype.card R - B.card) * A.card := by
  have sep : Disjoint (univ ×ˢ B) (A ×ˢ Bᶜ) := by
    apply Finset.disjoint_left.mpr; rintro ⟨i, j⟩ h e
    exact (mem_compl.mp (mem_product.mp e).2) (mem_product.mp h).2
  simp [frame, card_union_of_disjoint sep, card_compl, mul_comm]

private lemma finish_frame (A : Finset L) (B : Finset R) {E : Finset (L × R)}
    (start : frame A B ⊆ E) (i : L) (j : R) (missing : (i, j) ∉ E) :
    BicliqueStep A.card B.card E (insert (i, j) E) := by
  have known (x y) (h : x ∈ A ∨ y ∈ B) := start ((mem_frame A B x y).mpr h)
  exact ⟨i, j, A, B, missing, rfl, fun hi => missing (known i j (.inl hi)),
    fun hj => missing (known i j (.inr hj)), rfl, rfl, fun x hx => known x j (.inl hx),
    fun y hy => known i y (.inr hy), fun x hx y _ => known x y (.inl hx)⟩

omit [Fintype L] [Fintype R] in
/-- **Immediate completions reach every finite extension.** Let the two parts be arbitrary,
not necessarily finite, and let $E\subseteq F$ and $D$ be finite sets of edges. Suppose that
each edge outside $E$, added to $E$ on its own, completes a part-respecting $K_{a+1, b+1}$.
Then a finite sequence of such completions leads from $F$ to $F\cup D$. For a finite host,
the case where $D$ is the set of all edges is completion of $F$ to the full host.

Source: N. Alon, *An Extremal Problem for Sets with Applications to Graph Theory*,
[§3, pp. 85, 87](https://doi.org/10.1016/0097-3165(85)90048-2), for strong bisaturation
implying weak bisaturation. The arbitrary starting superset and stopping set are included here. -/
public theorem biclique_completions_of_immediate {a b : ℕ} {E F : Finset (L × R)} (inc : E ⊆ F)
    (now : ∀ e ∉ E, BicliqueStep a b E (insert e E)) (D : Finset (L × R)) :
    Relation.ReflTransGen (BicliqueStep a b) F (F ∪ D) := by
  induction D using Finset.induction_on with
  | empty => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen (BicliqueStep a b) F F)
  | insert e D _ ih =>
    rw [union_insert]; by_cases h : e ∈ F ∪ D
    · simpa [h] using ih
    · have sub : E ⊆ F ∪ D := inc.trans subset_union_left
      have miss : e ∉ E := fun he => h (sub he)
      obtain ⟨i, j, A, B, new, eq, hi, hj, ha, hb, left, right, rect⟩ := now e miss
      have added : (i, j) ∈ insert e E := eq ▸ mem_insert_self _ _
      have pair : (i, j) = e := (mem_insert.mp added).resolve_right new
      subst e
      exact ih.tail ⟨i, j, A, B, h, rfl, hi, hj, ha, hb, fun x hx => sub (left _ hx),
        fun y hy => sub (right _ hy), fun x hx y hy => sub (rect x hx y hy)⟩

/-- **Immediate biclique completions from a row-and-column seed.** Fix $a$ rows
and $b$ columns of a finite complete bipartite host. Start with any edge set containing
all edges incident to those rows or columns. Each remaining single edge immediately
completes a labeled $K_{a+1, b+1}$, and there is a sequence of such steps to the full host.

Source: N. Alon, *An Extremal Problem for Sets with Applications to Graph Theory*,
[§3, proof of Theorem 3.1, p. 87](https://doi.org/10.1016/0097-3165(85)90048-2), for the
construction on the chosen rows and columns. The superset formulation is proved here. -/
public theorem biclique_frame_completion (A : Finset L) (B : Finset R) (E : Finset (L × R))
    (known : ∀ i j, i ∈ A ∨ j ∈ B → (i, j) ∈ E) : IsWeaklyBisaturated A.card B.card E ∧
      ∀ e ∉ E, BicliqueStep A.card B.card E (insert e E) := by
  have inc : frame A B ⊆ E := fun ⟨x, y⟩ h => known _ _ ((mem_frame ..).mp h)
  have now : ∀ e ∉ E, BicliqueStep A.card B.card E (insert e E) :=
    fun ⟨i, j⟩ h => finish_frame A B inc i j h
  refine ⟨?_, now⟩
  simpa [IsWeaklyBisaturated] using biclique_completions_of_immediate (Subset.rfl) now univ

/-- **When a biclique cannot fit, only the full host is weakly bisaturated.** If the finite
host has at most $a$ rows or at most $b$ columns then no missing edge can complete a labeled
$K_{a+1, b+1}$. Thus the empty sequence of additions is the only way to reach the full host.

Source: N. Alon, *An Extremal Problem for Sets with Applications to Graph Theory*,
[§3, p. 85](https://doi.org/10.1016/0097-3165(85)90048-2), for the step rule. The
undersized-host conclusion is not part of Theorem 3.1 and is proved here. -/
public theorem weaklyBisaturated_iff_full_of_small {a b : ℕ} {E : Finset (L × R)}
    (small : Fintype.card L ≤ a ∨ Fintype.card R ≤ b) :
    IsWeaklyBisaturated a b E ↔ E = univ := by
  constructor
  · intro h; have same {F} (chain : Relation.ReflTransGen (BicliqueStep a b) E F) : E = F := by
      induction chain with
      | refl => rfl
      | tail _ step _ =>
        obtain ⟨i, j, A, B, _, _, hi, hj, rfl, rfl, _⟩ := step
        have ha := card_le_univ (insert i A); have hb := card_le_univ (insert j B)
        rw [card_insert_of_notMem hi] at ha; rw [card_insert_of_notMem hj] at hb; omega
    exact same h
  · rintro rfl; exact .refl

private lemma count_identity {m n a b : ℕ} (ha : a ≤ m) (hb : b ≤ n) :
    m*n - (m-a)*(n-b) = m*b + (n-b)*a := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hb
  simp only [Nat.add_sub_cancel_left]; exact Nat.sub_eq_of_eq_add (by ring)

/-- **Alon's weak bisaturation number for labeled complete bipartite graphs.** In an
$m$-by-$n$ complete bipartite host, an edge set weakly bisaturated for the part-respecting
$K_{a+1, b+1}$ can have exactly the sizes from $mn-\max(m-a, 0)\max(n-b, 0)$ through $mn$.
Here $a, b$ are arbitrary natural numbers. In particular the left endpoint is attained.
No assertion is made about copies that are allowed to interchange their parts.

Source: N. Alon, *An Extremal Problem for Sets with Applications to Graph Theory*,
[§3, Theorem 3.1, equation (3.4), pp. 86–87](https://doi.org/10.1016/0097-3165(85)90048-2),
for the minimum with both target classes of size at least two fitting the host. All
intermediate sizes, targets with a singleton class, and undersized hosts are included here. -/
public theorem weaklyBisaturated_sizes (L R : Type*) [Fintype L] [Fintype R] [DecidableEq L]
    [DecidableEq R] (a b k : ℕ) :
    (∃ E : Finset (L × R), IsWeaklyBisaturated a b E ∧ E.card = k) ↔
      let m := Fintype.card L; let n := Fintype.card R
      m*n - (m-a)*(n-b) ≤ k ∧ k ≤ m*n := by
  let m := Fintype.card L; let n := Fintype.card R
  change _ ↔ m*n - (m-a)*(n-b) ≤ k ∧ k ≤ m*n
  by_cases fits : a ≤ m ∧ b ≤ n
  · obtain ⟨A, _, hA⟩ := exists_subset_card_eq (s := (univ : Finset L)) (by simpa using fits.1)
    obtain ⟨B, _, hB⟩ := exists_subset_card_eq (s := (univ : Finset R)) (by simpa using fits.2)
    rw [count_identity fits.1 fits.2]
    constructor
    · rintro ⟨E, sat, rfl⟩; exact ⟨lower sat fits.1 B hB, by simpa [m, n] using E.card_le_univ⟩
    · rintro ⟨lo, hi⟩
      obtain ⟨E, inc, _, card⟩ := exists_subsuperset_card_eq (subset_univ (frame A B))
        (by simpa [frame_card, hA, hB, m, n] using lo) (by simpa [m, n] using hi)
      have ok := (biclique_frame_completion A B E (fun i j h => inc ((mem_frame ..).mpr h))).1
      exact ⟨E, by simpa only [hA, hB] using ok, card⟩
  · have small : m ≤ a ∨ n ≤ b := by omega
    have prod : (m-a)*(n-b) = 0 := by rcases small with h | h <;> simp [Nat.sub_eq_zero_of_le h]
    rw [prod, Nat.sub_zero]
    constructor
    · rintro ⟨E, sat, rfl⟩; rw [(weaklyBisaturated_iff_full_of_small small).mp sat]; simp [m, n]
    · rintro ⟨lo, hi⟩; exact ⟨univ, .refl, by simpa [m, n] using lo.antisymm hi⟩


private def crossEdge (L R : Type*) : (L × R) ↪ Sym2 (L ⊕ R) where
  toFun p := s(Sum.inl p.1, Sum.inr p.2)
  inj' := by rintro ⟨i, j⟩ ⟨x, y⟩ eq; simpa [Sym2.eq_iff] using eq

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
/-- **Realizing labeled edge sets in the complete bipartite host.** A finite set of pairs
in $L\times R$ determines a unique simple graph on $L\sqcup R$ below the complete bipartite
graph whose left-to-right adjacencies are those pairs. Its number of unordered edges is the
number of pairs; the two orientations do not contribute twice.

Source: N. Alon, *An Extremal Problem for Sets with Applications to Graph Theory*,
[§3, p. 85](https://doi.org/10.1016/0097-3165(85)90048-2), for the fixed host and its
labeled parts. The equivalence with unordered simple-graph edges is formalized here. -/
public theorem existsUnique_bipartite_pair_graph (E : Finset (L × R)) :
    ∃! G : SimpleGraph (L ⊕ R), G ≤ completeBipartiteGraph L R ∧
      (∀ i j, G.Adj (.inl i) (.inr j) ↔ (i, j) ∈ E) ∧ G.edgeSet.ncard = E.card := by
  classical
  let U := E.map (crossEdge L R)
  let G := fromEdgeSet (U : Set (Sym2 (L ⊕ R)))
  have clean : ∀ e ∈ U, ¬e.IsDiag := by
    rintro _ h; obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_map.mp h
    change ¬s(Sum.inl i, Sum.inr j).IsDiag; simp
  have eq : G.edgeSet = ↑U := by
    ext e; simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
    exact ⟨And.left, fun h => ⟨h, clean _ h⟩⟩
  have below : G ≤ completeBipartiteGraph L R := by
    rw [← edgeSet_subset_edgeSet, eq]; intro e h
    obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_map.mp h
    change (completeBipartiteGraph L R).Adj (.inl i) (.inr j); simp
  have adj (i j) : G.Adj (.inl i) (.inr j) ↔ (i, j) ∈ E := by
    change s(Sum.inl i, Sum.inr j) ∈ G.edgeSet ↔ _
    rw [eq]; exact mem_map' (crossEdge L R) (a := (i, j)) (s := E)
  refine ⟨G, ⟨below, adj, by rw [eq, Set.ncard_coe_finset]; exact card_map _⟩, ?_⟩
  rintro H ⟨sub, h, _⟩; ext u v
  cases u <;> cases v
  case inl.inl i i' =>
    have no : ¬(completeBipartiteGraph L R).Adj (.inl i) (.inl i') := by simp
    exact iff_of_false (fun e => no (sub e)) (fun e => no (below e))
  case inl.inr i j => rw [h, adj]
  case inr.inl j i => rw [H.adj_comm, G.adj_comm, h, adj]
  case inr.inr j j' =>
    have no : ¬(completeBipartiteGraph L R).Adj (.inr j) (.inr j') := by simp
    exact iff_of_false (fun e => no (sub e)) (fun e => no (below e))

open Classical in
/-- **Strong and weak labeled biclique bisaturation have the same minimum.** If the host
has $m$ rows and $n$ columns, and $a\le m$, $b\le n$, there is a simple spanning subgraph
of the complete bipartite graph with exactly $mb+(n-b)a$ edges such that *every* missing
cross edge completes a new part-respecting $K_{a+1, b+1}$ immediately. No weakly bisaturated
pair set in the same host has fewer edges. This does not say that every minimum weak seed
has the immediate-completion property.

Source: N. Alon, *An Extremal Problem for Sets with Applications to Graph Theory*,
[§3, Theorem 3.1 and proof, pp. 86–87](https://doi.org/10.1016/0097-3165(85)90048-2),
for the minimum when $1\le a<m$ and $1\le b<n$, and the upper construction on p. 87. Singleton
target classes and hosts with exactly $a$ rows or $b$ columns are included here; the lower-bound
argument here is not Alon's. -/
public theorem biclique_strong_and_weak_minimum (L R : Type*) [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {a b : ℕ} (ha : a ≤ Fintype.card L) (hb : b ≤ Fintype.card R) :
    let k := Fintype.card L * b + (Fintype.card R - b) * a
    (∀ E : Finset (L × R), IsWeaklyBisaturated a b E → k ≤ E.card) ∧
      ∃ G : SimpleGraph (L ⊕ R), G ≤ completeBipartiteGraph L R ∧
        G.edgeSet.ncard = k ∧ let E := univ.filter (fun e : L × R => G.Adj (.inl e.1) (.inr e.2))
        IsWeaklyBisaturated a b E ∧ ∀ e ∉ E, BicliqueStep a b E (insert e E) := by
  classical
  obtain ⟨A, _, hA⟩ := exists_subset_card_eq (s := (univ : Finset L)) (by simpa using ha)
  obtain ⟨B, _, hB⟩ := exists_subset_card_eq (s := (univ : Finset R)) (by simpa using hb)
  obtain ⟨G, ⟨sub, adj, count⟩, _⟩ := existsUnique_bipartite_pair_graph (frame A B)
  refine ⟨fun E ok => lower ok ha B hB, G, sub, ?_, ?_⟩
  · simpa [frame_card, hA, hB] using count
  · have edges : (univ.filter fun e : L × R => G.Adj (.inl e.1) (.inr e.2)) = frame A B := by
      ext e; simp [adj]
    dsimp only; rw [edges]; simpa only [hA, hB] using
      biclique_frame_completion A B (frame A B) (fun i j => (mem_frame ..).mpr)

end SimpleGraph
