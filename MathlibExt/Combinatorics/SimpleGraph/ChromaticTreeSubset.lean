/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ChromaticSymmetric
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex-subset edge data of trees from chromatic profiles

Use two disjoint palettes. Fixing the set of vertices using the first palette removes all
constraints across the cut, so the two induced forests can be colored independently. Varying
both palette sizes separates the numbers of internal edges on the two sides.

A forest on `s` vertices with `a` edges contributes `(x+1)^(s−a) x^a` for a palette of
`x+1` colors. After division by `(x+1)^s`, this is just the monomial at `x/(x+1)` with
exponent `a`. Apply this on both sides of the cut and use finite Lagrange interpolation
twice. The `decode` function uses only the vertex count and the coloring-profile oracle.
The specialization at a singleton recovers degrees; at internal edge count `s−1` it counts
connected nonempty induced subtrees with a specified boundary size.
-/
namespace SimpleGraph.ChromaticTreeSubset
open Finset Function
variable {V W C : Type*}

private def monoEdge (c : V → C) (e : Sym2 V) := c e.out.1 = c e.out.2

private lemma mono_pair (c : V → C) (a b : V) : monoEdge c s(a, b) ↔ c a = c b := by
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(a, b)) with h | h <;> simp [monoEdge, h.1, h.2,
    eq_comm]

private lemma along {G : SimpleGraph V} {c : V → C} (rule : ∀ {a b}, G.Adj a b → c a = c b)
    {a b : V} (p : G.Walk a b) : c a = c b := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (rule e).trans ih

private lemma constant_count [Fintype V] [Fintype C] (G : SimpleGraph V) (S : Finset (Sym2 V))
    (sub : (S : Set (Sym2 V)) ⊆ G.edgeSet) (acy : G.IsAcyclic) : Nat.card {c : V →
      C // ∀ e ∈ S, monoEdge c e} = (Fintype.card C) ^ (Fintype.card V - S.card) := by
  classical
  let H := fromEdgeSet (S : Set (Sym2 V))
  have le : H ≤ G := G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans sub)
  have edges : H.edgeSet = ↑S := by
    rw [show H = fromEdgeSet (S : Set (Sym2 V)) from rfl, edgeSet_fromEdgeSet]; ext e; constructor
    · exact And.left
    · intro m; exact ⟨m, G.not_isDiag_of_mem_edgeSet (sub m)⟩
  have count := (acy.anti le).ncard_edgeSet_add_card_connectedComponent
  rw [edges, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α := V)] at count
  have adj {a b} (m : H.Adj a b) : s(a, b) ∈ S := (fromEdgeSet_adj ..).mp m |>.1
  let forward (c : {c : V → C // ∀ e ∈ S, monoEdge c e}) : H.ConnectedComponent → C :=
    ConnectedComponent.lift c.val (fun _ _ p _ => along (fun e => (mono_pair ..).mp (c.property _
      (adj e))) p)
  let back (d : H.ConnectedComponent → C) : {c : V → C // ∀ e ∈ S, monoEdge c e} :=
    ⟨fun v => d (H.connectedComponentMk v), by
      intro e m
      have eq := Sym2.mk_fst_out_snd_out e
      have edge : H.Adj e.out.1 e.out.2 := by rw [← mem_edgeSet, edges, eq]; exact m
      exact congrArg d (ConnectedComponent.sound edge.reachable)⟩
  let E : {c : V → C // ∀ e ∈ S, monoEdge c e} ≃ (H.ConnectedComponent → C) :=
    ⟨forward, back, fun _ => rfl, fun d => funext (fun w => w.ind (fun _ => rfl))⟩
  rw [Nat.card_congr E, Nat.card_fun, Nat.card_eq_fintype_card (α :=
    C), show Nat.card H.ConnectedComponent = Fintype.card V - S.card by omega]

private lemma good_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (c : V → C) :
    (∀ e ∈ G.edgeFinset, ¬monoEdge c e) ↔ ∀ {a b}, G.Adj a b → c a ≠ c b := by
  constructor
  · intro h a b m eq; exact h s(a, b) (mem_edgeFinset.mpr m) ((mono_pair ..).mpr eq)
  · intro h e m
    have eq := Sym2.mk_fst_out_snd_out e
    have adj : G.Adj e.out.1 e.out.2 := by rw [← mem_edgeSet, eq]; exact mem_edgeFinset.mp m
    exact h adj

private lemma prod_test {ι : Type*} (S : Finset ι) (P : ι → Prop) [DecidablePred P] : (∏ i ∈ S,
    (if P i then (1 : ℤ) else 0)) = if ∀ i ∈ S, P i then 1 else 0 := by
  classical
  split_ifs with h
  · exact prod_eq_one (fun i m => ite_eq_left (h i m))
  · push Not at h; obtain ⟨i, m, no⟩ := h; exact prod_eq_zero m (ite_eq_right no)

/-- **Colorings of a finite forest.** With `q+1` colors a forest with `n` vertices and
`e` edges has `(q+1)^(n−e) q^e` proper colorings. Empty forests and the one-color palette
are included. This counts ordinary colorings, not color profiles.

Source: Liu and Tang, [*Generalized degree polynomials of trees*, §2, Prop. 2.1, p. 3](https://arxiv.org/pdf/2411.18972v2#page=3); principal specialization of the forest expansion. -/
public theorem forest_colors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (acy :
    G.IsAcyclic) (q : ℕ) : Nat.card (G.Coloring (Fin (q + 1))) =
      (q + 1) ^ (Fintype.card V - G.edgeFinset.card) * q ^ G.edgeFinset.card := by
  classical
  let C := Fin (q + 1)
  let E := G.edgeFinset; let Q : ℤ := q + 1
  let P (c : V → C) := ∀ e ∈ E, ¬monoEdge c e
  let eqc : G.Coloring C ≃ {c : V → C // P c} := ⟨fun c => ⟨c, (good_iff ..).mpr
    (fun e => c.valid e)⟩, fun d => Coloring.mk d.val ((good_iff ..).mp d.property), fun _ => rfl,
      fun _ => rfl⟩
  -- Inclusion–exclusion marks the edges on which the two endpoints have the same color.
  have num (c : V → C) : (if P c then (1 : ℤ) else 0) =
    ∑ S ∈ E.powerset, (-1 : ℤ) ^ S.card * (if ∀ e ∈ S, monoEdge c e then 1 else 0) := by
    have h := prod_sub (fun _ : Sym2 V => (1 : ℤ)) (fun e => if monoEdge c e then 1 else 0) E
    have factor (e : Sym2 V) : 1 - (if monoEdge c e then (1 : ℤ) else 0) =
      if ¬monoEdge c e then 1 else 0 := by
      split_ifs <;> norm_num
    simp only [factor, prod_const_one, mul_one, prod_test] at h
    dsimp only [P]; convert! h using 1 <;> congr!
  have freq (S : Finset (Sym2 V)) (m : S ∈ E.powerset) : (∑ c : V →
    C, if ∀ e ∈ S, monoEdge c e then (1 : ℤ) else 0) = Q ^ (Fintype.card V - S.card) := by
    have k := constant_count (C := C) G S (fun _ he => mem_edgeFinset.mp (mem_powerset.mp m he)) acy
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fin] at k
    simpa [Q, Finset.sum_boole] using (show ((univ.filter (fun c : V →
      C => ∀ e ∈ S, monoEdge c e)).card : ℤ) = Q ^ (Fintype.card V - S.card)
        by dsimp [Q]; exact_mod_cast k)
  have cap : E.card ≤ Fintype.card V := by
    have h := acy.ncard_edgeSet_add_card_connectedComponent
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α := V)] at h
    exact Nat.le.intro (by simpa [E, Nat.add_comm] using h)
  -- In a forest, k monochromaticity constraints leave n−k independent color choices.
  -- The sum over edge subsets thus factors as a binomial product.
  have calcSum : (∑ c : V → C, if P c then (1 : ℤ) else 0) =
    Q ^ (Fintype.card V - E.card) * (Q - 1) ^ E.card := by
    simp_rw [num]
    rw [sum_comm]
    simp_rw [← mul_sum]; trans ∑ S ∈ E.powerset, (-1 : ℤ) ^ S.card * Q ^ (Fintype.card V - S.card)
    · apply sum_congr rfl; intro S m; rw [freq S m]
    rw [← prod_const (s := E) (b := Q - 1), prod_sub (fun _ => Q) (fun _ => 1), mul_sum]
    apply sum_congr rfl; intro S m
    have sub := mem_powerset.mp m
    have le := card_le_card sub
    rw [prod_const, prod_const_one, mul_one, card_sdiff_of_subset sub,
      show Fintype.card V - S.card = (Fintype.card V - E.card) + (E.card - S.card) by omega,
        pow_add]
    ring
  rw [Nat.card_congr eqc, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.sum_boole, Q, add_sub_cancel_right] at calcSum; exact_mod_cast calcSum

private noncomputable def profile {G : SimpleGraph V} {k : ℕ} (c : G.Coloring (Fin k)) (i :
    Fin k) := Nat.card {v : V // c v = i}

private lemma profile_card [Finite V] (G : SimpleGraph V) {k : ℕ} (m : Fin k → ℕ) :
    Nat.card {c : G.Coloring (Fin k) // profile c = m} = chromaticProfileCount G k m :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun _ => funext_iff))

private lemma align [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (same :
    SameChromaticSymmetricFunction G H) (k : ℕ) : ∃ e : G.Coloring (Fin k) ≃ H.Coloring (Fin k),
      ∀ c, profile (e c) = profile c := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W
  have eq (m : Fin k → ℕ) : Nat.card {c : G.Coloring (Fin k) // profile c =
    m} = Nat.card {c : H.Coloring (Fin k) // profile c = m} :=
      (profile_card G m).trans ((same k m).trans (profile_card H m).symm)
  let fibers (m : Fin k → ℕ) := Fintype.equivOfCardEq
    (by simpa only [Nat.card_eq_fintype_card] using eq m)
  exact ⟨Equiv.ofFiberEquiv fibers, Equiv.ofFiberEquiv_map fibers⟩

private def side [Fintype V] [DecidableEq C] {G : SimpleGraph V} (K : Finset C) (c :
    G.Coloring C) : Finset V := univ.filter (fun v => c v ∈ K)

private lemma side_count [Fintype V] {G : SimpleGraph V} {k : ℕ} (K : Finset (Fin k)) (c :
    G.Coloring (Fin k)) : (side K c).card = ∑ i ∈ K, profile c i := by
  classical
  rw [side, ← sum_card_fiberwise_eq_card_filter univ K c]
  apply sum_congr rfl; intro i _; rw [profile, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma same_order [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (same :
    SameChromaticSymmetricFunction G H) : Fintype.card V = Fintype.card W := by
  classical
  let n := Fintype.card V
  let c := G.recolorOfEquiv (Fintype.equivFin V) G.selfColoring; obtain ⟨e, prop⟩ := align same n
  have h := (side_count univ (e c)).trans ((by rw [prop] : (∑ i : Fin n, profile (e c) i) =
    ∑ i : Fin n, profile c i))
  rw [← side_count] at h; simpa [side] using h.symm

private noncomputable def splitColors [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (G : SimpleGraph V) (K : Finset C) (S : Finset V) : {c : G.Coloring C // side K c =
      S} ≃ (G.induce (S : Set V)).Coloring K × (G.induce (Sᶜ : Finset V)).Coloring
        (↥(Kᶜ : Finset C)) := by
  classical
  let L := (G.induce (S : Set V)).Coloring K
  let R := (G.induce (Sᶜ : Finset V)).Coloring (↥(Kᶜ : Finset C))
  have mark {c : G.Coloring C} (h : side K c = S) (v : V) : c v ∈ K ↔ v ∈ S := by
    rw [← h]; simp [side]
  let left (c : {c : G.Coloring C // side K c = S}) : L :=
    Coloring.mk (fun v => ⟨c.val v, (mark c.property _).mpr v.property⟩) (fun
      {a b} h eq => c.val.valid (show G.Adj a.val b.val from h) (congrArg Subtype.val eq))
  let right (c : {c : G.Coloring C // side K c = S}) : R :=
    Coloring.mk (fun v => ⟨c.val v, mem_compl.mpr (fun m => mem_compl.mp v.property
      ((mark c.property _).mp m))⟩) (fun {a b} h eq => c.val.valid (show G.Adj a.val b.val from
        h) (congrArg Subtype.val eq))
  -- Edges with endpoints in different subsets are automatically properly colored.
  let merge (p : L × R) (v : V) : C := if m : v ∈ S then (p.1 ⟨v, m⟩).val else (p.2 ⟨v,
    mem_compl.mpr m⟩).val
  have good (p : L × R) {a b : V} (h : G.Adj a b) : merge p a ≠ merge p b := by
    by_cases ma : a ∈ S <;> by_cases mb : b ∈ S
    · simp only [merge, dite_eq_left ma, dite_eq_left mb]
      exact fun eq => p.1.valid (show (G.induce (S : Set V)).Adj ⟨a, ma⟩ ⟨b, mb⟩ from
        h) (Subtype.ext eq)
    · simp only [merge, dite_eq_left ma, dite_eq_right mb]
      intro eq
      exact mem_compl.mp (p.2 ⟨b, mem_compl.mpr mb⟩).property (eq ▸ (p.1 ⟨a, ma⟩).property)
    · simp only [merge, dite_eq_right ma, dite_eq_left mb]
      intro eq
      exact mem_compl.mp (p.2 ⟨a, mem_compl.mpr ma⟩).property (eq.symm ▸ (p.1 ⟨b, mb⟩).property)
    · simp only [merge, dite_eq_right ma, dite_eq_right mb]
      exact fun eq => p.2.valid (show (G.induce (Sᶜ : Finset V)).Adj ⟨a, mem_compl.mpr ma⟩ ⟨b,
        mem_compl.mpr mb⟩ from h) (Subtype.ext eq)
  let back (p : L × R) : G.Coloring C := Coloring.mk (merge p) (good p)
  have seteq (p : L × R) : side K (back p) = S := by
    ext v
    simp only [side, mem_filter, mem_univ, true_and]; change merge p v ∈ K ↔ _; by_cases m : v ∈ S
    · simp [merge, m, (p.1 ⟨v, m⟩).property]
    · simp [merge, m, mem_compl.mp (p.2 ⟨v, mem_compl.mpr m⟩).property]
  refine ⟨fun c => (left c, right c), fun p => ⟨back p, seteq p⟩, ?_, ?_⟩
  · intro c
    apply Subtype.ext; ext v; change merge (left c, right c) v = c.val v; by_cases m : v ∈ S
    · simp only [merge, dite_eq_left m]; rfl
    · simp only [merge, dite_eq_right m]; rfl
  · intro p; apply Prod.ext
    · ext v; change merge p v.val = (p.1 v).val; simp [merge]
    · ext v; change merge p v.val = (p.2 v).val; simp [merge, mem_compl.mp v.property]

/-- **Internal edge count.** Count the undirected edges induced on a given vertex set;
no boundary edge contributes. This is the internal-edge statistic of the generalized
degree polynomial.

Source: Liu and Tang, [Definition 2.2, pp. 3–4](https://arxiv.org/pdf/2411.18972v2#page=4), internal edges. -/
@[expose] public def inside (G :
    SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ := (G.induce (S : Set V)).edgeFinset.card

private def term (n a q : ℕ) := (q + 1) ^ (n - a) * q ^ a

private lemma restrict_count [Fintype C] (G :
    SimpleGraph V) [DecidableRel G.Adj] (acy : G.IsAcyclic) (S : Finset V) (q : ℕ)
      (size : Fintype.card C = q + 1) : Nat.card ((G.induce (S : Set V)).Coloring C) =
        term S.card (inside G S) q := by
  classical
  let J := G.induce (S : Set V)
  let e : C ≃ Fin (q + 1) := Fintype.equivOfCardEq (by simpa using size)
  rw [Nat.card_congr (J.recolorOfEquiv e), forest_colors _ (acy.induce _)]
  simp only [term, inside]; rw [show Fintype.card ↥(S : Set V) = S.card from Fintype.card_coe S]

private lemma palette_sum [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (acy : G.IsAcyclic) {k x y : ℕ} (K : Finset (Fin k)) (ls : K.card = x + 1) (rs : Kᶜ.card =
      y + 1) (s : ℕ) : Nat.card {c : G.Coloring (Fin k) // (side K c).card =
        s} = ∑ S : {S : Finset V // S.card = s}, term s (inside G S.val) x * term
          (Fintype.card V - s) (inside G S.valᶜ) y := by
  classical
  let A := {c : G.Coloring (Fin k) // (side K c).card = s}
  let B := {S : Finset V // S.card = s}; let f (c : A) : B := ⟨side K c.val, c.property⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]; apply sum_congr rfl; intro S _
  have move : {c : A // f c = S} ≃ {c : G.Coloring (Fin k) // side K c = S.val} :=
    ⟨fun c => ⟨c.val.val, congrArg Subtype.val c.property⟩, fun c => ⟨⟨c.val,
      (congrArg Finset.card c.property).trans S.property⟩, Subtype.ext c.property⟩, fun _ => rfl,
        fun _ => rfl⟩
  rw [Nat.card_congr (move.trans (splitColors G K S.val)), Nat.card_prod, restrict_count G acy _ x
    (by simpa using ls), restrict_count G acy _ y ((Fintype.card_coe Kᶜ).trans rs),
      Finset.card_compl, S.property]

private def ratio (q : ℕ) : ℚ := q/(q + 1 : ℚ)

private lemma ratio_inj : Injective ratio := by
  intro a b h
  unfold ratio at h
  have eq := (div_eq_div_iff (by positivity) (by positivity)).mp h; have r : (a : ℚ) = b := by
    linarith
  exact_mod_cast r

private lemma scale_term {n a : ℕ} (le : a ≤ n) (q : ℕ) : (term n a q : ℚ) = ((q :
    ℚ) + 1) ^ n * (ratio q) ^ a := by
  unfold term ratio
  push_cast
  rw [div_pow, show n = (n - a) + a by omega]
  simp only [Nat.add_sub_cancel, pow_add]; have nz : ((q : ℚ) + 1) ^ a ≠ 0 := by
    positivity
  field_simp

private lemma cap_inside {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsAcyclic) (S : Finset V) : inside G S ≤ S.card := by
  classical
  let J := G.induce (S : Set V)
  have eq := (h.induce (S : Set V)).ncard_edgeSet_add_card_connectedComponent
  rw [← J.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α :=
    ↥(S : Set V)), show Fintype.card ↥(S : Set V) = S.card from Fintype.card_coe S] at eq
  exact Nat.le.intro eq

/-- **Tree vertex-subset data.** For fixed `s`, count all `s`-vertex subsets inducing `a`
edges whose complements induce `b` edges. The two sides are distinguished; they need not
be connected. This is a finite enumeration on the actual graph.

Source: Liu and Tang, [Definition 2.2, p. 4](https://arxiv.org/pdf/2411.18972v2#page=4); the exterior-edge index is equivalent to the boundary-edge index when the edge total is fixed. -/
@[expose] public def subsetCount [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] (s a b : ℕ) : ℕ := ∑ S : {S : Finset V // S.card =
      s}, if inside G S.val = a ∧ inside G S.valᶜ = b then 1 else 0

private def firstPalette (x y : ℕ) : Finset (Fin (x + 1 + (y + 1))) := (univ : Finset (Fin
    (x + 1))).map (Fin.castAddEmb (y + 1))

/-- **Two-palette sample of a coefficient table.** For any table `F` (a natural number
`F k m` for each palette size `k` and profile `m : Fin k → ℕ`) and natural numbers `n`, `s`,
`x`, `y`, `sample F n s x y` is the sum of `F (x+y+2) m` over the profiles
`m : Fin (x+y+2) → ℕ` with every `m i ≤ n` and `m 0 + ⋯ + m x = s`. The first palette is the
colors `0, …, x`, the second the colors `x+1, …, x+y+1`.

Source: Liu and Tang, [§2.3, Prop. 2.4, pp. 4–5](https://arxiv.org/pdf/2411.18972v2#page=4); the two-palette sum is derived here. -/
@[expose] public def sample (F : (k : ℕ) → (Fin k → ℕ) → ℕ) (n s x y : ℕ) := ∑ m : Fin (x + 1 +
    (y + 1)) → Fin (n + 1), if (∑ i ∈ (univ : Finset (Fin (x + 1))).map (Fin.castAddEmb (y + 1)),
      (m i).val) = s then F _ (fun i => (m i).val) else 0

private lemma sample_count [Fintype V] (G : SimpleGraph V) (x y s : ℕ) : sample
    (chromaticProfileCount G) (Fintype.card V) s x y =
      Nat.card {c : G.Coloring (Fin (x + 1 + (y + 1))) //
        (side (firstPalette x y) c).card = s} := by
  classical
  let k := x + 1 + (y + 1)
  let K := firstPalette x y
  let n := Fintype.card V
  let B := Fin k → Fin (n + 1); let A := {c : G.Coloring (Fin k) // (side K c).card = s}
  have bd (c : G.Coloring (Fin k)) (i : Fin k) : profile c i < n + 1 := by
    unfold profile
    rw [Nat.card_eq_fintype_card]; exact Nat.lt_succ_of_le (Fintype.card_subtype_le _)
  -- Group colorings by their entire bounded profile; its left mass determines the cut size.
  let tag (c : A) : B := fun i => ⟨profile c.val i, bd c.val i⟩
  have pf (c : A) (m : B) : tag c = m ↔ ∀ i, profile c.val i = (m i).val := by
    constructor
    · intro h i; exact congrArg Fin.val (congrFun h i)
    · intro h; exact funext (fun i => Fin.ext (h i))
  change (∑ m : B, if (∑ i ∈ K, (m i).val) = s then chromaticProfileCount G k (fun i =>
    (m i).val) else 0) = Nat.card A
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv tag), Nat.card_sigma]
  apply sum_congr rfl; intro m _; split_ifs with good
  · symm; apply Nat.card_congr
    refine ⟨fun c => ⟨c.val.val, (pf _ _).mp c.property⟩, fun c => ⟨⟨c.val, ?_⟩, ?_⟩,
      fun _ => rfl, fun _ => rfl⟩
    · rw [side_count, ← good]; exact sum_congr rfl (fun i _ => c.property i)
    · exact (pf _ _).mpr c.property
  · have empty : IsEmpty {c : A // tag c = m} := by
      constructor; intro c; apply good
      rw [← c.val.property, side_count]
      exact sum_congr rfl (fun i _ => ((pf _ _).mp c.property i).symm)
    simp

private lemma moment [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (acy :
    G.IsAcyclic) (s x y : ℕ) : (sample (chromaticProfileCount G)
      (Fintype.card V) s x y : ℚ) / (((x : ℚ) + 1) ^ s * ((y : ℚ) + 1) ^ (Fintype.card V - s)) =
        ∑ S : {S : Finset V // S.card = s}, ratio x ^ (inside G S.val) * ratio y ^
          (inside G S.valᶜ) := by
  classical
  have ls : (firstPalette x y).card = x + 1 := by simp [firstPalette]
  have rs : (firstPalette x y)ᶜ.card = y + 1 := by
    rw [Finset.card_compl, ls, Fintype.card_fin]; omega
  rw [sample_count, palette_sum acy _ ls rs, div_eq_iff (by positivity), sum_mul, Nat.cast_sum]
  apply sum_congr rfl; intro S _
  have a := cap_inside acy S.val
  have b := cap_inside acy S.valᶜ; rw [S.property] at a; rw [Finset.card_compl, S.property] at b
  rw [Nat.cast_mul, scale_term a, scale_term b]; ring

private noncomputable def extract (n k : ℕ) (values : ℕ → ℚ) := (Lagrange.interpolate (range
    (n + 1)) ratio values).coeff k

private lemma extract_moment {I : Type*} [Fintype I] (n k : ℕ) (a : I → ℕ) (w : I → ℚ) (bound :
    ∀ i, a i ≤ n) : extract n k (fun x => ∑ i, w i * ratio x ^ a i) = ∑ i, if a i =
      k then w i else 0 := by
  classical
  let P : Polynomial ℚ := ∑ i, Polynomial.monomial (a i) (w i)
  have deg : P.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (Polynomial.natDegree_monomial_le _).trans (bound i))
  have eq : P = Lagrange.interpolate (range (n + 1)) ratio (fun x => ∑ i, w i * ratio x ^ a i) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ ratio_inj.injOn
    · rw [card_range]
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le deg))
    · intro i _; simp [P, Polynomial.eval_finsetSum]
  unfold extract; rw [← eq]; simp [P, Polynomial.coeff_monomial, Finsupp.single_apply]

/-- **Finite reconstruction formula from a coefficient table.** For any table `F` (a natural
number `F k m` for each palette size `k` and profile `m : Fin k → ℕ`), a cardinality `n`, a
subset size `s` and exponents `a`, `b`, put
`v(x, y) = sample F n s x y / ((x+1)^s (y+1)^(n−s))`, where `n − s` is truncated subtraction
(`0` when `s > n`). For each `y`, let `c(y)` be the coefficient of degree `a` of the polynomial
of degree at most `s` that takes the value `v(x, y)` at `x/(x+1)` for `x = 0, …, s`. Then
`decode F n s a b` is the coefficient of degree `b` of the polynomial of degree at most `n − s`
that takes the value `c(y)` at `y/(y+1)` for `y = 0, …, n − s`.

Source: Liu and Tang, [Prop. 2.4, pp. 4–5](https://arxiv.org/pdf/2411.18972v2#page=4); finite interpolation readout derived here instead of a power-sum expansion. -/
@[expose] public noncomputable def decode (F : (k : ℕ) → (Fin k → ℕ) → ℕ) (n s a b : ℕ) : ℚ :=
  let coeff (d i : ℕ) (values : ℕ → ℚ) :=
    (Lagrange.interpolate (range (d + 1)) (fun j : ℕ => (j : ℚ) / (j + 1)) values).coeff i
  coeff (n - s) b fun y => coeff s a fun x =>
    (sample F n s x y : ℚ) / (((x : ℚ) + 1) ^ s * ((y : ℚ) + 1) ^ (n - s))

private lemma extract_congr (n k : ℕ) {f g : ℕ → ℚ} (h : ∀ i, i ≤ n → f i = g i) :
    extract n k f = extract n k g :=
  congrArg (fun p : Polynomial ℚ => p.coeff k)
    (Lagrange.interpolate_eq_of_values_eq_on (s := range (n + 1)) (v := ratio) f g
      (fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))))

/-- **Finite palette bound for reconstruction.** Let `s ≤ n` be natural numbers and let `F`, `D`
be two tables (a natural number for each palette size `k` and profile `m : Fin k → ℕ`) with
`F k m = D k m` for every `k ≤ n+2` and every profile `m : Fin k → ℕ`. Then
`decode F n s a b = decode D n s a b` for all natural numbers `a`, `b`. In particular the
formula reads the table only at palettes of at most `n+2` colors.

Source: Liu and Tang, [§2.3, Prop. 2.4, pp. 4–5](https://arxiv.org/pdf/2411.18972v2#page=4); the palette bound is derived here. -/
public theorem decode_congr {F D : (k : ℕ) → (Fin k → ℕ) → ℕ} {n s : ℕ} (hs : s ≤ n)
    (agree : ∀ k, k ≤ n + 2 → ∀ m, F k m = D k m) (a b : ℕ) :
    decode F n s a b = decode D n s a b := by
  apply extract_congr; intro y hy; apply extract_congr; intro x hx
  have sampleEq : sample F n s x y = sample D n s x y := by
    unfold sample; apply sum_congr rfl; intro m _
    rw [agree (x + 1 + (y + 1)) (by omega)]
  rw [sampleEq]

/-- **Correctness of the chromatic decoder.** For a finite forest `G` with `n` vertices and
natural numbers `s`, `a`, `b`, feeding the chromatic profile counts of `G` and `n` to the
graph-independent formula `decode` returns `subsetCount G s a b`, the number of `s`-vertex
subsets inducing `a` edges whose complements induce `b` edges. Its value is thus a
nonnegative integer.

Source: Liu and Tang, [Definition 2.2 and Prop. 2.4, p. 4](https://arxiv.org/pdf/2411.18972v2#page=4); explicit coefficient reconstruction. -/
public theorem decode_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (acy : G.IsAcyclic) (s a b : ℕ) : decode (chromaticProfileCount G) (Fintype.card V) s a b =
      (subsetCount G s a b : ℚ) := by
  classical
  let I := {S : Finset V // S.card = s}
  let A (S : I) := inside G S.val; let B (S : I) := inside G S.valᶜ
  have bound (S : I) : A S ≤ s := S.property ▸ cap_inside acy S.val
  have bound' (S : I) : B S ≤ Fintype.card V - s := by
    have e := cap_inside acy S.valᶜ; rwa [Finset.card_compl, S.property] at e
  -- First isolate the inside exponent; interpolate the resulting outside coefficients.
  have row (y : ℕ) : extract s a (fun x => ∑ S : I, ratio x ^ A S * ratio y ^ B S) =
    ∑ S : I, (if A S = a then (1 : ℚ) else 0) * ratio y ^ B S := by
    simpa only [mul_comm, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] using
      extract_moment s a A (fun S => ratio y ^ B S) bound
  unfold decode
  simp_rw [moment G acy]
  change extract _ b (fun y => extract s a (fun x => ∑ S : I, ratio x ^ A S * ratio y ^ B S)) = _
  simp_rw [row]
  rw [extract_moment _ _ B _ bound']
  unfold subsetCount
  push_cast; apply sum_congr rfl; intro S _; dsimp [A, B]; split_ifs <;> simp_all

/-- **Chromatic profiles determine both induced edge counts.** Two finite forests with the
same chromatic symmetric function have the same vertex-subset table at every size and
pair of internal edge counts. In particular the assertion holds for trees on different
label types. No graph isomorphism or equality of the labeled subsets is asserted.

Source: Liu and Tang, [Prop. 2.4, pp. 4–5](https://arxiv.org/pdf/2411.18972v2#page=4), determination of the generalized degree polynomial; here proved by two finite palettes. -/
public theorem subsetCount_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {G :
    SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
      (forestG : G.IsAcyclic) (forestH : H.IsAcyclic) (same : SameChromaticSymmetricFunction G H)
        (s a b : ℕ) : subsetCount G s a b = subsetCount H s a b := by
  have eqF : chromaticProfileCount G = chromaticProfileCount H := funext (fun k => funext (same k))
  have eq := decode_eq G forestG s a b; rw [eqF, same_order same, decode_eq H forestH] at eq
  exact_mod_cast eq.symm

/-- **Boundary edges of a vertex subset.** Count actual edges that are wholly in neither
side of the cut: each such edge has one endpoint on either side. No orientation is counted.

Source: Liu and Tang, [§2.3 and Definition 2.2, pp. 3–4](https://arxiv.org/pdf/2411.18972v2#page=4), the boundary statistic. -/
@[expose] public def boundary [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
      (G.edgeFinset.filter (fun e => ¬e.toFinset ⊆ S ∧ ¬e.toFinset ⊆ Sᶜ)).card

private lemma edge_total [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : inside G S + inside G Sᶜ + boundary G S = G.edgeFinset.card := by
  classical
  let E := G.edgeFinset
  let P (e : Sym2 V) := e.toFinset ⊆ S
  let Q (e : Sym2 V) := e.toFinset ⊆ Sᶜ; have exc (e : Sym2 V) (q : Q e) : ¬P e := by
    intro p; have m := Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e); exact mem_compl.mp (q m) (p m)
  have h := card_filter_add_card_filter_not (s := E) P
  have h' := card_filter_add_card_filter_not (s := E.filter (fun e => ¬P e)) Q
  simp only [filter_filter] at h'; have same : E.filter (fun e => ¬P e ∧ Q e) = E.filter Q := by
    ext e; simp [and_iff_right_of_imp (exc e)]
  rw [same] at h'
  unfold inside boundary
  rw [← G.card_filter_edgeFinset_toFinset_subset S, ← G.card_filter_edgeFinset_toFinset_subset Sᶜ]
  change (E.filter P).card + (E.filter Q).card + (E.filter (fun e => ¬P e ∧ ¬Q e)).card = E.card
  omega

/-- **Generalized degree coefficient.** The coefficient at `x^s y^d z^a` counts vertex
subsets of size `s` with `d` boundary edges and `a` internal edges. Empty and full subsets
are included, without requiring the selected vertices to be connected.

Source: Liu and Tang, [Definition 2.2, p. 4](https://arxiv.org/pdf/2411.18972v2#page=4), the polynomial introduced by Crew. -/
@[expose] public def degreeCoeff [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] (s d a : ℕ) : ℕ := ∑ S : {S : Finset V // S.card =
      s}, if boundary G S.val = d ∧ inside G S.val = a then 1 else 0

private lemma reindex [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s d a : ℕ) : degreeCoeff G s d a = if a + d ≤ G.edgeFinset.card then subsetCount G s a
      (G.edgeFinset.card - (a + d)) else 0 := by
  classical
  by_cases h : a + d ≤ G.edgeFinset.card
  · rw [ite_eq_left h]
    apply sum_congr rfl; intro S _; have total := edge_total G S.val; congr 1; apply propext; omega
  · rw [ite_eq_right h]
    apply sum_eq_zero; intro S _; have total := edge_total G S.val; apply ite_eq_right; omega

private lemma edge_cap {U : Type*} [Fintype U] (J : SimpleGraph U) [DecidableRel J.Adj] (j :
    J.IsAcyclic) : J.edgeFinset.card ≤ Fintype.card U := by
  have eq := j.ncard_edgeSet_add_card_connectedComponent
  rw [← J.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α := U)] at eq; omega

private lemma forest_edges_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H :
    SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (g : G.IsAcyclic) (h : H.IsAcyclic)
      (same : SameChromaticSymmetricFunction G H) : G.edgeFinset.card = H.edgeFinset.card := by
  classical
  obtain ⟨e, _⟩ := align same 2
  have cnt := Nat.card_congr e
  rw [forest_colors G g 1, forest_colors H h 1] at cnt; simp only [one_pow, mul_one] at cnt
  have diff := (Nat.pow_right_injective (by decide : 1 < 1 + 1)) cnt; have card := same_order same
  have a := edge_cap G g; have b := edge_cap H h; omega

/-- **Equality of generalized degree polynomials, coefficient by coefficient.** For two
finite forests `G` and `H` with the same chromatic symmetric function and all natural numbers
`s`, `d`, `a`, `degreeCoeff G s d a = degreeCoeff H s d a`: the two forests have equally many
vertex subsets of size `s` with `d` boundary edges and `a` internal edges.

Source: Liu and Tang, [Prop. 2.4, p. 4](https://arxiv.org/pdf/2411.18972v2#page=4), coefficient consequence, extending the tree result of Aliste-Prieto et al. (not read; unverified) -/
public theorem degreeCoeff_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : G.IsAcyclic) (h : H.IsAcyclic) (same : SameChromaticSymmetricFunction G H) (s d a : ℕ) :
    degreeCoeff G s d a = degreeCoeff H s d a := by
  rw [reindex, reindex, forest_edges_eq g h same, subsetCount_eq g h same]

private lemma singleton_stats [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : inside G {v} = 0 ∧ boundary G {v} = G.degree v := by
  classical
  have no (e : Sym2 V) (m : e ∈ G.edgeFinset) : ¬e.toFinset ⊆ {v} := by
    intro sub
    have a := mem_singleton.mp (sub (Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e)))
    have b := mem_singleton.mp (sub (Sym2.mem_toFinset.mpr (Sym2.out_snd_mem e)))
    have ed : G.Adj e.out.1 e.out.2 := by
      rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact mem_edgeFinset.mp m
    exact ed.ne (a.trans b.symm)
  constructor
  · unfold inside
    rw [← G.card_filter_edgeFinset_toFinset_subset]; rw [filter_eq_empty_iff.mpr no]; rfl
  · rw [boundary, ← G.card_incidenceFinset_eq_degree v, G.incidenceFinset_eq_filter]
    congr 1; apply filter_congr; intro e m; rw [and_iff_right (no e m)]; simp [Finset.subset_iff]

private noncomputable def singles : V ≃ {S : Finset V // S.card = 1} := by
  classical
  apply Equiv.ofBijective (fun v => (⟨{v}, by simp⟩ : {S : Finset V // S.card = 1})); constructor
  · intro a b h; simpa using congrArg Subtype.val h
  · intro S; obtain ⟨v, eq⟩ := Finset.card_eq_one.mp S.property; exact ⟨v, Subtype.ext eq.symm⟩

private lemma singleton_coeff [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : degreeCoeff G 1 d 0 =
      (univ.filter (fun v => G.degree v = d)).card := by
  classical
  trans ∑ v, if G.degree v = d then 1 else 0
  · unfold degreeCoeff
    symm
    apply Fintype.sum_equiv (singles (V := V))
    intro v
    change (if G.degree v = d then 1 else 0) =
      (if boundary G {v} = d ∧ inside G {v} = 0 then 1 else 0)
    simp [singleton_stats G v]
  · simp

/-- **Degree multiplicities of a forest.** For two finite forests `G` and `H` with the same
chromatic symmetric function and every natural number `d`, `G` and `H` have equally many
vertices of degree `d`, including degree zero.

Source: Liu and Tang, [§2.3, p. 4](https://arxiv.org/pdf/2411.18972v2#page=4), singleton coefficients. -/
public theorem degree_counts_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H :
    SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (g : G.IsAcyclic) (h : H.IsAcyclic)
      (same : SameChromaticSymmetricFunction G H) (d : ℕ) : (univ.filter (fun v => G.degree v =
        d)).card = (univ.filter (fun w => H.degree w = d)).card := by
  classical
  -- A singleton has no internal edge, and its boundary edges are exactly its incident edges.
  simpa only [← singleton_coeff] using degreeCoeff_eq g h same 1 d 0

/-- **Connected induced subtrees by size and boundary.** For a finite forest `G` and natural
numbers `s`, `d`, the generalized degree coefficient `degreeCoeff G (s+1) d s` (the number of
vertex subsets of size `s+1` with `d` boundary edges and `s` internal edges) equals the number
of vertex subsets of size `s+1` with `d` boundary edges that induce a tree.

Source: Liu and Tang, [§2.3, Definition 2.2, pp. 3–4](https://arxiv.org/pdf/2411.18972v2#page=4); the subtree count is derived here. -/
public theorem subtree_coeff [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] (g : G.IsAcyclic) (s d : ℕ) : degreeCoeff G (s + 1) d s =
      Nat.card {S : Finset V // S.card = s + 1 ∧ boundary G S = d ∧
        (G.induce (S : Set V)).IsTree} := by
  classical
  let A := {S : Finset V // S.card = s + 1}
  -- In a forest, a subset of size `s+1` induces a tree exactly when it has `s` internal edges.
  have eq (S : A) : (G.induce (S.val : Set V)).IsTree ↔ inside G S.val = s := by
    let J := G.induce (S.val : Set V)
    have ac := g.induce (S.val : Set V)
    rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
    simp only [ac, true_and]
    rw [← J.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α :=
      ↥(S.val : Set V)), show Fintype.card ↥(S.val : Set V) = s + 1 from
        (Fintype.card_coe _).trans S.property]
    exact Nat.add_right_cancel_iff
  let E : {S : A // boundary G S.val = d ∧ inside G S.val = s} ≃ {S : Finset V // S.card = s + 1 ∧
    boundary G S = d ∧ (G.induce (S : Set V)).IsTree} :=
      ⟨fun S => ⟨S.val.val, S.val.property, S.property.1, (eq _).mpr S.property.2⟩, fun S =>
        ⟨⟨S.val, S.property.1⟩, S.property.2.1, (eq _).mp S.property.2.2⟩, fun _ => rfl,
          fun _ => rfl⟩
  rw [← Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold degreeCoeff; simp [sum_boole, A]

/-- **Subtree boundary counts are chromatic invariants.** Forests with equal chromatic
symmetric functions have equally many connected induced subtrees of each positive order
and boundary size, even when the forests have different vertex types.

Source: Liu and Tang, [§2.3, pp. 3–4](https://arxiv.org/pdf/2411.18972v2#page=4), connected subsets extracted from the generalized degree polynomial. -/
public theorem subtree_counts_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : G.IsAcyclic) (h : H.IsAcyclic) (same : SameChromaticSymmetricFunction G H) (s d : ℕ) :
    Nat.card {S : Finset V // S.card = s + 1 ∧ boundary G S = d ∧ (G.induce (S : Set V)).IsTree} =
      Nat.card {S : Finset W // S.card = s + 1 ∧ boundary H S = d ∧
        (H.induce (S : Set W)).IsTree} := by
  rw [← subtree_coeff G g, ← subtree_coeff H h]; exact degreeCoeff_eq g h same _ _ _

end SimpleGraph.ChromaticTreeSubset
