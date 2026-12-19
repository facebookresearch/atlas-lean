/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import MathlibExt.Probability.Combinatorics.FairRandomSubset
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-degree vertices in the disappearance window

In $G(n,p)$ the degrees of different vertices are not independent. To test whether
all $m$ marked degrees are small, first discard edges internal to the marks. The
remaining marked degrees are independent binomials with $n-m$ trials. Requiring all
internal edges to be absent gives a lower bound; ignoring them gives an upper bound.
For two marks their shared edge gives an exact covariance and hence a variance formula.

When $np-\log n-d\log\log n\to c$, the bounds give Poisson binomial moments for the
count of vertices of degree at most $d$. A shifted inclusion–exclusion sum recovers
every atom. With high probability no vertex has smaller degree; taking the zero
atom gives the minimum-degree profile. All events refer to the independent-edge
graph `pairGraph`. No connectivity assertion or lower appearance window is claimed.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §3.1, (3.5)–(3.7)
and Theorem 3.2(iv), pp. 59–60; Theorem 3.1(ii) for the isolated-vertex benchmark.
The finite sandwich, covariance calculation and minimum-degree reduction are derived here.
-/

noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter Topology unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices (pairsAt card_pairsAt)
namespace MathlibExt.Combinatorics.RandomGraphLowDegree

variable {n : ℕ}
local notation "V" => Fin n
local notation "Ω" => Pair n → Bool
private abbrev law {α : Type*} [Fintype α] (p : I) := randomSubsetLaw (fun _ : α ↦ p)
private abbrev G (n : ℕ) (p : I) := law (α := Pair n) p

/-- **Binomial atom for a star of potential edges.** Exactly $j$ of $N$ independent
edges with presence probability $p$ are present. This formula is zero for $j>N$.

Source: Frieze–Karoński, [§3.1, (3.5), p. 59](https://www.math.cmu.edu/~af1p/Book.pdf#page=69). -/
@[expose] public def binAtom (N j : ℕ) (p : I) : ℝ :=
  N.choose j * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (N - j)
/-- **Binomial lower tail.** The probability of at most $d$ successes among $N$
independent potential edges, including the zero-degree term.

Source: sum of the single-vertex degree masses of Frieze–Karoński,
[§3.1, (3.5), p. 59](https://www.math.cmu.edu/~af1p/Book.pdf#page=69). -/
@[expose] public def binTail (N d : ℕ) (p : I) := ∑ j ∈ range (d + 1), binAtom N j p

section Blocks
variable {α β : Type*}
private def onCount (D : Finset α) (w : α → Bool) := (D.filter (fun i ↦ w i = true)).card
private def Local (D : Finset α) (E : Set (α → Bool)) :=
  ∀ a b, (∀ i ∈ D, a i = b i) → (a ∈ E ↔ b ∈ E)
private lemma local_count (D : Finset α) (f : ℕ → Prop) : Local D {w | f (onCount D w)} := by
  intro a b h
  have e : D.filter (fun i ↦ a i = true) = D.filter (fun i ↦ b i = true) :=
    filter_congr fun i hi ↦ by rw [h i hi]
  simp [onCount, e]
private lemma local_avoid (D : Finset α) : Local D (avoidEvent D) := by
  intro a b h; change (∀ i ∈ D, a i = false) ↔ ∀ i ∈ D, b i = false
  constructor <;> intro hh i hi <;> simpa [← h i hi] using hh i hi
private lemma local_on (D : Finset α) : Local D (containsEvent D) := by
  intro a b h; change (∀ i ∈ D, a i = true) ↔ ∀ i ∈ D, b i = true
  constructor <;> intro hh i hi <;> simpa [← h i hi] using hh i hi
private lemma factor [Fintype α] (p : I) {D H : Finset α} {E F : Set (α → Bool)}
    (dis : Disjoint D H) (e : Local D E) (f : Local H F) :
    (law p).real (E ∩ F) = (law p).real E * (law p).real F := by
  classical
  let patch (s : Finset α) (w : s → Bool) (i : α) := if h : i ∈ s then w ⟨i, h⟩ else false
  have pull (s : Finset α) (U : Set (α → Bool)) (loc : Local s U) : U =
      (fun w : α → Bool ↦ fun i : s ↦ w i) ⁻¹' {z | patch s z ∈ U} := by
    ext w; exact loc _ _ fun i hi ↦ by simp [patch, hi]
  have indep : iIndepFun (fun i (w : α → Bool) ↦ w i) (law p) := iIndepFun_randomSubsetLaw _
  have eq :=
    (indep.indepFun_finset D H dis (fun i ↦ measurable_pi_apply i)).measure_inter_preimage_eq_mul
      {z | patch D z ∈ E} {z | patch H z ∈ F}
      (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  rw [pull D E e, pull H F f, measureReal_def, measureReal_def, measureReal_def, eq,
    ENNReal.toReal_mul]
private lemma local_all [DecidableEq α] (s : Finset β) (D : β → Finset α)
    (U : β → Set (α → Bool)) (h : ∀ i ∈ s, Local (D i) (U i)) :
    Local (s.biUnion D) {w | ∀ i ∈ s, w ∈ U i} := by
  intro a b eq; apply forall_congr'; intro i; apply forall_congr'; intro hi
  exact h i hi a b fun j hj ↦ eq j (mem_biUnion.mpr ⟨i, hi, hj⟩)
private lemma product [Fintype α] (p : I) (s : Finset β) (D : β → Finset α)
    (U : β → Set (α → Bool)) (h : ∀ i ∈ s, Local (D i) (U i))
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j)) :
    (law p).real {w | ∀ i ∈ s, w ∈ U i} = ∏ i ∈ s, (law p).real (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have sub : s ⊆ insert i s := subset_insert ..
    have ds : Disjoint (D i) (s.biUnion D) := by
      apply disjoint_left.mpr; intro e he hs
      obtain ⟨j, hj, hje⟩ := mem_biUnion.mp hs
      exact (disjoint_left.mp (dis i (mem_insert_self ..) j (sub hj)
        (fun z ↦ hi (z ▸ hj)))) he hje
    rw [show {w | ∀ j ∈ insert i s, w ∈ U j} = U i ∩ {w | ∀ j ∈ s, w ∈ U j} by ext; simp,
      prod_insert hi, factor p ds (h i (mem_insert_self ..))
      (local_all s D U (fun j hj ↦ h j (sub hj))),
      ih (fun j hj ↦ h j (sub hj)) (fun a ha b hb ↦ dis a (sub ha) b (sub hb))]
private lemma atom_on [Fintype α] (p : I) (D : Finset α) (k : ℕ) :
    (law p).real {w | onCount D w = k} = binAtom D.card k p := by
  classical
  let μ := law (α := α) p
  have atom (s : Finset α) (hs : s ⊆ D) : μ.real {w | D.filter (fun i ↦ w i = true) = s} =
      (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (D.card - s.card) := by
    have eq : {w | D.filter (fun i ↦ w i = true) = s} = containsEvent s ∩ avoidEvent (D \ s) := by
      ext w; change (D.filter _ = s) ↔ (∀ i ∈ s, w i = true) ∧ ∀ i ∈ D \ s, w i = false
      constructor
      · intro e
        refine ⟨fun i hi ↦ (mem_filter.mp
          (show i ∈ D.filter (fun j ↦ w j = true) from e.symm ▸ hi)).2, ?_⟩
        intro i hi; cases h : w i with
        | false => rfl
        | true => exact ((mem_sdiff.mp hi).2 (e ▸ mem_filter.mpr ⟨(mem_sdiff.mp hi).1, h⟩)).elim
      · rintro ⟨on, off⟩; ext i; by_cases hi : i ∈ s
        · simp [hi, hs hi, on i hi]
        · by_cases hD : i ∈ D <;> simp [hi, hD,
            show i ∈ D → w i = false from fun u ↦ off i (mem_sdiff.mpr ⟨u, hi⟩)]
    rw [eq, factor p (disjoint_sdiff_self_right) (local_on _) (local_avoid _),
      randomSubsetLaw_real_containsEvent, randomSubsetLaw_real_avoidEvent]
    simp [card_sdiff_of_subset hs]
  have eq : {w | onCount D w = k} =
      ⋃ s ∈ D.powersetCard k, {w | D.filter (fun i ↦ w i = true) = s} := by
    ext w; simp [onCount, mem_powersetCard, filter_subset]
  rw [eq, measureReal_biUnion_finset
    (f := fun s : Finset α ↦ {w : α → Bool | D.filter (fun i ↦ w i = true) = s})
    (fun i _ j _ ne ↦ Set.disjoint_left.mpr fun w hi hj ↦ ne (hi.symm.trans hj))
    (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  calc _ = ∑ _s ∈ D.powersetCard k, (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (D.card - k) := by
         apply sum_congr rfl; intro s hs
         rw [atom s (mem_powersetCard.mp hs).1, (mem_powersetCard.mp hs).2]
       _ = _ := by simp [binAtom, mul_assoc]
private lemma tail_on [Fintype α] (p : I) (D : Finset α) (d : ℕ) :
    (law p).real {w | onCount D w ≤ d} = binTail D.card d p := by
  have eq : {w | onCount D w ≤ d} = ⋃ j ∈ range (d + 1), {w | onCount D w = j} := by ext; simp
  rw [eq, measureReal_biUnion_finset (f := fun j ↦ {w | onCount D w = j})
    (fun i _ j _ ne ↦ Set.disjoint_left.mpr fun w hi hj ↦ ne (hi.symm.trans hj))
    (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  simp_rw [atom_on]; rfl
end Blocks

/-- **Decidable edge test for the sampled graph.** Distinct vertices are adjacent
precisely when their pair has been selected. This lets finite tests enumerate the
same graph degrees as the general probability statements.

Source: independent-edge model in Frieze–Karoński,
[§3.1, p. 57](https://www.math.cmu.edu/~af1p/Book.pdf#page=67). -/
public instance decidableAdj (w : Ω) : DecidableRel (pairGraph w).Adj := fun i j ↦
  if h : i = j then isFalse (fun ⟨ne, _⟩ ↦ ne h) else
    if e : w ⟨{i, j}, card_pair h⟩ = true then isTrue ⟨h, e⟩ else isFalse (fun ⟨_, on⟩ ↦ e on)
private def edge (i j : V) (h : i ≠ j) : Pair n := ⟨{i, j}, card_pair h⟩
private def row (s : Finset V) (v : V) := (pairsAt v).filter (fun e ↦ ¬ e.val ⊆ s)
private lemma ends {e : Pair n} {i : V} (hi : i ∈ e.val) : ∃ j, ∃ h : i ≠ j, e = edge i j h := by
  obtain ⟨x, y, xy, h⟩ := card_eq_two.mp e.2; rw [h, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨y, xy, Subtype.ext h⟩
  · exact ⟨x, Ne.symm xy, Subtype.ext (h.trans (pair_comm ..))⟩
private lemma mem_row {s : Finset V} {v : V} (hv : v ∈ s) {e : Pair n} :
    e ∈ row s v ↔ ∃ j ∉ s, ∃ h : v ≠ j, e = edge v j h := by
  constructor
  · intro h; obtain ⟨a, b⟩ := mem_filter.mp h
    obtain ⟨j, ne, rfl⟩ := ends (show v ∈ e.val by simpa [pairsAt] using a)
    exact ⟨j, by
      intro hj; exact b (by simp [edge, insert_subset_iff, singleton_subset_iff, hv, hj]), ne, rfl⟩
  · rintro ⟨j, hj, ne, rfl⟩
    simp [row, pairsAt, edge, insert_subset_iff, singleton_subset_iff, hv, hj]
private lemma edge_back {i x y : V} {a : i ≠ x} {b : i ≠ y} (h : edge i x a = edge i y b) :
    x = y := by
  have e : ({i, x} : Finset V) = {i, y} := congrArg Subtype.val h
  have mem : x ∈ ({i, y} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self x)
  simpa [Ne.symm a] using mem
private def degOn (w : Ω) (i : V) (T : Finset V) := (T.filter (fun j ↦ (pairGraph w).Adj i j)).card
private lemma on_row (w : Ω) {s : Finset V} {i : V} (hi : i ∈ s) :
    onCount (row s i) w = degOn w i sᶜ := by
  symm; unfold degOn onCount
  let mk (j : V) (hj : j ∈ sᶜ.filter (fun j ↦ (pairGraph w).Adj i j)) :=
    edge i j (mem_filter.mp hj).2.choose
  apply card_bij mk
  · intro j hj; obtain ⟨oj, aj⟩ := mem_filter.mp hj; obtain ⟨ne, on⟩ := aj
    exact mem_filter.mpr ⟨(mem_row hi).mpr ⟨j, mem_compl.mp oj, ne, rfl⟩, on⟩
  · intro x hx y hy eq; exact edge_back eq
  · intro e he; obtain ⟨hr, on⟩ := mem_filter.mp he
    obtain ⟨j, oj, ne, rfl⟩ := (mem_row hi).mp hr
    exact ⟨j, mem_filter.mpr ⟨mem_compl.mpr oj, ne, on⟩, rfl⟩
private lemma rowsize {s : Finset V} {i : V} (hi : i ∈ s) : (row s i).card = n - s.card := by
  have e := on_row (fun _ ↦ true) hi
  have adj (j : V) (hj : j ∈ sᶜ) : (pairGraph (fun _ ↦ true)).Adj i j :=
    ⟨fun h ↦ mem_compl.mp hj (h ▸ hi), rfl⟩
  simpa [onCount, degOn, filter_eq_self.mpr adj, card_compl] using e
private lemma row_disjoint (s : Finset V) {i j : V} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    Disjoint (row s i) (row s j) := by
  apply disjoint_left.mpr; intro e a b; obtain ⟨k, ok, nk, rfl⟩ := (mem_row hi).mp a
  have v : j ∈ ({i, k} : Finset V) := by
    have := (mem_filter.mp b).1; simpa [pairsAt, edge] using this
  rcases mem_insert.mp v with v | v
  · exact ne v.symm
  · exact ok ((mem_singleton.mp v) ▸ hj)
private lemma internal_disjoint (s : Finset V) : Disjoint (pairsIn s) (s.biUnion (row s)) := by
  apply disjoint_left.mpr; intro e he hb; obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb
  exact (mem_filter.mp hi).2 (by simpa [pairsIn] using he)
private lemma split_degree (w : Ω) (s : Finset V) (i : V) :
    (pairGraph w).degree i = degOn w i s + degOn w i sᶜ := by
  have l : (pairGraph w).neighborFinset i = univ.filter (fun j ↦ (pairGraph w).Adj i j) := by
    ext; simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, l]; unfold degOn
  rw [← card_union_of_disjoint
    (disjoint_left.mpr (by
      intro x a b; exact mem_compl.mp (mem_filter.mp b).1 (mem_filter.mp a).1)),
    ← filter_union]; simp

/-- **Vertices of low degree.** The actual vertices whose degree in the Bernoulli
edge graph is at most $d$. Its cardinality is the obstruction to minimum degree
at least $d+1$ on a nonempty vertex set.

Source: lower-degree count derived from Frieze–Karoński,
[§3.1, (3.5)–(3.7), pp. 59–60](https://www.math.cmu.edu/~af1p/Book.pdf#page=69). -/
@[expose] public def low (w : Ω) (d : ℕ) : Finset V :=
  univ.filter fun i ↦ (pairGraph w).degree i ≤ d
private lemma low_iff (w : Ω) (d : ℕ) (i : V) : i ∈ low w d ↔ (pairGraph w).degree i ≤ d := by
  simp [low]

/-- **Marked-vertex sandwich.** For a set of $m$ marked vertices, let $F$ be the
binomial lower tail with $n-m$ trials. The probability all marked degrees are at
most $d$ lies between $(1-p)^{\binom m2}F^m$ and $F^m$. No independence of full
vertex degrees is assumed; only the stars to unmarked vertices are disjoint.

Source: finite sandwich derived here for Frieze–Karoński,
[§3.1, Theorem 3.2(iv), p. 60](https://www.math.cmu.edu/~af1p/Book.pdf#page=70). -/
public theorem marked_bounds (s : Finset V) (d : ℕ) (p : I) :
    let F := binTail (n - s.card) d p
    let v := (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | s ⊆ low w d}
    (1 - (p : ℝ)) ^ (s.card.choose 2) * F ^ s.card ≤ v ∧ v ≤ F ^ s.card := by
  intro F v; let U (i : V) := {w | onCount (row s i) w ≤ d}
  let E : Set Ω := {w | ∀ i ∈ s, w ∈ U i}; let J := avoidEvent (pairsIn s)
  have loc (i : V) : Local (row s i) (U i) := local_count (row s i) (fun k ↦ k ≤ d)
  have mE : (G n p).real E = F ^ s.card := by
    rw [show (G n p).real E = _ from product p s (row s) U (fun i _ ↦ loc i)
      (fun i hi j hj ne ↦ row_disjoint s hi hj ne)]
    calc
      _ = ∏ _i ∈ s, F := prod_congr rfl (fun i hi ↦ by dsimp [U, F]; rw [tail_on, rowsize hi])
      _ = _ := prod_const _
  have mJE : (G n p).real (J ∩ E) = (1 - (p : ℝ)) ^ (s.card.choose 2) * F ^ s.card := by
    rw [factor p (internal_disjoint s) (local_avoid _)
      (local_all s (row s) U (fun i _ ↦ loc i)), mE]
    congr 1; rw [randomSubsetLaw_real_avoidEvent, prod_const, card_pairsIn]
  constructor
  · rw [← mJE]; apply measureReal_mono _ (measure_ne_top (G n p) _)
    intro w hw i hi; rw [low_iff, split_degree w s]
    have r := hw.2 i hi; change onCount (row s i) w ≤ d at r; rw [on_row w hi] at r
    have none : degOn w i s = 0 := by
      unfold degOn; rw [card_eq_zero, filter_eq_empty_iff]; intro j hj adj; obtain ⟨ne, on⟩ := adj
      have off := hw.1 (edge i j ne)
        (by simp [pairsIn, edge, insert_subset_iff, singleton_subset_iff, hi, hj])
      exact Bool.false_ne_true (off.symm.trans on)
    omega
  · rw [← mE]; apply measureReal_mono _ (measure_ne_top (G n p) _)
    intro w hw i hi; change onCount (row s i) w ≤ d; rw [on_row w hi]
    have l := (low_iff w d i).mp (hw hi); rw [split_degree w s] at l; omega

private lemma single_row {i : V} (w : Ω) : (pairGraph w).degree i = onCount (row {i} i) w := by
  rw [on_row w (mem_singleton_self i), split_degree w {i}]; simp [degOn]
/-- **Single-vertex lower tail.** The full degree has the lower-tail probabilities
of a binomial with $n-1$ trials, for every $p$ including the endpoints.

Source: Frieze–Karoński, [§3.1, (3.5), p. 59](https://www.math.cmu.edu/~af1p/Book.pdf#page=69). -/
public theorem one_vertex (i : V) (p : I) (d : ℕ) :
    (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | i ∈ low w d} = binTail (n - 1) d p := by
  have e : {w : Ω | i ∈ low w d} = {w | onCount (row {i} i) w ≤ d} := by
    ext w; rw [Set.mem_ofPred_eq, low_iff, single_row]; rfl
  rw [e, tail_on, rowsize (mem_singleton_self _), card_singleton]
private lemma inner_pair {i j : V} (ne : i ≠ j) (w : Ω) (v : V) (hv : v ∈ ({i, j} : Finset V)) :
    degOn w v {i, j} = if w (edge i j ne) then 1 else 0 := by
  have adj : (pairGraph w).Adj i j ↔ w (edge i j ne) = true := ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ne, h⟩⟩
  have rev := ((pairGraph w).adj_comm j i).trans adj
  rcases mem_insert.mp hv with v1 | v2
  · subst v; cases e : w (edge i j ne) <;> simp [degOn, filter_insert, filter_singleton, adj, e]
  · have v1 := mem_singleton.mp v2; subst v; cases e : w (edge i j ne) <;>
      simp [degOn, filter_insert, filter_singleton, rev, e]
private lemma pair_mark (i j : V) (ne : i ≠ j) (p : I) (d : ℕ) (T : Finset V) (sub : T ⊆ {i, j}) :
    let F := binTail (n - 2) d p; let b := binAtom (n - 2) d p
    (G n p).real {w | T ⊆ low w d} = (1 - (p : ℝ)) * F ^ T.card + (p : ℝ) * (F - b) ^ T.card := by
  intro F b; let s : Finset V := {i, j}; let k := edge i j ne
  have cardS : s.card = 2 := card_pair ne
  let E (f : ℕ → Prop) : Set Ω := {w | ∀ v ∈ T, f (onCount (row s v) w)}
  have m (f : ℕ → Prop) : (G n p).real (E f) =
      ∏ v ∈ T, (G n p).real {w | f (onCount (row s v) w)} :=
    product p T (row s) _ (fun v _ ↦ local_count (row s v) f)
      (fun v hv z hz ↦ row_disjoint s (sub hv) (sub hz))
  have lt (v : V) (hv : v ∈ T) : (G n p).real {w | onCount (row s v) w < d} = F - b := by
    let X := onCount (row s v)
    have eq : {w | X w < d} = {w | X w ≤ d} \ {w | X w = d} := by ext; simp [lt_iff_le_and_ne]
    have incl : {w | X w = d} ⊆ {w | X w ≤ d} := fun _ h ↦ Eq.le h
    change (G n p).real {w | X w < d} = _
    rw [eq, measureReal_sdiff incl (Set.toFinite _).measurableSet]
    dsimp only [X]; rw [tail_on, atom_on, rowsize (sub hv), cardS]
  have big : (G n p).real (E (· ≤ d)) = F ^ T.card := by
    rw [m (· ≤ d)]; calc
      _ = ∏ _v ∈ T, F := prod_congr rfl (fun v hv ↦ by rw [tail_on, rowsize (sub hv), cardS])
      _ = _ := prod_const _
  have small : (G n p).real (E (· < d)) = (F - b) ^ T.card := by
    rw [m (· < d), prod_congr rfl lt, prod_const]
  have dis : Disjoint {k} (T.biUnion (row s)) := by
    apply disjoint_left.mpr; intro e ek h; have eq := mem_singleton.mp ek
    obtain ⟨v, hv, vr⟩ := mem_biUnion.mp h
    exact (mem_filter.mp vr).2 (by rw [eq]; exact Subset.rfl)
  have loc (f : ℕ → Prop) : Local (T.biUnion (row s)) (E f) :=
    local_all T _ _ (fun v _ ↦ local_count (row s v) f)
  have off : avoidEvent {k} = {w | w k = false} := by ext; simp [avoidEvent]
  have on : containsEvent {k} = {w | w k = true} := by ext; simp [containsEvent]
  have C (w : Ω) : (T ⊆ low w d) ↔
      ∀ v ∈ T, (if w k then 1 else 0) + onCount (row s v) w ≤ d := by
    apply forall_congr'; intro v; apply forall_congr'; intro hv
    rw [low_iff, split_degree w s, inner_pair ne w v (sub hv), on_row w (sub hv)]
  have eq : {w : Ω | T ⊆ low w d} =
      (avoidEvent {k} ∩ E (· ≤ d)) ∪ (containsEvent {k} ∩ E (· < d)) := by
    rw [off, on]; ext w; rw [Set.mem_ofPred_eq, C]; cases k0 : w k <;> simp [k0, E, Nat.one_add]
  rw [eq, measureReal_union (by
    rw [off, on]; exact Set.disjoint_left.mpr fun w a b ↦ Bool.false_ne_true (a.1.symm.trans b.1))
    (Set.toFinite _).measurableSet, factor p dis (local_avoid _) (loc (· ≤ d)),
    factor p dis (local_on _) (loc (· < d)), big, small,
    randomSubsetLaw_real_avoidEvent, randomSubsetLaw_real_containsEvent]; simp

/-- **Covariance of low-degree indicators at distinct vertices.** For two different
vertices, the excess of the joint probability over the product of its marginals is
$p(1-p)\Pr(\mathrm{Bin}(n-2,p)=d)^2$. Their shared edge is the only dependence. For a
vertex paired with itself the covariance is its indicator variance instead.

Source: derived here by conditioning on the shared edge in Frieze–Karoński's
[§3.1 degree model, pp. 57–60](https://www.math.cmu.edu/~af1p/Book.pdf#page=67). -/
public theorem pair_covariance (i j : V) (ne : i ≠ j) (p : I) (d : ℕ) :
    let μ := randomSubsetLaw (fun _ : Pair n ↦ p)
    μ.real {w | i ∈ low w d ∧ j ∈ low w d} - μ.real {w | i ∈ low w d} * μ.real {w | j ∈ low w d} =
      (p : ℝ) * (1 - (p : ℝ)) * (binAtom (n - 2) d p) ^ 2 := by
  intro μ
  have a := pair_mark i j ne p d {i} (by simp)
  have b := pair_mark i j ne p d {j} (by simp)
  have c := pair_mark i j ne p d {i, j} Subset.rfl
  simp only [singleton_subset_iff, insert_subset_iff, card_pair ne, card_singleton,
    pow_one] at a b c
  change (G n p).real _ - (G n p).real _ * (G n p).real _ = _; rw [a, b, c]; ring

private def moment (n d r : ℕ) (p : I) := ∫ w, ((low w d).card.choose r : ℝ) ∂G n p
private lemma moments (n d r : ℕ) (p : I) :
    let M := (n.choose r : ℝ) * (binTail (n - r) d p) ^ r
    (1 - (p : ℝ)) ^ (r.choose 2) * M ≤ moment n d r p ∧ moment n d r p ≤ M := by
  intro M; let ss := (univ : Finset (Fin n)).powersetCard r
  have expansion : moment n d r p = ∑ s ∈ ss, (G n p).real {w | s ⊆ low w d} := by
    have e (w : Pair n → Bool) : ((low w d).card.choose r : ℝ) =
        ∑ s ∈ ss, ({w | s ⊆ low w d} : Set (Pair n → Bool)).indicator 1 w := by
      have eq : ss.filter (· ⊆ low w d) = (low w d).powersetCard r := by ext s; simp [ss, and_comm]
      simp [Set.indicator_apply, eq]
    unfold moment; simp_rw [e]; rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [integral_indicator_one (Set.toFinite _).measurableSet]
  have card (s) (hs : s ∈ ss) : s.card = r := (mem_powersetCard.mp hs).2
  have h (s) (hs : s ∈ ss) := marked_bounds s d p
  have cnt : ss.card = n.choose r := by simp [ss]
  rw [expansion]; constructor
  · calc _ = ∑ _s ∈ ss, (1 - (p : ℝ)) ^ (r.choose 2) * (binTail (n - r) d p) ^ r := by
           simp [M, cnt]; ring
         _ ≤ _ := sum_le_sum (fun s hs ↦ by simpa only [card s hs] using (h s hs).1)
  · calc _ ≤ ∑ _s ∈ ss, (binTail (n - r) d p) ^ r :=
           sum_le_sum (fun s hs ↦ by simpa only [card s hs] using (h s hs).2)
         _ = _ := by simp [M, cnt]

private def Window (p : ℕ → I) (d : ℕ) (c : ℝ) :=
  Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n - d * Real.log (Real.log n)) atTop (𝓝 c)
private lemma logRatio (k : ℕ) : Tendsto (fun n : ℕ ↦ Real.log n ^ k / n) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    tendsto_natCast_atTop_atTop
private lemma correction (p : ℕ → I) (hp : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0))
    (sq : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.exp (n * ((p n : ℝ) + Real.log (1 - p n)))) atTop (𝓝 1) := by
  have hl := sq.neg.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hp) (by norm_num)
  simp only [neg_zero, zero_div] at hl
  have z : Tendsto (fun n : ℕ ↦ n * ((p n : ℝ) + Real.log (1 - p n))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [hp.eventually (gt_mem_nhds one_pos)] with n hn
      have q : 0 < 1 - (p n : ℝ) := sub_pos.mpr hn; have a := Real.one_sub_inv_le_log_of_pos q
      change _ / (1 - (p n : ℝ)) ≤ _; rw [div_le_iff₀ q]
      have b := mul_le_mul_of_nonneg_right a q.le; rw [sub_mul, inv_mul_cancel₀ q.ne', one_mul] at b
      nlinarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)]
    · filter_upwards [hp.eventually (gt_mem_nhds one_pos)] with n hn
      have a := Real.log_le_sub_one_of_pos (sub_pos.mpr hn)
      nlinarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n)]
  simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto _).comp z
private lemma scales {p : ℕ → I} {d : ℕ} {c : ℝ} (h : Window p d c) :
    Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ n * (p n : ℝ) / Real.log n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ n * (Real.log n) ^ d * (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-c))) := by
  let L (n : ℕ) := Real.log n; let x (n : ℕ) := n * (p n : ℝ)
  let w (n : ℕ) := x n - L n - d * Real.log (L n)
  have hw : Tendsto w atTop (𝓝 c) := h
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun n ↦ Real.log (L n) / L n) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, pow_one, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hl
  have norm : Tendsto (fun n ↦ x n / L n) atTop (𝓝 1) := by
    have v := ((tendsto_const_nhds (x := (1 : ℝ))).add (ll.const_mul (d : ℝ))).add
      (hw.mul (tendsto_inv_atTop_zero.comp hl))
    simp only [mul_zero, add_zero] at v; apply v.congr'
    filter_upwards [hl.eventually_ne_atTop 0] with n hn
    dsimp only [w, Function.comp_apply]; field_simp; ring
  have hp : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
    have t := norm.mul (logRatio 1); rw [mul_zero] at t; apply t.congr'
    filter_upwards [hl.eventually_ne_atTop 0, eventually_gt_atTop 0] with n hn hpos
    have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    change Real.log n ≠ 0 at hn; dsimp [x, L]; field_simp
  have sq : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) ^ 2) atTop (𝓝 0) := by
    have t := (norm.pow 2).mul (logRatio 2); rw [mul_zero] at t; apply t.congr'
    filter_upwards [hl.eventually_ne_atTop 0, eventually_gt_atTop 0] with n hn hpos
    have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    change Real.log n ≠ 0 at hn; dsimp [x, L]; field_simp
  have t := ((Real.continuous_exp.tendsto _).comp hw.neg).mul (correction p hp sq)
  rw [mul_one] at t
  refine ⟨hp, norm, t.congr' ?_⟩
  filter_upwards [hl.eventually_gt_atTop 0, eventually_gt_atTop 0,
    hp.eventually (gt_mem_nhds one_pos)] with n hlp hn hlt
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have q := sub_pos.mpr hlt
  change Real.exp (-(w n)) * Real.exp (n * ((p n : ℝ) + Real.log (1 - p n))) = _
  rw [← Real.exp_add, show - w n + n * ((p n : ℝ) + Real.log (1 - p n)) =
    Real.log n + d * Real.log (L n) + n * Real.log (1 - p n) by dsimp [w, x, L]; ring,
    Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log pos, Real.exp_log hlp, Real.exp_log q]

private lemma atom_limit {p : ℕ → I} {c : ℝ} {d : ℕ} (h : Window p d c) (a j : ℕ) (hj : j ≤ d) :
    Tendsto (fun n : ℕ ↦ n * binAtom (n - a) j (p n)) atTop
      (𝓝 (if j = d then Real.exp (-c) / d.factorial else 0)) := by
  obtain ⟨hp, ratio, base⟩ := scales h
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have inv := tendsto_inv_atTop_zero.comp hl
  have q : Tendsto (fun n ↦ 1 - (p n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  have qratio : Tendsto (fun n : ℕ ↦ ((n - a : ℕ) : ℝ) * (p n : ℝ) / Real.log n) atTop (𝓝 1) := by
    have e := ratio.sub ((hp.const_mul (a : ℝ)).mul inv); simp only [mul_zero, sub_zero] at e
    apply e.congr'; filter_upwards [eventually_ge_atTop a] with n hn
    dsimp only [Function.comp_apply]; rw [Nat.cast_sub hn]; ring
  have one : Tendsto (fun m : ℕ ↦ (m : ℝ) * (1 / (m : ℝ))) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm; field_simp
  have f := (ProbabilityTheory.tendsto_choose_mul_pow_atTop j one).comp (tendsto_sub_atTop_nat a)
  have all := ((((base.mul f).mul (qratio.pow j)).mul (inv.pow (d - j))).div
    (q.pow (a + j)) (by simp))
  have v : Real.exp (-c) * (1 ^ j / (j.factorial : ℝ)) * 1 ^ j * 0 ^ (d - j) / 1 ^ (a + j) =
      (if j = d then Real.exp (-c) / d.factorial else 0) := by
    by_cases eq : j = d <;> simp [eq, div_eq_mul_inv, show j ≠ d → d - j ≠ 0 by omega]
  rw [v] at all; apply all.congr'
  filter_upwards [eventually_ge_atTop (a + j + 1), hl.eventually_ne_atTop 0,
    q.eventually_ne one_ne_zero] with n hn hl0 hq
  have nz : ((n - a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - a ≠ 0 by omega)
  change (n : ℝ) * Real.log n ^ d * (1 - (p n : ℝ)) ^ n *
    ((n - a).choose j * (1 / ((n - a : ℕ) : ℝ)) ^ j) *
    (((n - a : ℕ) : ℝ) * (p n : ℝ) / Real.log n) ^ j *
    (Real.log n)⁻¹ ^ (d - j) / (1 - (p n : ℝ)) ^ (a + j) = _
  have powN : (1 - (p n : ℝ)) ^ n = (1 - (p n : ℝ)) ^ (n - a - j) * (1 - (p n : ℝ)) ^ (a + j) := by
    rw [← pow_add]; congr 1; omega
  have powL : Real.log n ^ d = Real.log n ^ j * Real.log n ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  change Real.log n ≠ 0 at hl0; unfold binAtom; rw [powN, powL]
  simp only [div_pow, mul_pow, inv_pow, one_pow]; field_simp
private lemma tail_limit {p : ℕ → I} {c : ℝ} {d : ℕ} (h : Window p d c) (a : ℕ) :
    Tendsto (fun n : ℕ ↦ n * binTail (n - a) d (p n)) atTop (𝓝 (Real.exp (-c) / d.factorial)) := by
  have e := tendsto_finsetSum (range (d + 1)) (f := fun j (n : ℕ) ↦ n * binAtom (n - a) j (p n))
    (fun j hj ↦ atom_limit h a j (by simpa using hj))
  simpa [binTail, mul_sum] using e
private lemma moments_limit {p : ℕ → I} {c : ℝ} {d : ℕ} (h : Window p d c) (k : ℕ) :
    Tendsto (fun n ↦ moment n d k (p n)) atTop
      (𝓝 ((Real.exp (-c) / d.factorial) ^ k / k.factorial)) := by
  have u := ProbabilityTheory.tendsto_choose_mul_pow_atTop k (tail_limit h k)
  have q : Tendsto (fun n ↦ 1 - (p n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (scales h).1
  have l := (q.pow (k.choose 2)).mul u; simp only [one_pow, one_mul] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    (.of_forall fun n ↦ (moments n d k (p n)).1)
    (.of_forall fun n ↦ (moments n d k (p n)).2)

private def slice (r k m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (k + j).choose k * r.choose (k + j)
private lemma slice_formula (r k m : ℕ) :
    slice r k m = (r.choose k : ℝ) * ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (r - k).choose j := by
  rw [slice, mul_sum]; apply sum_congr rfl; intro j _
  have e := Nat.choose_mul (n := r) (k := k + j) (s := k) (by omega)
  simp only [Nat.add_sub_cancel_left] at e
  have h : (r.choose (k + j) : ℝ) * (k + j).choose k = r.choose k * ((r - k).choose j : ℝ) := by
    exact_mod_cast e
  linear_combination (-1 : ℝ) ^ j * h
private lemma slice_bounds (r k m : ℕ) :
    slice r k (2 * m + 1) ≤ (if r = k then 1 else 0) ∧
      (if r = k then 1 else 0) ≤ slice r k (2 * m) := by
  rcases lt_trichotomy r k with lt | rfl | gt
  · have z (j) : r.choose (k + j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [slice, z, lt.ne]
  · simp [slice_formula (k := r) (r := r) _, sum_range_succ', Nat.choose_zero_succ]
  · let l := r - k - 1; have e : r - k = l + 1 := by dsimp [l]; omega
    have f (u : ℕ) : (∑ j ∈ range (u + 1), (-1 : ℝ) ^ j * (r - k).choose j) =
        (-1 : ℝ) ^ u * l.choose u := by
      rw [e]; exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := l) (m := u))
    simp only [slice_formula _ _ _, f, ite_eq_right (Ne.symm gt.ne), pow_add, pow_mul]; norm_num
    constructor <;> positivity
private def mass (n d k : ℕ) (p : I) := (G n p).real {w | (low w d).card = k}
private def trunc (n d k m : ℕ) (p : I) :=
  ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (k + j).choose k * moment n d (k + j) p
private lemma mass_bounds (n d k m : ℕ) (p : I) :
    trunc n d k (2 * m + 1) p ≤ mass n d k p ∧
      mass n d k p ≤ trunc n d k (2 * m) p := by
  let μ := G n p; let X (w : Pair n → Bool) := (low w d).card
  have val (j) : (∫ w, slice (X w) k j ∂μ) = trunc n d k j p := by
    simp [slice, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      integral_const_mul, trunc, moment, μ, X]
  let E := {w | X w = k}
  have point (w) : E.indicator (1 : (Pair n → Bool) → ℝ) w = if X w = k then 1 else 0 := by
    simp [E, Set.indicator]
  change _ ≤ μ.real E ∧ μ.real E ≤ _
  rw [← val, ← val, ← integral_indicator_one (Set.toFinite E).measurableSet]; constructor
  · exact integral_mono Integrable.of_finite Integrable.of_finite
      (fun w ↦ (point w).symm ▸ (slice_bounds (X w) k m).1)
  · exact integral_mono Integrable.of_finite Integrable.of_finite
      (fun w ↦ (point w).symm ▸ (slice_bounds (X w) k m).2)
private lemma low_limit {p : ℕ → I} {c : ℝ} {d : ℕ} (h : Window p d c) (k : ℕ) :
    let a := Real.exp (-c) / d.factorial
    Tendsto (fun n ↦ mass n d k (p n)) atTop (𝓝 (Real.exp (-a) * a ^ k / k.factorial)) := by
  intro a; let S (m : ℕ) := (∑ j ∈ range m, (-a) ^ j / j.factorial) * (a ^ k / k.factorial)
  have ser : Tendsto S atTop (𝓝 (Real.exp (-a) * a ^ k / k.factorial)) := by
    rw [mul_div_assoc, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-a)).tendsto_sum_nat.mul_const _
  have part (m) : Tendsto (fun n ↦ trunc n d k m (p n)) atTop (𝓝 (S (m + 1))) := by
    unfold S trunc; rw [sum_mul]; apply tendsto_finsetSum; intro j _
    have e := (moments_limit h (k + j)).const_mul ((-1 : ℝ) ^ j * (k + j).choose k)
    have fact : ((k + j).choose k : ℝ) * k.factorial * j.factorial = (k + j).factorial := by
      exact_mod_cast (show (k + j).choose k * k.factorial * j.factorial = (k + j).factorial by
        simpa only [Nat.add_sub_cancel_left]
          using Nat.choose_mul_factorial_mul_factorial (show k ≤ k + j by omega))
    change Tendsto _ _ (𝓝 ((-1 : ℝ) ^ j * (k + j).choose k *
      (a ^ (k + j) / (k + j).factorial))) at e
    convert! e using 2
    rw [pow_add, neg_eq_neg_one_mul a, mul_pow]; field_simp; rw [← fact]; ring
  apply tendsto_order.mpr; constructor
  · intro b hb; obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp ser |>.1 b hb)
    filter_upwards [tendsto_order.mp (part (2 * m + 1)) |>.1 b (hm _ (by omega))] with n hn
    exact hn.trans_le (mass_bounds n d k m (p n)).1
  · intro b hb; obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp ser |>.2 b hb)
    filter_upwards [tendsto_order.mp (part (2 * m)) |>.2 b (hm _ (by omega))] with n hn
    exact (mass_bounds n d k m (p n)).2.trans_lt hn

/-- **Poisson law for low-degree vertices.** If $np_n-\log n-d\log\log n\to c$ for
fixed natural $d$, the number of vertices of degree at most $d$ has limiting Poisson
point probabilities with mean $a=e^{-c}/d!$. The event counts vertices of the actual
independent-edge graph, not independent binomial surrogates.

Source: lower-tail version derived here from the marked-star sandwich and binomial
moments; compare Frieze–Karoński,
[§3.1, Theorem 3.2(iv), p. 60](https://www.math.cmu.edu/~af1p/Book.pdf#page=70)
and Theorem 3.1(ii) for $d=0$. -/
public theorem low_poisson (p : ℕ → I) (d : ℕ) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n - d * Real.log (Real.log n)) atTop (𝓝 c))
    (k : ℕ) :
    let a := Real.exp (-c) / d.factorial
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | (low w d).card = k}) atTop
      (𝓝 (Real.exp (-a) * a ^ k / k.factorial)) :=
    low_limit (d := d) (c := c) (p := p) h k

private def Bad (n d : ℕ) := {w : Pair n → Bool | ∃ i, (pairGraph w).degree i < d}
private lemma bad_le (n d : ℕ) (p : I) :
    (G n p).real (Bad n d) ≤ ∑ j ∈ range d, n * binAtom (n - 1) j p := by
  have eq : Bad n d = ⋃ j ∈ range d, ⋃ i : Fin n, {w | (pairGraph w).degree i = j} := by
    ext w; simp [Bad]
  rw [eq]; refine (measureReal_biUnion_finset_le ..).trans (sum_le_sum fun j _ ↦ ?_)
  have v (i : Fin n) : (G n p).real {w | (pairGraph w).degree i = j} = binAtom (n - 1) j p := by
    rw [show {w : Pair n → Bool | (pairGraph w).degree i = j} =
      {w | onCount (row {i} i) w = j} by ext w; rw [Set.mem_ofPred_eq, single_row]; rfl,
      atom_on, rowsize (mem_singleton_self _), card_singleton]
  exact (measureReal_iUnion_fintype_le ..).trans_eq (by simp [v])

/-- **Poisson atoms for vertices of degree exactly $d$.** Fix $d\ge 0$ and suppose
$np_n-\log n-d\log\log n\to c$. For every fixed $k\ge 0$, the probability that exactly
$k$ vertices have degree $d$ tends to $e^{-a}a^k/k!$, where $a=e^{-c}/d!$. The count
agrees with the count of degrees at most $d$ except on an event of vanishing probability.

Source: Frieze–Karoński,
[§3.1, Theorem 3.2(iv), p. 60](https://www.math.cmu.edu/~af1p/Book.pdf#page=70)
for $d\ge1$, and [Theorem 3.1(ii), p. 58](https://www.math.cmu.edu/~af1p/Book.pdf#page=68) for $d=0$.
The reduction from the low-degree count is derived here. Bollobás and Karoński–Ruciński
are cited via Frieze–Karoński. -/
public theorem exact_poisson (p : ℕ → I) (d : ℕ) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n - d * Real.log (Real.log n)) atTop (𝓝 c))
    (k : ℕ) :
    let a := Real.exp (-c) / d.factorial
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real
      {w | (univ.filter (fun i ↦ (pairGraph w).degree i = d)).card = k}) atTop
      (𝓝 (Real.exp (-a) * a ^ k / k.factorial)) := by
  intro a
  let E (n : ℕ) :=
    {w : Pair n → Bool | (univ.filter (fun i ↦ (pairGraph w).degree i = d)).card = k}
  let L (n : ℕ) := {w : Pair n → Bool | (low w d).card = k}
  have bad : Tendsto (fun n ↦ (G n (p n)).real (Bad n d)) atTop (𝓝 0) := by
    have z := tendsto_finsetSum (range d) (f := fun j (n : ℕ) ↦ n * binAtom (n - 1) j (p n))
      (a := fun _ ↦ (0 : ℝ)) (fun j hj ↦ by
        simpa [ne_of_lt (mem_range.mp hj)] using
          atom_limit (d := d) (c := c) (p := p) h 1 j (mem_range.mp hj).le)
    simp only [sum_const_zero] at z
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
      (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ bad_le n d (p n))
  have agree (n) (w : Pair n → Bool) (ok : w ∉ Bad n d) : w ∈ E n ↔ w ∈ L n := by
    have no (i) : d ≤ (pairGraph w).degree i := le_of_not_gt (fun h ↦ ok ⟨i, h⟩)
    have e : univ.filter (fun i ↦ (pairGraph w).degree i = d) = low w d :=
      filter_congr (fun i _ ↦ ⟨Eq.le, fun h ↦ le_antisymm h (no i)⟩)
    change _ ↔ (low w d).card = k; rw [← e]; rfl
  have less (n) : (G n (p n)).real (L n) ≤ (G n (p n)).real (E n) + (G n (p n)).real (Bad n d) := by
    apply (measureReal_mono _ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro w hw; by_cases b : w ∈ Bad n d
    · exact Or.inr b
    · exact Or.inl ((agree n w b).mpr hw)
  have more (n) : (G n (p n)).real (E n) ≤ (G n (p n)).real (L n) + (G n (p n)).real (Bad n d) := by
    apply (measureReal_mono _ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro w hw; by_cases b : w ∈ Bad n d
    · exact Or.inr b
    · exact Or.inl ((agree n w b).mp hw)
  have conv := low_poisson p d c h k; have lo := conv.sub bad; have hi := conv.add bad
  rw [sub_zero] at lo; rw [add_zero] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (.of_forall fun n ↦ sub_le_iff_le_add.mpr (less n)) (.of_forall more)

/-- **Critical probability for minimum degree.** For fixed $d\ge0$ in $G(n,p_n)$, if
$np_n-\log n-d\log\log n\to c$, then the probability of minimum degree at least $d+1$
tends to $\exp(-e^{-c}/d!)$. For $n>0$ this is the event that no vertex has degree at
most $d$. At $d=0$ it is the no-isolates limit, not a connectivity assertion.

Source: the zero-atom reduction is derived here. Frieze–Karoński, [§3.1, Theorem 3.2(iv)](https://www.math.cmu.edu/~af1p/Book.pdf#page=70),
treats fixed positive degree; [Theorem 3.1(ii) and (3.4), pp. 58–59](https://www.math.cmu.edu/~af1p/Book.pdf#page=68) treat isolates. -/
public theorem min_degree_window (p : ℕ → I) (d : ℕ) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n - d * Real.log (Real.log n)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real
      {w | d + 1 ≤ (pairGraph w).minDegree}) atTop
      (𝓝 (Real.exp (-(Real.exp (-c) / d.factorial)))) := by
  have H := low_poisson p d c h 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at H; apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn; let : NeZero n := ⟨hn.ne'⟩; congr 1; ext w
  change (low w d).card = 0 ↔ _; rw [card_eq_zero, low, filter_eq_empty_iff]
  simp only [mem_univ, true_implies, not_le]; constructor
  · intro h; exact (pairGraph w).le_minDegree_of_forall_le_degree _ h
  · intro h i; exact h.trans ((pairGraph w).minDegree_le_degree i)

/-- **Finite mean and variance of the low-degree count.** On $N=n+2$ vertices let
$F=\Pr(\mathrm{Bin}(N-1,p)\le d)$ and $b=\Pr(\mathrm{Bin}(N-2,p)=d)$. The mean
is $NF$ and the variance is $NF(1-F)+N(N-1)p(1-p)b^2$. The second term is the
shared-edge correction to the variance of independent vertex indicators.

Source: derived here by the shared-edge conditioning of the degree indicators in
Frieze–Karoński, [§3.1, pp. 59–61](https://www.math.cmu.edu/~af1p/Book.pdf#page=69). -/
public theorem mean_variance (n d : ℕ) (p : I) :
    let μ := randomSubsetLaw (fun _ : Pair (n + 2) ↦ p)
    let X (w : Pair (n + 2) → Bool) := ((low w d).card : ℝ)
    let F := binTail (n + 1) d p
    (∫ w, X w ∂μ) = (n + 2) * F ∧
      variance X μ = (n + 2) * F * (1 - F) +
        (n + 2) * (n + 1) * (p : ℝ) * (1 - p) * (binAtom n d p) ^ 2 := by
  intro μ X F; let N := n + 2; let E (i : Fin N) := {w | i ∈ low w d}
  let Y (i : Fin N) := (E i).indicator (1 : (Pair N → Bool) → ℝ)
  let C := (p : ℝ) * (1 - p) * (binAtom n d p) ^ 2
  have cnt (w) : X w = ∑ i, Y i w := by simp [Y, E, X, Set.indicator_apply]
  have m (i : Fin N) : μ.real (E i) = F := one_vertex i p d
  have mean : (∫ w, X w ∂μ) = (n + 2) * F := by
    simp_rw [cnt]; rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]; dsimp only [Y]
    simp_rw [integral_indicator_one (Set.toFinite _).measurableSet, m]; simp [N]
  have joint (i j : Fin N) : (∫ w, Y i w * Y j w ∂μ) = if i = j then F else F ^ 2 + C := by
    have eq (w) : Y i w * Y j w = (E i ∩ E j).indicator (1 : (Pair N → Bool) → ℝ) w := by
      by_cases a : w ∈ E i <;> by_cases b : w ∈ E j <;> simp [Y, Set.indicator, a, b]
    simp_rw [eq]; rw [integral_indicator_one (Set.toFinite _).measurableSet]; by_cases h : i = j
    · subst j; simp [m]
    · rw [ite_eq_right h]; have e := pair_covariance i j h p d
      change μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) = C at e
      rw [m, m] at e; linarith only [e]
  have second : (∫ w, (X w) ^ 2 ∂μ) = (n + 2) * (F + (n + 1) * (F ^ 2 + C)) := by
    have sq (w) : (X w) ^ 2 = ∑ i, ∑ j, Y i w * Y j w := by
      rw [pow_two, cnt, sum_mul]; simp_rw [mul_sum]
    simp_rw [sq, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), joint]
    have row (i : Fin N) : (∑ j, if i = j then F else F ^ 2 + C) = F + (n + 1) * (F ^ 2 + C) := by
      rw [← sum_erase_add _ _ (mem_univ i)]; simp only [ite_true]
      have e : (∑ j ∈ univ.erase i, if i = j then F else F ^ 2 + C) =
        ∑ _j ∈ univ.erase i, (F ^ 2 + C) :=
        sum_congr (s₁ := univ.erase i) rfl
          (fun j hj ↦ ite_eq_right (Ne.symm (mem_erase.mp hj).1) (t := F) (e := F ^ 2 + C))
      rw [e]; simp [N, card_erase_of_mem, add_comm]; ring
    simp_rw [row]; simp [N]; ring
  refine ⟨mean, ?_⟩
  have lp : MemLp X 2 μ := (memLp_two_iff_integrable_sq
    (measurable_of_finite X).aestronglyMeasurable).mpr Integrable.of_finite
  rw [variance_eq_sub lp, mean]
  change (∫ w, (X w) ^ 2 ∂μ) - _ = _; rw [second]; dsimp [C]; ring

/-- **Concrete critical probabilities exist.** For any fixed degree and real offset,
the expression $(\log n+d\log\log n+c)/n$ lies in the unit interval eventually.
Thus one can assign admissible probabilities at all small sizes as well.

Source: the upper scaling in Frieze–Karoński,
[§3.1, (3.6), p. 60](https://www.math.cmu.edu/~af1p/Book.pdf#page=70). -/
public theorem window_sequence (d : ℕ) (c : ℝ) : ∃ p : ℕ → I,
    (∀ᶠ n : ℕ in atTop, (p n : ℝ) = (Real.log n + d * Real.log (Real.log n) + c) / n) ∧
    Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n - d * Real.log (Real.log n)) atTop (𝓝 c) := by
  let L (n : ℕ) := Real.log n; let w (n : ℕ) := (L n + d * Real.log (L n) + c) / n
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun n ↦ Real.log (L n) / L n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero, pow_one] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hl
  have zero : Tendsto w atTop (𝓝 0) := by
    have t := (tendsto_const_nhds (x := (1 : ℝ))).add (ll.const_mul (d : ℝ))
    have e := (t.mul (logRatio 1)).add (tendsto_const_div_atTop_nhds_zero_nat c)
    simp only [mul_zero, add_zero] at e
    apply e.congr'; filter_upwards [hl.eventually_ne_atTop 0, eventually_gt_atTop 0] with n nz hn
    have np : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    change Real.log n ≠ 0 at nz; dsimp [w, L]; field_simp
  let p (n : ℕ) : I := if h : w n ∈ Set.Icc 0 1 then ⟨w n, h⟩ else 0
  have he : ∀ᶠ n in atTop, (p n : ℝ) = w n := by
    filter_upwards [hl.eventually_gt_atTop (-c), hl.eventually_ge_atTop 1,
      zero.eventually (gt_mem_nhds one_pos)] with n hc h1 hu
    have hn : 0 ≤ L n + d * Real.log (L n) + c := by
      linarith [mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg h1)]
    dsimp only [p]; rw [dite_eq_left (show w n ∈ Set.Icc 0 1 from
      ⟨div_nonneg hn (Nat.cast_nonneg n), hu.le⟩)]
  refine ⟨p, he, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [he, eventually_gt_atTop 0] with n h hn
  rw [h]; dsimp [w, L]; field_simp; ring

end MathlibExt.Combinatorics.RandomGraphLowDegree
