/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Parent-child distance and consensus trees

A label is a vertex, including at internal nodes. A tree is identified by its directed edge set;
its root is not prescribed. The input is indexed, so that edge support counts observations,
including repetitions. For distinct inputs this gives Problems 1 and 2 of N. Aguse, Y. Qi and
M. El-Kebir, *Summarizing the solution space in tumor phylogeny inference by multiple consensus
trees*, Bioinformatics 35 (2019), §§2–3, <https://doi.org/10.1093/bioinformatics/btz312>.
-/

@[expose] public section

namespace ParentChildConsensus

open Finset

variable {V : Type*} [DecidableEq V]

/-- The labeled out-trees on `V`, identified extensionally by their parent-child edges. -/
abbrev Tree (V : Type*) := {E : Finset (V × V) //
  ∃ r, (Digraph.mk fun u v ↦ (u, v) ∈ E).IsRootedTree r}

omit [DecidableEq V] in
/-- Projection to the child bijects the edges of a tree with the vertices other than its root. -/
theorem card_edges [Fintype V] (T : Tree V) : T.1.card = Fintype.card V - 1 := by
  classical
  obtain ⟨r, h⟩ := T.property
  have hcard : T.1.card = (univ.erase r).card := by
    apply card_bij (fun (e : V × V) _ ↦ e.2)
    · rintro ⟨u,v⟩ he
      exact mem_erase.mpr ⟨fun hv ↦ h.2.1 u (hv ▸ he), mem_univ _⟩
    · rintro ⟨u,v⟩ he ⟨u',v'⟩ he' (rfl : v = v')
      have hv : v ≠ r := fun hv ↦ h.2.1 u (hv ▸ he)
      exact Prod.ext ((h.2.2.1 v hv).unique he he') rfl
    · intro v hv
      obtain ⟨u, hu, -⟩ := h.2.2.1 v (mem_erase.mp hv).1
      exact ⟨(u,v), hu, rfl⟩
  simpa [card_erase_of_mem] using hcard

/-- Parent-child distance (Definition 2): edges in exactly one of the two trees. -/
def distance (T R : Tree V) : ℕ := (T.1 \ R.1).card + (R.1 \ T.1).card

/-- The distance vanishes exactly when both labeled directed trees coincide. -/
@[simp] theorem distance_eq_zero {T R : Tree V} : distance T R = 0 ↔ T = R := by
  simp only [distance, Nat.add_eq_zero_iff, card_eq_zero, sdiff_eq_empty_iff_subset]
  exact ⟨fun h ↦ Subtype.ext (Subset.antisymm h.1 h.2), fun h ↦ h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩

/-- Swapping the trees preserves the parent-child distance. -/
theorem distance_comm (T R : Tree V) : distance T R = distance R T := Nat.add_comm ..

/-- Triangle inequality for the symmetric-difference distance. -/
theorem distance_triangle (T R S : Tree V) : distance T S ≤ distance T R + distance R S := by
  have step (A B C : Finset (V × V)) : (A \ C).card ≤ (A \ B).card + (B \ C).card := by
    apply le_trans (card_le_card (t := (A \ B) ∪ (B \ C)) ?_) (card_union_le ..)
    intro x hx
    obtain ⟨ha, hc⟩ := mem_sdiff.mp hx
    by_cases hb : x ∈ B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hb, hc⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, hb⟩)
  unfold distance
  have := step T.1 R.1 S.1
  have := step S.1 R.1 T.1
  omega

variable {I : Type*}

/-- Sum of distances from the observations indexed by `A` to one candidate. -/
def cost (T : I → Tree V) (A : Finset I) (R : Tree V) : ℕ := ∑ i ∈ A, distance (T i) R

/-- Number of observations in `A` having the given oriented edge (Definition 4). -/
def frequency (T : I → Tree V) (A : Finset I) (e : V × V) : ℕ :=
  (A.filter fun i ↦ e ∈ (T i).1).card

/-- The edge set of the parent-child graph, on the full vertex set `V`. -/
def support (T : I → Tree V) (A : Finset I) : Finset (V × V) := A.biUnion fun i ↦ (T i).1

/-- Total frequency of the edges of the candidate; unobserved edges have weight zero. -/
def weight (T : I → Tree V) (A : Finset I) (R : Tree V) : ℕ :=
  ∑ e ∈ R.1, frequency T A e

private theorem overlap_sum (T : I → Tree V) (A : Finset I) (R : Tree V) :
    (∑ i ∈ A, (R.1 ∩ (T i).1).card) = weight T A R := by
  unfold weight frequency
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm (s := R.1)]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  congr 1

/-- Lemma 3 in additive form, valid even for candidates using edges of frequency zero. -/
theorem cost_add_twice_weight [Fintype V] (T : I → Tree V) (A : Finset I) (R : Tree V) :
    cost T A R + 2 * weight T A R = 2 * (A.card * (Fintype.card V - 1)) := by
  rw [cost, ← overlap_sum, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ _i ∈ A, 2 * (Fintype.card V - 1) := by
      apply sum_congr rfl
      intro i _
      have h := card_sdiff_add_card_inter (T i).1 R.1
      have g := card_sdiff_add_card_inter R.1 (T i).1
      rw [inter_comm (T i).1, card_edges] at h
      rw [card_edges] at g
      unfold distance
      omega
    _ = _ := by simp [Nat.mul_left_comm]

/-- The full symmetric-difference objective equals twice the constant minus edge agreement. -/
theorem cost_eq_twice_sub_weight [Fintype V] (T : I → Tree V) (A : Finset I) (R : Tree V) :
    cost T A R = 2 * (A.card * (Fintype.card V - 1) - weight T A R) := by
  have := cost_add_twice_weight T A R
  omega

/-- Comparing two candidate trees reverses the comparison of their total edge frequencies. -/
theorem cost_le_iff_weight_le [Finite V] (T : I → Tree V) (A : Finset I) (R S : Tree V) :
    cost T A R ≤ cost T A S ↔ weight T A S ≤ weight T A R := by
  let := Fintype.ofFinite V
  have := cost_add_twice_weight T A R
  have := cost_add_twice_weight T A S
  omega

variable {K : Type*} [Fintype I] [DecidableEq K]

/-- A clustering assigns every observation to one cluster and leaves none empty. -/
abbrev Clustering (I K : Type*) := {σ : I → K // Function.Surjective σ}

/-- The objective of a clustering with one representative tree per cluster. -/
def multiCost (T : I → Tree V) (σ : I → K) (R : K → Tree V) : ℕ :=
  ∑ i, distance (T i) (R (σ i))

/-- For a fixed assignment the objective is the sum of the single-cluster costs. -/
theorem multiCost_eq_sum [Fintype K] (T : I → Tree V) (σ : I → K) (R : K → Tree V) :
    multiCost T σ R = ∑ s, cost T (univ.filter fun i ↦ σ i = s) (R s) := by
  rw [multiCost, ← sum_fiberwise univ σ]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

/-- Proposition 1: for fixed cluster membership, a tuple minimizes total distance if and only if
its representative in each cluster minimizes that cluster's single-tree objective. -/
theorem fixed_optimum_iff [Finite K] (T : I → Tree V) (σ : Clustering I K) (R : K → Tree V) :
    (∀ S, multiCost T σ.1 R ≤ multiCost T σ.1 S) ↔
      ∀ s Q, cost T (univ.filter fun i ↦ σ.1 i = s) (R s) ≤
        cost T (univ.filter fun i ↦ σ.1 i = s) Q := by
  let := Fintype.ofFinite K
  constructor
  · intro h s Q
    let f (s : K) (P : Tree V) := cost T (univ.filter fun i ↦ σ.1 i = s) P
    have h' := h (Function.update R s Q)
    simp only [multiCost_eq_sum] at h'
    change (∑ j, f j (R j)) ≤ ∑ j, f j (Function.update R s Q j) at h'
    rw [← sum_erase_add _ _ (mem_univ s), ← sum_erase_add _ _ (mem_univ s),
      Function.update_self] at h'
    have hrest : (∑ j ∈ univ.erase s, f j (Function.update R s Q j)) =
        ∑ j ∈ univ.erase s, f j (R j) := by
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    change f s (R s) ≤ f s Q
    omega
  · intro h S
    simp only [multiCost_eq_sum]
    exact sum_le_sum fun s _ ↦ h s (S s)

/-- In Problem 2, an optimal solution competes with every other surjection and center tuple. -/
def Optimal (T : I → Tree V) (σ : Clustering I K) (R : K → Tree V) : Prop :=
  ∀ (τ : Clustering I K) S, multiCost T σ.1 R ≤ multiCost T τ.1 S

/-- Singleton clusters with their own observations as representatives attain cost zero. -/
theorem singleton_cost (T : I → Tree V) : multiCost T id T = 0 := by
  simp [multiCost, distance]

omit [DecidableEq K] in
/-- Identical observations have zero cost for every surjective clustering, even with fewer
clusters than observations. This uses indexed inputs, not pairwise distinct inputs. -/
theorem identical_cost (Q : Tree V) (σ : Clustering I K) :
    multiCost (fun _ : I ↦ Q) σ.1 (fun _ ↦ Q) = 0 := by
  simp [multiCost, distance]

/-- A tree obtained by attaching every nonroot vertex to a parent of strictly smaller rank.
There is no arc into the root, regardless of the value of `p r`. -/
def ofParent [Fintype V] (r : V) (p : V → V) (level : V → ℕ)
    (down : ∀ v, v ≠ r → level (p v) < level v) : Tree V := by
  let E := (univ.erase r).image fun v ↦ (p v, v)
  have arc (u v : V) : (u, v) ∈ E ↔ v ≠ r ∧ p v = u := by
    change (u, v) ∈ (univ.erase r).image (fun v ↦ (p v, v)) ↔ _
    simp only [mem_image, mem_erase, mem_univ, and_true, Prod.mk.injEq]
    exact ⟨fun ⟨w, hw, hp, he⟩ ↦ he ▸ ⟨hw, hp⟩, fun ⟨hv, h⟩ ↦ ⟨v, hv, h, rfl⟩⟩
  refine ⟨E, r, Digraph.isRootedTree_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · exact fun u h ↦ ((arc u r).mp h).1 rfl
  · exact fun v hv ↦ ⟨p v, (arc _ _).mpr ⟨hv, rfl⟩, fun u h ↦ ((arc _ _).mp h).2.symm⟩
  · intro v
    induction v using (measure level).wf.induction with
    | h v ih =>
      by_cases hv : v = r
      · subst v
        exact .refl
      · exact (ih (p v) (down v hv)).tail ((arc _ _).mpr ⟨hv, rfl⟩)

private theorem collision {n k : ℕ} (hk : k < n) (σ : Fin n → Fin k) :
    ∃ a b, σ a = σ b ∧ a ≠ b := by
  by_contra! h
  have hcard := Fintype.card_le_of_injective σ h
  simp only [Fintype.card_fin] at hcard
  omega

private def splitAt {n k : ℕ} (σ : Clustering (Fin n) (Fin k)) {a b : Fin n}
    (hab : σ.1 a = σ.1 b) (hne : a ≠ b) : Clustering (Fin n) (Fin (k + 1)) := by
  let τ (i : Fin n) : Fin (k + 1) := if i = a then Fin.last k else (σ.1 i).castSucc
  refine ⟨τ, fun j ↦ ?_⟩
  induction j using Fin.lastCases with
  | last => exact ⟨a, by simp [τ]⟩
  | cast j =>
    obtain ⟨i, hi⟩ := σ.2 j
    by_cases he : i = a
    · subst i
      exact ⟨b, by simp [τ, Ne.symm hne, ← hab, hi]⟩
    · exact ⟨i, by simp [τ, he, hi]⟩

/-- A nonsingleton fiber can be split, reusing its representative, without changing any cost. -/
theorem split_cost {n k : ℕ} (hk : k < n) (T : Fin n → Tree V)
    (σ : Clustering (Fin n) (Fin k)) (R : Fin k → Tree V) :
    ∃ (τ : Clustering (Fin n) (Fin (k + 1))) (S : Fin (k + 1) → Tree V),
      multiCost T τ.1 S = multiCost T σ.1 R := by
  obtain ⟨a, b, hab, hne⟩ := collision hk σ.1
  let S : Fin (k + 1) → Tree V := Fin.lastCases (R (σ.1 a)) R
  refine ⟨splitAt σ hab hne, S, sum_congr rfl fun i _ ↦ ?_⟩
  by_cases h : i = a <;> simp [splitAt, S, h]

/-- Optimal full-distance cost is non-increasing as the number of nonempty clusters rises by one. -/
theorem optimum_succ_le {n k : ℕ} (hk : k < n) (T : Fin n → Tree V)
    (σ : Clustering (Fin n) (Fin k)) (R : Fin k → Tree V)
    (τ : Clustering (Fin n) (Fin (k + 1))) (S : Fin (k + 1) → Tree V) (h : Optimal T τ S) :
    multiCost T τ.1 S ≤ multiCost T σ.1 R := by
  obtain ⟨τ', S', he⟩ := split_cost hk T σ R
  exact (h τ' S').trans_eq he

section
omit [Fintype I]

/-- Within the observed union, maximum-weight spanning arborescences are exactly the
minimum-distance spanning trees of that union. Both optimizations use the same domain. -/
theorem union_min_iff_max [Finite V] (T : I → Tree V) (A : Finset I) (R : Tree V) :
    (R.1 ⊆ support T A ∧ ∀ S : Tree V, S.1 ⊆ support T A → cost T A R ≤ cost T A S) ↔
      (R.1 ⊆ support T A ∧ ∀ S : Tree V, S.1 ⊆ support T A → weight T A S ≤ weight T A R) :=
  and_congr_right' (forall_congr' fun S ↦ imp_congr_right fun _ ↦ cost_le_iff_weight_le T A R S)

/-- A nonempty input family has a maximizing spanning arborescence in its union. This is
existence in the restricted problem, not optimality against trees using unseen edges. -/
theorem exists_union_min [Finite V] (T : I → Tree V) (A : Finset I) (hA : A.Nonempty) :
    ∃ R : Tree V, R.1 ⊆ support T A ∧ ∀ S : Tree V, S.1 ⊆ support T A →
      weight T A S ≤ weight T A R := by
  classical
  obtain ⟨i, hi⟩ := hA
  let P (b : ℕ) := ∃ R : Tree V, R.1 ⊆ support T A ∧ cost T A R = b
  have hex : ∃ b, P b := ⟨_, T i, fun e he ↦ mem_biUnion.mpr ⟨i, hi, he⟩, rfl⟩
  obtain ⟨R, hs, hc⟩ := Nat.find_spec hex
  refine ⟨R, (union_min_iff_max T A R).mp ⟨hs, ?_⟩⟩
  intro S hS
  rw [hc]
  exact Nat.find_min' hex (show P _ from ⟨S, hS, rfl⟩)

end

/-- Across clusters the sum of distances is *twice* the number of missing agreements.
The convention is the full symmetric-difference distance in Definition 2. -/
theorem multiCost_add_twice_weight [Fintype V] [Fintype K] (T : I → Tree V) (σ : I → K)
    (R : K → Tree V) : multiCost T σ R + 2 * (∑ s, weight T (univ.filter (σ · = s)) (R s)) =
      2 * (Fintype.card I * (Fintype.card V - 1)) := by
  rw [multiCost_eq_sum, mul_sum, ← sum_add_distrib]
  simp_rw [cost_add_twice_weight, ← mul_sum, ← sum_mul]
  congr 2
  simpa only [sum_const, nsmul_eq_mul, mul_one, card_univ, Nat.cast_id] using
    sum_fiberwise (univ : Finset I) σ (fun _ ↦ (1 : ℕ))

private theorem split_improves {n k : ℕ} (T : Fin n → Tree V) (σ : Clustering (Fin n) (Fin k))
    (R : Fin k → Tree V) {a b : Fin n} (hab : σ.1 a = σ.1 b) (hne : a ≠ b)
    (noncenter : T a ≠ R (σ.1 a)) :
    ∃ (τ : Clustering (Fin n) (Fin (k + 1))) (S : Fin (k + 1) → Tree V),
      multiCost T τ.1 S < multiCost T σ.1 R := by
  let S : Fin (k + 1) → Tree V := Fin.lastCases (T a) R
  refine ⟨splitAt σ hab hne, S, ?_⟩
  unfold multiCost
  apply sum_lt_sum
  · intro i _
    by_cases h : i = a <;> simp [splitAt, S, h, distance]
  · refine ⟨a, mem_univ _, ?_⟩
    have : 0 < distance (T a) (R (σ.1 a)) := Nat.pos_of_ne_zero (mt distance_eq_zero.mp noncenter)
    simpa [splitAt, S, distance] using this

/-- Under the paper's distinct-input convention, splitting off an observation different from
its old representative makes the optimum strictly smaller until all clusters are singletons. -/
theorem optimum_succ_lt {n k : ℕ} (hk : k < n) (T : Fin n → Tree V) (hd : Function.Injective T)
    (σ : Clustering (Fin n) (Fin k)) (R : Fin k → Tree V)
    (τ : Clustering (Fin n) (Fin (k + 1))) (S : Fin (k + 1) → Tree V) (h : Optimal T τ S) :
    multiCost T τ.1 S < multiCost T σ.1 R := by
  obtain ⟨a, b, he, hne⟩ := collision hk σ.1
  have improved : ∃ (τ' : Clustering (Fin n) (Fin (k + 1))) (S' : Fin (k + 1) → Tree V),
      multiCost T τ'.1 S' < multiCost T σ.1 R := by
    by_cases ha : T a = R (σ.1 a)
    · apply split_improves T σ R he.symm (Ne.symm hne)
      intro hb
      exact hne (hd (ha.trans ((congrArg R he).trans hb.symm)))
    · exact split_improves T σ R he hne ha
  obtain ⟨τ', S', hi⟩ := improved
  exact lt_of_le_of_lt (h τ' S') hi

omit [DecidableEq K] in
/-- For fixed centers, choosing nearest centers never increases the objective. This is a
comparison for assignments, not a claim that nearest-center tie breaking preserves surjectivity. -/
theorem nearest_step_le (T : I → Tree V) (R : K → Tree V) (before after : I → K)
    (nearest : ∀ i s, distance (T i) (R (after i)) ≤ distance (T i) (R s)) :
    multiCost T after R ≤ multiCost T before R := sum_le_sum fun i _ ↦ nearest i (before i)

/-- Every feasible instance with `1 ≤ k ≤ n` attains a joint minimum. No finiteness of a
precomputed list of candidate representatives is assumed. -/
theorem exists_optimal {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (T : Fin n → Tree V) :
    ∃ (σ : Clustering (Fin n) (Fin k)) (R : Fin k → Tree V), Optimal T σ R := by
  classical
  let σ : Clustering (Fin n) (Fin k) :=
    ⟨fun i ↦ if hi : i.val < k then ⟨i.val, hi⟩ else ⟨0, hk⟩, by
      intro s
      refine ⟨s.castLE hkn, ?_⟩
      simp [s.isLt]⟩
  let R (s : Fin k) := T (s.castLE hkn)
  let P (b : ℕ) := ∃ (τ : Clustering (Fin n) (Fin k)) (S : Fin k → Tree V), multiCost T τ.1 S = b
  have hex : ∃ b, P b := ⟨_, σ, R, rfl⟩
  obtain ⟨τ, S, he⟩ := Nat.find_spec hex
  exact ⟨τ, S, fun τ' S' ↦ he.trans_le (Nat.find_min' hex (show P _ from ⟨τ', S', rfl⟩))⟩

end ParentChildConsensus
