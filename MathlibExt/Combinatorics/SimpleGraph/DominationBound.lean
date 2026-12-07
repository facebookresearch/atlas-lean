/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The probabilistic upper bound on the domination number

Every finite graph on `n` vertices with minimum degree `δ` has a dominating set of size at most
`n * (1 + log (1 + δ)) / (1 + δ)`.

The proof is the first-moment argument of Alon and Spencer (*The Probabilistic Method*, §1.2): pick
each vertex independently with probability `p`, and add every vertex whose closed neighbourhood
missed the random set. The expected size is `n * p + ∑ v, (1 - p) ^ (deg v + 1)`; the expectation is
written here as an explicit weighted sum over all subsets, and some subset does at least as well as
the average. Taking `p = log (1 + δ) / (1 + δ)` and `1 - p ≤ exp (-p)` gives the bound.

## Main results

* `SimpleGraph.exists_dominating_card_le`: the domination bound.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V]

private lemma sum_weight_mul_card_add_card_undominated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) :
    let W : Finset V → ℝ := fun X => (∏ _i ∈ X, p) * ∏ _i ∈ (Finset.univ \ X), (1-p)
    ∑ X ∈ (Finset.univ : Finset V).powerset,
      W X * ((X.card : ℝ) + ((Finset.univ.filter fun v => Disjoint X (insert v (G.neighborFinset v))).card : ℝ)) =
      (Fintype.card V : ℝ) * p +
        ∑ v ∈ (Finset.univ : Finset V), (1-p)^((insert v (G.neighborFinset v)).card) := by
  dsimp
  let U : Finset V := Finset.univ
  let C : V → Finset V := fun v => insert v (G.neighborFinset v)
  let W : Finset V → ℝ := fun X => (∏ _i ∈ X, p) * ∏ _i ∈ (U \ X), (1-p)
  have hmass : ∑ X ∈ U.powerset, W X = 1 := by
    dsimp [W, U]
    rw [← Finset.prod_add (fun _ : V => p) (fun _ => 1-p) Finset.univ]
    simp
  have hmem (a : V) : ∑ X ∈ U.powerset, (if a ∈ X then W X else 0) = p := by
    dsimp [W, U]
    have hsum (s : Finset V) :
        ∑ X ∈ s.powerset, (∏ _i ∈ X, p) * ∏ _i ∈ (s \ X), (1-p) = 1 := by
      rw [← Finset.prod_add (fun _ : V => p) (fun _ => 1-p) s]
      simp
    let s : Finset V := Finset.univ.erase a
    have has : a ∉ s := Finset.notMem_erase a Finset.univ
    have hus : (Finset.univ : Finset V) = insert a s := by simp [s]
    rw [hus, Finset.sum_powerset_insert has]
    have hfirst :
        ∑ X ∈ s.powerset,
          (if a ∈ X then (∏ _i ∈ X, p) * ∏ _i ∈ (insert a s \ X), (1-p) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro X hX
      have hsub : X ⊆ s := Finset.mem_powerset.mp hX
      have hax : a ∉ X := fun hax => has (hsub hax)
      simp [hax]
    rw [hfirst, zero_add]
    have hterm : ∀ X ∈ s.powerset,
        (if a ∈ insert a X then
          (∏ _i ∈ insert a X, p) * ∏ _i ∈ (insert a s \ insert a X), (1-p) else 0) =
          p * ((∏ _i ∈ X, p) * ∏ _i ∈ (s \ X), (1-p)) := by
      intro X hX
      have hsub : X ⊆ s := Finset.mem_powerset.mp hX
      have haX : a ∉ X := fun hax => has (hsub hax)
      rw [ite_eq_left (Finset.mem_insert_self a X), Finset.prod_insert haX]
      have heq : insert a s \ insert a X = s \ X := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hxa : x = a <;> simp_all
      rw [heq]
      ring
    calc
      (∑ X ∈ s.powerset, if a ∈ insert a X then
          (∏ _i ∈ insert a X, p) * ∏ _i ∈ insert a s \ insert a X, (1-p) else 0) =
          ∑ X ∈ s.powerset, p * ((∏ _i ∈ X, p) * ∏ _i ∈ s \ X, (1-p)) := by
            exact Finset.sum_congr rfl hterm
      _ = p * (∑ X ∈ s.powerset, (∏ _i ∈ X, p) * ∏ _i ∈ s \ X, (1-p)) := by
            rw [Finset.mul_sum]
      _ = p := by rw [hsum, mul_one]
  have hdis (D : Finset V) :
      ∑ X ∈ U.powerset, (if Disjoint X D then W X else 0) = (1-p)^D.card := by
    dsimp [W, U]
    have hterm : ∀ X ∈ (Finset.univ : Finset V).powerset,
        (if Disjoint X D then (∏ _i ∈ X, p) * ∏ _i ∈ (Finset.univ \ X), (1-p) else 0) =
          (∏ i ∈ X, (if i ∈ D then 0 else p)) * ∏ _i ∈ (Finset.univ \ X), (1-p) := by
      intro X hX
      by_cases hd : Disjoint X D
      · rw [ite_eq_left hd]
        have hn : ∀ i ∈ X, i ∉ D := by
          intro i hi hiD
          exact Finset.disjoint_left.mp hd hi hiD
        apply congrArg (fun z : ℝ => z * ∏ _i ∈ (Finset.univ \ X), (1-p))
        apply Finset.prod_congr rfl
        intro i hi
        simp [hn i hi]
      · rw [ite_eq_right hd]
        have hex : ∃ i ∈ X, i ∈ D := by
          simpa [Finset.disjoint_left] using hd
        obtain ⟨i, hiX, hiD⟩ := hex
        have hz : ∏ j ∈ X, (if j ∈ D then (0:ℝ) else p) = 0 := by
          apply Finset.prod_eq_zero hiX
          simp [hiD]
        rw [hz, zero_mul]
    calc
      (∑ X ∈ (Finset.univ : Finset V).powerset,
        if Disjoint X D then (∏ _i ∈ X, p) * ∏ _i ∈ (Finset.univ \ X), (1-p) else 0) =
          ∑ X ∈ (Finset.univ : Finset V).powerset,
            (∏ i ∈ X, (if i ∈ D then 0 else p)) * ∏ _i ∈ (Finset.univ \ X), (1-p) := by
              exact Finset.sum_congr rfl hterm
      _ = ∏ i ∈ (Finset.univ : Finset V), ((if i ∈ D then 0 else p) + (1-p)) := by
        rw [Finset.prod_add]
      _ = (1-p)^D.card := by
        have heq : (∏ i ∈ (Finset.univ : Finset V), ((if i ∈ D then 0 else p) + (1-p))) =
            ∏ i ∈ (Finset.univ : Finset V), (if i ∈ D then (1-p) else 1) := by
          apply Finset.prod_congr rfl
          intro i hi
          by_cases hiD : i ∈ D <;> simp [hiD]
        rw [heq, Finset.prod_ite]
        simp
  rw [show (∑ X ∈ U.powerset, W X * ((X.card : ℝ) + ((U.filter fun v => Disjoint X (C v)).card : ℝ))) =
      (∑ X ∈ U.powerset, W X * (X.card : ℝ)) +
      ∑ X ∈ U.powerset, W X * ((U.filter fun v => Disjoint X (C v)).card : ℝ) by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]]
  congr 1
  · calc
      (∑ X ∈ U.powerset, W X * (X.card : ℝ)) =
          ∑ X ∈ U.powerset, ∑ v ∈ U, (if v ∈ X then W X else 0) := by
            apply Finset.sum_congr rfl
            intro X hX
            rw [show (X.card : ℝ) = ∑ v ∈ U, (if v ∈ X then (1:ℝ) else 0) by
              rw [Finset.sum_boole]
              simp only [U, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
                (Finset.mem_powerset.mp hX)]]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro v hv
            by_cases hvX : v ∈ X <;> simp [hvX]
      _ = ∑ v ∈ U, ∑ X ∈ U.powerset, (if v ∈ X then W X else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ v ∈ U, p := by
            apply Finset.sum_congr rfl
            intro v hv
            exact hmem v
      _ = (Fintype.card V : ℝ) * p := by simp [U]
  · calc
      (∑ X ∈ U.powerset, W X * ((U.filter fun v => Disjoint X (C v)).card : ℝ)) =
          ∑ X ∈ U.powerset, ∑ v ∈ U, (if Disjoint X (C v) then W X else 0) := by
            apply Finset.sum_congr rfl
            intro X hX
            have hcard : ((U.filter fun v => Disjoint X (C v)).card : ℝ) =
                ∑ v ∈ U, (if Disjoint X (C v) then (1:ℝ) else 0) := by
              rw [Finset.sum_boole]
            rw [hcard, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro v hv
            by_cases hd : Disjoint X (C v) <;> simp [hd]
      _ = ∑ v ∈ U, ∑ X ∈ U.powerset, (if Disjoint X (C v) then W X else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ v ∈ U, (1-p)^(C v).card := by
            apply Finset.sum_congr rfl
            intro v hv
            exact hdis (C v)
      _ = ∑ v ∈ (Finset.univ : Finset V), (1-p)^((insert v (G.neighborFinset v)).card) := by rfl

private lemma exists_dominating_card_le_expectation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ D : Finset V,
      (∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w) ∧
      (D.card : ℝ) ≤ (Fintype.card V : ℝ) * p +
        ∑ v ∈ (Finset.univ : Finset V), (1-p)^((insert v (G.neighborFinset v)).card) := by
  let U : Finset V := Finset.univ
  let C : V → Finset V := fun v => insert v (G.neighborFinset v)
  let W : Finset V → ℝ := fun X => (∏ _i ∈ X, p) * ∏ _i ∈ (U \ X), (1-p)
  let Y : Finset V → Finset V := fun X => U.filter fun v => Disjoint X (C v)
  let F : Finset V → ℝ := fun X => (X.card : ℝ) + ((Y X).card : ℝ)
  have hmass : ∑ X ∈ U.powerset, W X = 1 := by
    dsimp [W, U]
    rw [← Finset.prod_add (fun _ : V => p) (fun _ => 1-p) Finset.univ]
    simp
  have hW : ∀ X ∈ U.powerset, 0 ≤ W X := by
    intro X hX
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro i hi
      exact hp0
    · apply Finset.prod_nonneg
      intro i hi
      linarith
  have hne : U.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset U)⟩
  have havg : ∃ X ∈ U.powerset, F X ≤ ∑ Z ∈ U.powerset, W Z * F Z := by
    obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image U.powerset F hne
    refine ⟨X, hX, ?_⟩
    calc
      F X = ∑ Z ∈ U.powerset, W Z * F X := by
        rw [← Finset.sum_mul, hmass, one_mul]
      _ ≤ ∑ Z ∈ U.powerset, W Z * F Z := by
        apply Finset.sum_le_sum
        intro Z hZ
        exact mul_le_mul_of_nonneg_left (hmin Z hZ) (hW Z hZ)
  obtain ⟨X, hX, hXF⟩ := havg
  let D := X ∪ Y X
  refine ⟨D, ?_, ?_⟩
  · intro v
    by_cases hvX : v ∈ X
    · exact Or.inl (Finset.mem_union_left _ hvX)
    by_cases hvY : v ∈ Y X
    · exact Or.inl (Finset.mem_union_right _ hvY)
    · have hnd : ¬ Disjoint X (C v) := by
        intro hd
        exact hvY (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hd⟩)
      have hex : ∃ w ∈ X, w ∈ C v := by
        simpa [Finset.disjoint_left] using hnd
      obtain ⟨w, hwX, hwC⟩ := hex
      refine Or.inr ⟨w, Finset.mem_union_left _ hwX, ?_⟩
      rw [show C v = insert v (G.neighborFinset v) by rfl] at hwC
      rcases Finset.mem_insert.mp hwC with rfl | hwN
      · exact (hvX hwX).elim
      · exact (G.mem_neighborFinset v w).mp hwN
  · calc
      (D.card : ℝ) ≤ (X.card : ℝ) + ((Y X).card : ℝ) := by
        exact_mod_cast Finset.card_union_le X (Y X)
      _ = F X := by rfl
      _ ≤ ∑ Z ∈ U.powerset, W Z * F Z := hXF
      _ = (Fintype.card V : ℝ) * p +
          ∑ v ∈ (Finset.univ : Finset V), (1-p)^((insert v (G.neighborFinset v)).card) := by
        exact sum_weight_mul_card_add_card_undominated G p

/-- **Domination bound.** Every finite graph with minimum degree `δ` has a dominating set `D` (every
vertex lies in `D` or is adjacent to a vertex of `D`) with
`#D ≤ n * (1 + log (1 + δ)) / (1 + δ)`, where `n` is the number of vertices. -/
theorem exists_dominating_card_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Finset V,
      (∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w) ∧
      (#D : ℝ) ≤
        (Fintype.card V : ℝ) *
          (1 + Real.log (1 + (G.minDegree : ℝ))) / (1 + (G.minDegree : ℝ)) := by
  classical
  let n : ℝ := Fintype.card V
  let d : ℝ := G.minDegree
  let p : ℝ := Real.log (1 + d) / (1 + d)
  have hd0 : 0 ≤ d := by positivity
  have hden : 0 < 1 + d := by positivity
  have hp0 : 0 ≤ p := by
    dsimp [p]
    exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hden)
  have hlog : Real.log (1 + d) ≤ d := by
    have := Real.log_le_sub_one_of_pos hden
    linarith
  have hp1 : p ≤ 1 := by
    dsimp [p]
    apply (div_le_one hden).mpr
    linarith
  obtain ⟨D, hdom, hcard⟩ := exists_dominating_card_le_expectation G p hp0 hp1
  refine ⟨D, hdom, hcard.trans ?_⟩
  have hclosed (v : V) : (insert v (G.neighborFinset v)).card = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem]
    · rw [G.card_neighborFinset_eq_degree]
    · simp [G.mem_neighborFinset]
  have hddeg (v : V) : G.minDegree + 1 ≤ G.degree v + 1 := by
    exact Nat.add_le_add_right (G.minDegree_le_degree v) 1
  have hbase0 : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have hbase1 : 1-p ≤ 1 := by linarith
  calc
    n * p + ∑ v ∈ (Finset.univ : Finset V), (1-p)^((insert v (G.neighborFinset v)).card) ≤
        n * p + ∑ _v ∈ (Finset.univ : Finset V), (1-p)^(G.minDegree+1) := by
          apply add_le_add_right
          apply Finset.sum_le_sum
          intro v hv
          rw [hclosed v]
          exact pow_le_pow_of_le_one hbase0 hbase1 (hddeg v)
    _ = n * p + n * (1-p)^(G.minDegree+1) := by
          simp [n]
    _ ≤ n * p + n / (1+d) := by
          apply add_le_add_right
          have hpow : (1-p)^(G.minDegree+1) ≤ Real.exp (-(p * (G.minDegree+1))) := by
            calc
              (1-p)^(G.minDegree+1) ≤ (Real.exp (-p))^(G.minDegree+1) := by
                exact pow_le_pow_left₀ hbase0 (Real.one_sub_le_exp_neg p) _
              _ = Real.exp (-(p * (G.minDegree+1))) := by
                rw [← Real.exp_nat_mul]
                congr 1
                norm_num [Nat.cast_add, Nat.cast_one]
                ring
          have hpd : p * (G.minDegree+1 : ℝ) = Real.log (1+d) := by
            dsimp [p, d]
            field_simp
            ring
          rw [hpd] at hpow
          rw [Real.exp_neg, Real.exp_log hden] at hpow
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = n * (1 + Real.log (1+d)) / (1+d) := by
          dsimp [p]
          field_simp
          ring
    _ = (Fintype.card V : ℝ) *
          (1 + Real.log (1 + (G.minDegree : ℝ))) / (1 + (G.minDegree : ℝ)) := by rfl

end SimpleGraph
