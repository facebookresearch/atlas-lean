/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.MatroidSecretary
public import Mathlib.Combinatorics.Matroid.Constructions

/-!
# Matroid secretary optimum and payoff (tests)

Concrete checks of `Cslib.Algorithms.Lean.Online.MatroidSecretaryWanted.opt_expectedWeight` on
two-element instances with distinct nonzero weights. On the free instance the optimum is
attained, the expected-weight sum formula holds, the accept-all strategy is feasible so its
expected weight is at most the optimum, every strategy is bounded by the optimum, the optimum
equals the total weight three, and the expected accepted weight of the accept-all strategy is
three. On the rank-one instance the optimum is two, strictly less than the total weight three,
the accept-all strategy is infeasible, and the accept-first strategy is feasible so its
expected weight is at most the optimum.
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal

namespace CSLibExtTest.ComputerScience.MatroidSecretary

open Cslib.Algorithms.Lean.Online.MatroidSecretary
open Cslib.Algorithms.Lean.Online.MatroidSecretaryWanted
open Cslib.Algorithms.Lean.Online.CompetitiveFramework (Strategy run run_nil
  run_append_singleton runFrom)

/-- Test weights on two elements: distinct and nonzero. -/
def testWeight : Fin 2 → ℝ≥0
  | 0 => 1
  | 1 => 2

/-- Test instance: the free matroid on two elements with the test weights. -/
def testInstance : Instance (Fin 2) :=
  ⟨Matroid.freeOn Set.univ, Matroid.freeOn_ground, testWeight⟩

/-- Test strategy: accept every arrival. -/
def testStrategy : Strategy (Fin 2 × ℝ≥0) Bool := fun _ ↦ true

/-- Every strategy is feasible for the free test matroid. -/
theorem feasible_of_free (A : Strategy (Fin 2 × ℝ≥0) Bool) :
    Feasible testInstance.matroid A := by
  refine ⟨Matroid.freeOn_ground, fun P _ σ k ↦ Matroid.freeOn_indep (Set.subset_univ _)⟩

/-- The optimum is attained on the test instance
(part 1 of `Cslib.Algorithms.Lean.Online.MatroidSecretaryWanted.opt_expectedWeight`). -/
theorem test_isGreatest : IsGreatest
    {z | ∃ I : Finset (Fin 2), testInstance.matroid.Indep (I : Set (Fin 2)) ∧
      z = ∑ e ∈ I, testInstance.weight e} testInstance.opt :=
  (opt_expectedWeight testInstance testStrategy).1

/-- The expected-weight sum formula on the test instance
(part 2 of `Cslib.Algorithms.Lean.Online.MatroidSecretaryWanted.opt_expectedWeight`). -/
theorem test_expectedWeight_eq : testInstance.expectedWeight testStrategy =
    ∑ σ : ArrivalOrder (Fin 2), (arrivalLaw (Fin 2) σ).toReal *
      ∑ e ∈ accepted testStrategy (testInstance.arrivals σ),
        (testInstance.weight e : ℝ) :=
  (opt_expectedWeight testInstance testStrategy).2.1

/-- The feasibility bound on the test instance
(part 3 of `Cslib.Algorithms.Lean.Online.MatroidSecretaryWanted.opt_expectedWeight`). -/
theorem test_le_opt :
    testInstance.expectedWeight testStrategy ≤ (testInstance.opt : ℝ) :=
  (opt_expectedWeight testInstance testStrategy).2.2
    (feasible_of_free testStrategy)

/-- Corollary: on the free two-element instance every strategy is bounded by the optimum. -/
theorem every_strategy_le_opt (A : Strategy (Fin 2 × ℝ≥0) Bool) :
    testInstance.expectedWeight A ≤ (testInstance.opt : ℝ) :=
  (opt_expectedWeight testInstance A).2.2 (feasible_of_free A)

/-- Corollary: on the free matroid the optimum is the total weight. -/
theorem opt_eq_totalWeight : testInstance.opt =
    ∑ e ∈ Finset.univ, testInstance.weight e := by
  have h := (opt_expectedWeight testInstance testStrategy).1
  have hmem : (∑ e ∈ Finset.univ, testInstance.weight e) ∈
      {z | ∃ I : Finset (Fin 2), testInstance.matroid.Indep (I : Set (Fin 2)) ∧
        z = ∑ e ∈ I, testInstance.weight e} :=
    ⟨Finset.univ, Matroid.freeOn_indep (Set.subset_univ _), rfl⟩
  have hub : (∑ e ∈ Finset.univ, testInstance.weight e) ∈ upperBounds
      {z | ∃ I : Finset (Fin 2), testInstance.matroid.Indep (I : Set (Fin 2)) ∧
        z = ∑ e ∈ I, testInstance.weight e} := by
    intro z hz
    obtain ⟨I, -, rfl⟩ := hz
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun e _ _ ↦ zero_le)
  exact le_antisymm (hub h.1) (h.2 hmem)

/-- The total test weight is three. -/
theorem total_eq_three : ∑ e ∈ Finset.univ, testInstance.weight e = 3 := by
  have hw0 : testInstance.weight 0 = 1 := rfl
  have hw1 : testInstance.weight 1 = 2 := rfl
  norm_num [Fin.sum_univ_two, hw0, hw1]

/-- The test optimum is three. -/
theorem opt_eq_three : testInstance.opt = 3 := by
  rw [opt_eq_totalWeight, total_eq_three]

/-- The rank-one uniform matroid on two elements: a set is independent exactly when it has at
most one element. -/
def rankOneMatroid : Matroid (Fin 2) :=
  (IndepMatroid.ofFinite (E := Set.univ) Set.finite_univ (fun I ↦ I.Subsingleton)
    (by
      intro x hx
      exact absurd hx (Set.notMem_empty x))
    (by
      intro I J hJ hIJ
      exact hJ.anti hIJ)
    (by
      intro I J hI hJ hlt
      have hIfin : I.Finite := hI.finite
      have hJfin : J.Finite := hJ.finite
      have hJn1 : J.ncard ≤ 1 := by
        by_contra hcon
        have hlt1 : 1 < J.ncard := by omega
        rw [Set.one_lt_ncard_iff hJfin] at hlt1
        obtain ⟨a, b, ha, hb, hab⟩ := hlt1
        exact hab (hJ ha hb)
      have hI0 : I.ncard = 0 := by omega
      have hIemp : I = ∅ := (Set.ncard_eq_zero hIfin).mp hI0
      obtain ⟨e, heJ⟩ := (Set.ncard_pos hJfin).mp (by omega)
      refine ⟨e, heJ, (by rw [hIemp]; exact Set.notMem_empty e), ?_⟩
      rw [hIemp]
      intro x hx y hy
      rw [Set.mem_insert_iff, Set.mem_empty_iff_false] at hx hy
      simp only [or_false] at hx hy
      rw [hx, hy])
    (by
      intro I _
      simp)).matroid

/-- The rank-one matroid has the whole type as its ground set. -/
theorem rankOneMatroid_ground : rankOneMatroid.E = Set.univ := rfl

/-- In the rank-one matroid, independence is having at most one element. -/
theorem rankOne_indep_iff (I : Set (Fin 2)) :
    rankOneMatroid.Indep I ↔ I.Subsingleton := Iff.rfl

/-- Rank-one test instance: the rank-one matroid on two elements with the test weights. -/
def rankOneInstance : Instance (Fin 2) :=
  ⟨rankOneMatroid, rankOneMatroid_ground, testWeight⟩

/-- Every element of `Fin 2` is zero or one. -/
theorem fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  have hx := x.2
  have h : x.val = 0 ∨ x.val = 1 := by omega
  rcases h with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

/-- The rank-one weights are bounded by two. -/
theorem rankOne_weight_le_two (e : Fin 2) : rankOneInstance.weight e ≤ 2 := by
  have hw0 : rankOneInstance.weight 0 = 1 := rfl
  have hw1 : rankOneInstance.weight 1 = 2 := rfl
  rcases fin_two_eq_zero_or_one e with rfl | rfl
  · rw [hw0]
    exact one_le_two
  · rw [hw1]

/-- On the rank-one instance the optimum is two. -/
theorem rankOne_opt : rankOneInstance.opt = 2 := by
  have h1 := (opt_expectedWeight rankOneInstance testStrategy).1
  have hmem : (2 : ℝ≥0) ∈ {z | ∃ I : Finset (Fin 2),
      rankOneInstance.matroid.Indep (I : Set (Fin 2)) ∧
      z = ∑ e ∈ I, rankOneInstance.weight e} := by
    refine ⟨{1}, (rankOne_indep_iff _).mpr ?_, ?_⟩
    · rw [Finset.coe_singleton]
      intro x hx y hy
      rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    · exact (rfl : (2 : ℝ≥0) = rankOneInstance.weight 1).trans
        (Finset.sum_singleton _ _).symm
  have hub : (2 : ℝ≥0) ∈ upperBounds {z | ∃ I : Finset (Fin 2),
      rankOneInstance.matroid.Indep (I : Set (Fin 2)) ∧
      z = ∑ e ∈ I, rankOneInstance.weight e} := by
    intro z hz
    obtain ⟨I, hIindep, rfl⟩ := hz
    have hss : (I : Set (Fin 2)).Subsingleton := (rankOne_indep_iff _).mp hIindep
    have hcard : I.card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦
        hss (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
    have hle : ∀ e ∈ I, rankOneInstance.weight e ≤ 2 :=
      fun e _ ↦ rankOne_weight_le_two e
    calc ∑ e ∈ I, rankOneInstance.weight e ≤ I.card • 2 :=
            Finset.sum_le_card_nsmul _ _ _ hle
        _ ≤ 1 • 2 := nsmul_le_nsmul_left (by positivity) hcard
        _ = 2 := one_nsmul 2
  exact h1.unique ⟨hmem, hub⟩

/-- The rank-one total weight is three. -/
theorem rankOne_total_eq_three :
    ∑ e ∈ Finset.univ, rankOneInstance.weight e = 3 := total_eq_three

/-- On the rank-one instance the optimum is strictly less than the total weight. -/
theorem rankOne_opt_lt_total :
    rankOneInstance.opt < ∑ e ∈ Finset.univ, rankOneInstance.weight e := by
  rw [rankOne_opt, rankOne_total_eq_three]
  norm_num

/-- The run of the accept-all strategy answers every request. -/
theorem runFrom_const_true {E : Type*} (past σ : List (E × ℝ≥0)) :
    runFrom (fun _ ↦ true) past σ = σ.map fun r ↦ (r, true) := by
  induction σ generalizing past with
  | nil => rfl
  | cons r σ ih => simp [runFrom, ih]

/-- The accept-all strategy accepts every arrival. -/
theorem accepted_const_true {E : Type*} [Fintype E] [DecidableEq E]
    (xs : List (E × ℝ≥0)) :
    accepted (fun _ ↦ true) xs = (xs.map Prod.fst).toFinset := by
  ext e
  simp only [accepted, run, runFrom_const_true, List.mem_toFinset, List.mem_filterMap,
    List.mem_map]
  constructor
  · rintro ⟨x, ⟨r, hr, rfl⟩, hfx⟩
    exact ⟨r, hr, by simpa using hfx⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(r, true), ⟨r, hr, rfl⟩, by simp⟩

/-- The accept-all strategy accepts every element on arrivals. -/
theorem accepted_arrivals_const_true (P : Instance (Fin 2)) (σ : ArrivalOrder (Fin 2)) :
    accepted testStrategy (P.arrivals σ) = Finset.univ := by
  have hA : testStrategy = (fun _ : List (Fin 2 × ℝ≥0) ↦ true) := rfl
  rw [hA, accepted_const_true]
  simp only [Instance.arrivals, List.map_ofFn]
  ext e
  simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_univ]
  refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨σ.symm e, ?_⟩⟩
  change (σ (σ.symm e), P.weight (σ (σ.symm e))).1 = e
  rw [σ.apply_symm_apply e]

/-- The accept-all strategy is infeasible for the rank-one matroid. -/
theorem not_feasible_acceptAll_rankOne : ¬ Feasible rankOneMatroid testStrategy := by
  rintro ⟨-, hdep⟩
  have h := hdep rankOneInstance rfl ((Fintype.equivFin (Fin 2)).symm)
    (rankOneInstance.arrivals ((Fintype.equivFin (Fin 2)).symm)).length
  rw [List.take_length, accepted_arrivals_const_true] at h
  rw [rankOne_indep_iff] at h
  have h01 : (0 : Fin 2) = 1 :=
    h (Finset.mem_coe.mpr (Finset.mem_univ 0)) (Finset.mem_coe.mpr (Finset.mem_univ 1))
  exact absurd h01 (by decide)

/-- Accept-first strategy: accept exactly when at most one arrival has been seen. -/
def acceptFirst : Strategy (Fin 2 × ℝ≥0) Bool := fun xs ↦ decide (xs.length ≤ 1)

/-- The accepted set on no arrivals is empty. -/
theorem accepted_nil {E : Type*} [Fintype E] (A : Strategy (E × ℝ≥0) Bool) :
    accepted A [] = ∅ := by
  simp [accepted, run_nil]

/-- Membership in the accepted set over an appended arrival. -/
theorem accepted_append_mem {E : Type*} [Fintype E] (A : Strategy (E × ℝ≥0) Bool)
    (xs : List (E × ℝ≥0)) (r : E × ℝ≥0) (e : E) :
    e ∈ accepted A (xs ++ [r]) ↔
      e ∈ accepted A xs ∨ (A (xs ++ [r]) = true ∧ e = r.1) := by
  have hrun := run_append_singleton A xs r
  simp only [accepted, hrun, List.filterMap_append, List.mem_toFinset, List.mem_append]
  cases hd : A (xs ++ [r]) <;> simp [List.filterMap_nil]

/-- The accept-first strategy is feasible for the rank-one matroid. -/
theorem feasible_acceptFirst : Feasible rankOneMatroid acceptFirst := by
  refine ⟨rankOneMatroid_ground, fun P _ σ k ↦ (rankOne_indep_iff _).mpr ?_⟩
  induction k with
  | zero =>
      rw [List.take_zero, accepted_nil]
      intro x hx
      simp at hx
  | succ k ih =>
      rw [List.take_add_one]
      cases hl : (P.arrivals σ)[k]? with
      | none =>
          simp only [Option.toList_none, List.append_nil]
          exact ih
      | some r =>
          simp only [Option.toList_some]
          have hk : k < (P.arrivals σ).length := by
            by_contra hcon
            have hle : (P.arrivals σ).length ≤ k := by omega
            rw [List.getElem?_eq_none hle] at hl
            simp at hl
          have hmin : min k (P.arrivals σ).length = k := Nat.min_eq_left (le_of_lt hk)
          have hlen : ((P.arrivals σ).take k ++ [r]).length = k + 1 := by
            rw [List.length_append, List.length_take, hmin]
            rfl
          by_cases hk0 : k = 0
          · subst hk0
            rw [List.take_zero] at hlen ⊢
            have hA : acceptFirst ([] ++ [r]) = true := by
              change decide _ = true
              rw [hlen]
              exact decide_eq_true (by omega)
            intro e he f hf
            rw [Finset.mem_coe, accepted_append_mem _ _ _ _, accepted_nil] at he hf
            rw [hA] at he hf
            simp only [Finset.notMem_empty, false_or] at he hf
            rw [he.2, hf.2]
          · have hk1 : 1 ≤ k := by omega
            have hA : acceptFirst ((P.arrivals σ).take k ++ [r]) = false := by
              change decide _ = false
              rw [hlen]
              exact decide_eq_false (by omega)
            intro e he f hf
            rw [Finset.mem_coe, accepted_append_mem _ _ _ _] at he hf
            rw [hA] at he hf
            have hft : (false : Bool) = true ↔ False := by simp
            simp only [hft, false_and, or_false] at he hf
            exact ih (Finset.mem_coe.mpr he) (Finset.mem_coe.mpr hf)

/-- On the rank-one instance the accept-first strategy is bounded by the optimum. -/
theorem acceptFirst_le_opt :
    rankOneInstance.expectedWeight acceptFirst ≤ (rankOneInstance.opt : ℝ) :=
  (opt_expectedWeight rankOneInstance acceptFirst).2.2 feasible_acceptFirst

/-- On the rank-one instance the accept-first bound is the concrete bound two. -/
theorem acceptFirst_le_two : rankOneInstance.expectedWeight acceptFirst ≤ 2 := by
  have h := acceptFirst_le_opt
  rw [rankOne_opt] at h
  norm_num at h ⊢
  exact h

/-- The expected accepted weight of the accept-all strategy on the free instance is three. -/
theorem expectedWeight_acceptAll_free : testInstance.expectedWeight testStrategy = 3 := by
  have hinner : ∀ σ : ArrivalOrder (Fin 2),
      (∑ e ∈ accepted testStrategy (testInstance.arrivals σ),
        (testInstance.weight e : ℝ)) = 3 := by
    intro σ
    rw [accepted_arrivals_const_true]
    have hw0 : testInstance.weight 0 = 1 := rfl
    have hw1 : testInstance.weight 1 = 2 := rfl
    norm_num [Fin.sum_univ_two, hw0, hw1]
  have hmass : ∀ σ : ArrivalOrder (Fin 2), (arrivalLaw (Fin 2) σ).toReal = 1 / 2 := by
    intro σ
    rw [arrivalLaw_apply]
    have h2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    rw [h2]
    have hfact : Nat.factorial 2 = 2 := by decide
    rw [hfact, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  have hcard : Fintype.card (ArrivalOrder (Fin 2)) = 2 := by
    have h2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    change Fintype.card (Fin (Fintype.card (Fin 2)) ≃ Fin 2) = 2
    rw [h2]
    change Fintype.card (Equiv.Perm (Fin 2)) = 2
    rw [Fintype.card_perm, h2]
    decide
  calc testInstance.expectedWeight testStrategy
        = ∑ σ : ArrivalOrder (Fin 2), (arrivalLaw (Fin 2) σ).toReal *
            ∑ e ∈ accepted testStrategy (testInstance.arrivals σ),
              (testInstance.weight e : ℝ) :=
          test_expectedWeight_eq
      _ = ∑ σ : ArrivalOrder (Fin 2), (1 / 2 : ℝ) * 3 := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [hmass σ, hinner σ]
      _ = 3 := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
          norm_num

end CSLibExtTest.ComputerScience.MatroidSecretary

end
