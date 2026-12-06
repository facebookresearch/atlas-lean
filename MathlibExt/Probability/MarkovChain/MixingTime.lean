/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import MathlibExt.Probability.ErgodicMarkovChain
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.TotalVariationDistance

import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.MeasureTheory.Measure.Real
import MathlibExt.Probability.PoincareMixing

/-!
# Total-variation mixing time of a finite Markov chain

On a nonempty finite state space, `distToStationarity` is the maximum distance of an `n`-step
row from the target distribution, and `pairwiseDist` is the maximum distance between two
`n`-step rows. The `mixingTime` is the first natural time at which the former distance is at
most the tolerance, or `⊤` if none exists. No irreducibility or aperiodicity is assumed.

The definitions use matrix powers and the half-sum formula `tvDist`. For equal-mass vectors
this formula gives the maximum absolute difference of event masses; in particular it agrees with
`TotalVariationDistance.totalVariationDist` on probability measures on a finite discrete space.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017,
  Proposition 4.2 and Sections 4.4–4.5 (definitions of `d`, `d̄`, and mixing time).
-/

@[expose] public section

open Finset Matrix

namespace StochasticMatrix

variable {M : ℕ}

/-- The underlying matrix of a bundled stochastic matrix is row-stochastic. -/
theorem toMatrix_mem_rowStochastic (P : StochasticMatrix M) :
    P.toMatrix ∈ Matrix.rowStochastic ℝ (Fin (M + 1)) :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨P.nonneg, P.row_sum⟩

/-- The canonical stationarity predicate is invariance under left vector multiplication. -/
theorem isStationary_iff_vecMul_eq (P : StochasticMatrix M) (π : Distribution M) :
    P.IsStationary π ↔ π.val ᵥ* P.toMatrix = π.val :=
  ⟨fun h => funext h, fun h j => congrFun h j⟩

end StochasticMatrix

namespace MathlibExt.Probability.MarkovMixing

variable {S : Type*} [Fintype S]

private theorem tvDist_eq_sum_posPart {μ ν : S → ℝ} (h : ∑ x, μ x = ∑ x, ν x) :
    tvDist μ ν = ∑ x, (μ x - ν x)⁺ := by
  have hzero : ∑ x, (μ x - ν x) = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]
  have hsum : ∑ x, (|μ x - ν x| + (μ x - ν x)) = 2 * ∑ x, (μ x - ν x)⁺ := by
    simp_rw [abs_add_eq_two_nsmul_posPart, two_nsmul, Finset.sum_add_distrib, two_mul]
  rw [Finset.sum_add_distrib, hzero, add_zero] at hsum
  rw [tvDist_eq_sum_abs_sub_div_two, hsum, mul_comm, mul_div_cancel_right₀ _ (by norm_num)]

private theorem sum_sub_le_tvDist {μ ν : S → ℝ} (h : ∑ x, μ x = ∑ x, ν x) (A : Finset S) :
    (∑ x ∈ A, μ x) - (∑ x ∈ A, ν x) ≤ tvDist μ ν := by
  rw [← Finset.sum_sub_distrib, tvDist_eq_sum_posPart h]
  calc
    ∑ x ∈ A, (μ x - ν x) ≤ ∑ x ∈ A, (μ x - ν x)⁺ :=
      Finset.sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ ∑ x, (μ x - ν x)⁺ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        le_max_right _ _

/-- For two equal-mass vectors on a finite set, `tvDist` is the maximum of
`|μ(A) - ν(A)|` over all subsets `A`. The maximum is attained at `{x | ν x ≤ μ x}`. -/
theorem tvDist_isGreatest_abs_sum_sub {μ ν : S → ℝ} (h : ∑ x, μ x = ∑ x, ν x) :
    IsGreatest (Set.range fun A : Finset S => |(∑ x ∈ A, μ x) - (∑ x ∈ A, ν x)|)
      (tvDist μ ν) := by
  classical
  refine ⟨⟨Finset.univ.filter (fun x => ν x ≤ μ x), ?_⟩, ?_⟩
  · change |(∑ x ∈ Finset.univ.filter (fun x => ν x ≤ μ x), μ x) -
      (∑ x ∈ Finset.univ.filter (fun x => ν x ≤ μ x), ν x)| = tvDist μ ν
    have heq : (∑ x ∈ Finset.univ.filter (fun x => ν x ≤ μ x), (μ x - ν x)) =
        ∑ x, (μ x - ν x)⁺ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : ν x ≤ μ x
      · simp [hx, posPart]
      · simp [hx, posPart, max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))]
    rw [← Finset.sum_sub_distrib, heq, tvDist_eq_sum_posPart h]
    exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  · rintro _ ⟨A, rfl⟩
    exact abs_sub_le_iff.mpr ⟨sum_sub_le_tvDist h A, tvDist_comm ν μ ▸ sum_sub_le_tvDist h.symm A⟩

open MeasureTheory in
/-- On a finite discrete space, the half-sum total variation of two probability mass vectors
agrees with the supremum total variation distance of their probability measures. -/
theorem tvDist_eq_totalVariationDist [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (fun x => μ.real {x}) (fun x => ν.real {x}) =
      TotalVariationDistance.totalVariationDist μ ν := by
  classical
  have hμν : ∑ x, μ.real {x} = ∑ x, ν.real {x} := by simp
  have hmax := tvDist_isGreatest_abs_sum_sub hμν
  change _ = ⨆ A : {s : Set S // MeasurableSet s}, |μ.real A.val - ν.real A.val|
  apply le_antisymm
  · obtain ⟨A, hA⟩ := hmax.1
    rw [← hA]
    dsimp only
    rw [sum_measureReal_singleton, sum_measureReal_singleton]
    let A' : {s : Set S // MeasurableSet s} := ⟨(A : Set S), A.measurableSet⟩
    exact le_ciSup (Set.finite_range fun s : {s : Set S // MeasurableSet s} =>
      |μ.real s.val - ν.real s.val|).bddAbove A'
  · refine ciSup_le fun A => ?_
    apply hmax.2
    refine ⟨A.val.toFinset, ?_⟩
    simp

variable [DecidableEq S] [Nonempty S]

/-- The worst-case distance `d(t)` from a `t`-step row of `P` to `π`. For a stochastic matrix
and stationary probability vector `π`, this is the distance to stationarity at time `t`. -/
noncomputable def distToStationarity (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x => tvRow (P ^ t) π x

/-- The largest total-variation distance `d̄(t)` between two `t`-step rows of `P`. -/
noncomputable def pairwiseDist (P : Matrix S S ℝ) (t : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun xy : S × S => tvRow (P ^ t) ((P ^ t) xy.2) xy.1

/-- The least natural time `t` with `distToStationarity P π t ≤ ε`, including time zero.
It is `⊤` if no time meets the tolerance. Conventionally `ε` is positive. -/
noncomputable def mixingTime (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ∞ :=
  ⨅ t : {t : ℕ // distToStationarity P π t ≤ ε}, (t.val : ℕ∞)

variable {P : Matrix S S ℝ} {π : S → ℝ} {t : ℕ} {ε : ℝ}

/-- A bound on the worst-case distance is equivalent to the same bound for every row. -/
theorem distToStationarity_le_iff :
    distToStationarity P π t ≤ ε ↔ ∀ x, tvRow (P ^ t) π x ≤ ε := by
  simp [distToStationarity]

/-- A bound on the worst pairwise distance holds exactly when it holds for all pairs of rows. -/
theorem pairwiseDist_le_iff :
    pairwiseDist P t ≤ ε ↔ ∀ x y, tvRow (P ^ t) ((P ^ t) y) x ≤ ε := by
  simp [pairwiseDist]

/-- The previous quarter-threshold predicate is the worst-case distance bound at `1 / 4`. -/
theorem isMixedAt_iff_distToStationarity_le :
    IsMixedAt P π t ↔ distToStationarity P π t ≤ 1 / 4 :=
  distToStationarity_le_iff.symm

/-- The mixing time is infinite exactly when all natural times miss the threshold. -/
theorem mixingTime_eq_top_iff : mixingTime P π ε = ⊤ ↔ ∀ t, ε < distToStationarity P π t := by
  rw [mixingTime, ENat.iInf_natCast_eq_top]
  simp [isEmpty_subtype, not_le]

/-- If the mixing time is finite, it meets the threshold and is the least time to do so. -/
theorem mixingTime_eq_natCast_iff :
    mixingTime P π ε = (t : ℕ∞) ↔
      distToStationarity P π t ≤ ε ∧ ∀ u, distToStationarity P π u ≤ ε → t ≤ u := by
  rw [mixingTime, ENat.iInf_eq_natCast_iff]
  simp [Subtype.exists]

/-- Time zero is the mixing time exactly when the initial worst-case distance meets the bound. -/
theorem mixingTime_eq_zero_iff : mixingTime P π ε = 0 ↔ distToStationarity P π 0 ≤ ε := by
  simpa using (mixingTime_eq_natCast_iff (P := P) (π := π) (ε := ε) (t := 0))

/-- For a stochastic matrix and stationary target, the worst-case distance is nonincreasing. -/
theorem antitone_distToStationarity (hP : P ∈ Matrix.rowStochastic ℝ S) (hπ : π ᵥ* P = π) :
    Antitone (distToStationarity P π) := by
  apply antitone_nat_of_succ_le
  intro n
  exact distToStationarity_le_iff.mpr fun x =>
    (PoincareMixing.tvDist_pow_succ_le hP hπ x n).trans
      (distToStationarity_le_iff.mp le_rfl x)

/-- For a stochastic matrix and stationary target, the mixing time is at most `t` exactly
when the distance at `t` meets the threshold. -/
theorem mixingTime_le_iff (hP : P ∈ Matrix.rowStochastic ℝ S) (hπ : π ᵥ* P = π) :
    mixingTime P π ε ≤ (t : ℕ∞) ↔ distToStationarity P π t ≤ ε := by
  constructor
  · intro ht
    have hfin : mixingTime P π ε ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) ht
    have heq := ENat.natCast_toNat_eq_self.mpr hfin
    exact (antitone_distToStationarity hP hπ (ENat.toNat_le_of_le_natCast ht)).trans
      (mixingTime_eq_natCast_iff.mp heq.symm).1
  · intro ht
    exact iInf_le (fun u : {u : ℕ // distToStationarity P π u ≤ ε} => (u.val : ℕ∞)) ⟨t, ht⟩

end MathlibExt.Probability.MarkovMixing

namespace StochasticMatrix

open MathlibExt.Probability.MarkovMixing

/-- For a bundled stochastic matrix and stationary distribution, the mixing time is at most `t`
exactly when every `t`-step row from `matPow` is within the tolerance. -/
theorem mixingTime_le_iff {M : ℕ} {P : StochasticMatrix M} {π : Distribution M}
    (hπ : P.IsStationary π) {ε : ℝ} {t : ℕ} :
    mixingTime P.toMatrix π.val ε ≤ (t : ℕ∞) ↔
      ∀ x, tvDist (P.matPow t x) π.val ≤ ε := by
  have hrow (x : Fin (M + 1)) : P.matPow t x = (P.toMatrix ^ t) x :=
    funext (P.matPow_eq_pow t x)
  rw [MathlibExt.Probability.MarkovMixing.mixingTime_le_iff P.toMatrix_mem_rowStochastic
    ((P.isStationary_iff_vecMul_eq π).mp hπ), distToStationarity_le_iff]
  simp only [tvRow_eq_tvDist, hrow]

end StochasticMatrix
