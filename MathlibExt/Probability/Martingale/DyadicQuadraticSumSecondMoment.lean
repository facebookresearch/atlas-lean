/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.DyadicQuadraticVariation
import MathlibExt.Probability.MartingaleOrthogonality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform second-moment bound for dyadic quadratic sums

The proof samples the martingale at deterministic times, including the last truncated endpoint.
A discrete energy has nonpositive expected drift by orthogonality to past-measurable factors.

Source: Dexter Chua, *Part III — Stochastic Calculus and Applications*, §2.4, bounded-martingale
case, for the untruncated grid estimate. The deterministic-partition proof below is derived here.
-/

open MeasureTheory
open scoped BigOperators NNReal
open MathlibExt.Probability.Martingale

namespace WantedExt.Probability.DyadicSquaredIncrementsSecondMoment

namespace PartitionEstimate

open Filter Finset
open scoped ENNReal

-- q records the squared increments accumulated so far and x is the current value.
private def energy (K q x : ℝ) := q ^ 2 + (2 * q + 6 * K ^ 2) * (K ^ 2 - x ^ 2)

-- On moving from x to y, the only possible positive change in the energy is a
-- multiple of the increment with coefficient known at the beginning of the interval.
private lemma energy_step {K x y : ℝ} (q : ℝ) (hx : |x| ≤ K) (hy : |y| ≤ K) :
    energy K (q + (y - x) ^ 2) y ≤ energy K q x - (y - x) * ((4 * q + 12 * K ^ 2) * x) := by
  have hK := (abs_nonneg x).trans hx
  have h := (abs_sub y x).trans (add_le_add hy hx)
  have sqBound := (sq_le_sq₀ (abs_nonneg (y - x)) (add_nonneg hK hK)).mpr h
  rw [sq_abs] at sqBound
  have rem : (y - x) ^ 2 - 4 * K ^ 2 - 2 * y ^ 2 ≤ 0 := by nlinarith only [sqBound, sq_nonneg y]
  unfold energy
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (y - x)) rem]

private lemma sq_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f ⊤ μ) : MemLp (fun ω => f ω ^ 2) ⊤ μ := by
  simp only [sq]
  exact hf.mul hf

private lemma partition_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (K : ℝ) (h0 : ∀ᵐ ω ∂μ, X 0 ω = 0) (hb : ∀ᵐ ω ∂μ, ∀ i, |X i ω| ≤ K) (N : ℕ) :
    (∫ ω, (∑ i ∈ range N, (X (i + 1) ω - X i ω) ^ 2) ^ 2 ∂μ) ≤ 6 * K ^ 4 := by
  let d (i : ℕ) := X (i + 1) - X i
  let Q (j : ℕ) (ω : Ω) := ∑ i ∈ range j, (d i ω) ^ 2
  let V (j : ℕ) (ω : Ω) := energy K (Q j ω) (X j ω)
  let Y (j : ℕ) (ω : Ω) := (4 * Q j ω + 12 * K ^ 2) * X j ω
  have xm (i) : MemLp (X i) ⊤ μ := MemLp.of_bound (hX.integrable i).aestronglyMeasurable K
    (hb.mono fun ω h => by simpa only [Real.norm_eq_abs] using h i)
  have dm (i) : MemLp (d i) ⊤ μ := (xm (i + 1)).sub (xm i)
  have qm (j) : MemLp (Q j) ⊤ μ := memLp_finsetSum _ fun i _ => sq_memLp (dm i)
  have vm (j) : MemLp (V j) ⊤ μ := (sq_memLp (qm j)).add
    ((((qm j).const_mul 2).add (memLp_top_const (6 * K ^ 2))).mul
      ((memLp_top_const (K ^ 2)).sub (sq_memLp (xm j))))
  have ym (j) : MemLp (Y j) ⊤ μ :=
    (((qm j).const_mul 4).add (memLp_top_const (12 * K ^ 2))).mul (xm j)
  have adapted (j) : StronglyMeasurable[ℱ j] (Q j) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro i hi
    have le : i + 1 ≤ j := mem_range.mp hi
    exact (((hX.stronglyAdapted _).mono (ℱ.mono le)).sub
      ((hX.stronglyAdapted _).mono (ℱ.mono (Nat.le_of_lt le)))).pow 2
  have drift (j) : (∫ ω, V (j + 1) ω ∂μ) ≤ ∫ ω, V j ω ∂μ := by
    have ya : StronglyMeasurable[ℱ j] (Y j) :=
      (((adapted j).const_mul 4).add stronglyMeasurable_const).mul (hX.stronglyAdapted j)
    have centered := hX.integral_sub_mul_eq_zero (Nat.le_succ j) ya
      ((sq_memLp (ym j)).integrable le_top) (fun i => (sq_memLp (xm i)).integrable le_top)
    have di : Integrable (fun ω => d j ω * Y j ω) μ :=
      ((dm j).mul (ym j) : MemLp (d j * Y j) ⊤ μ).integrable le_top
    have vi := (vm j).integrable le_top
    calc
      _ ≤ ∫ ω, V j ω - d j ω * Y j ω ∂μ := by
        apply integral_mono_ae ((vm _).integrable le_top) (vi.sub di)
        filter_upwards [hb] with ω h
        have update : Q (j + 1) ω = Q j ω + (d j ω) ^ 2 := sum_range_succ ..
        change energy K (Q (j + 1) ω) _ ≤ _
        rw [update]; exact energy_step _ (h j) (h (j + 1))
      _ = _ := by
        rw [integral_sub vi di]
        change _ - (∫ ω, (X (j + 1) ω - X j ω) * Y j ω ∂μ) = _
        rw [centered, sub_zero]
  have initial : (∫ ω, V 0 ω ∂μ) = 6 * K ^ 4 := by
    calc
      _ = ∫ _ : Ω, 6 * K ^ 4 ∂μ := integral_congr_ae (h0.mono fun ω h => by
        simp [V, Q, energy, h]; ring)
      _ = _ := by simp
  calc
    _ ≤ ∫ ω, V N ω ∂μ := by
      apply integral_mono_ae ((sq_memLp (qm N)).integrable le_top) ((vm N).integrable le_top)
      filter_upwards [hb] with ω h
      have sqBound := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (h N))).mpr (h N)
      rw [sq_abs] at sqBound
      have qpos : 0 ≤ Q N ω := sum_nonneg fun _ _ => sq_nonneg _
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr sqBound))
    _ ≤ ∫ ω, V 0 ω ∂μ := by
      have decr : Antitone (fun j => ∫ ω, V j ω ∂μ) := antitone_nat_of_succ_le drift
      exact decr (Nat.zero_le N)
    _ = _ := initial

end PartitionEstimate

/-- **Uniform second-moment bound for dyadic squared increments.** Let `M` be a real martingale
with continuous paths for a filtration `ℱ` satisfying the usual conditions (completeness
`ℱ.IsComplete μ` and right-continuity `ℱ.IsRightContinuous`), with `M 0 = 0` almost surely
and `|M t| ≤ K` for every `t ≥ 0` outside a single null set, where `0 < K`. For `n : ℕ`
and `T ≥ 0`, the dyadic quadratic sum `Q_T^n` (`dyadicQuadVar M T n`) adds the squared
increments of `M` over the `⌈T * 2 ^ n⌉` mesh-`2 ^ -n` intervals meeting `[0, T]`, the last
one truncated at `T`; every further term vanishes. Then `E[(Q_T^n) ^ 2] ≤ 48 * K ^ 4` on the
probability space carrying `M`.
Path continuity and the usual filtration conditions are retained from the continuous-time setting;
the estimate on a finite deterministic grid does not require them.

Source: Dexter Chua, *Part III — Stochastic Calculus and Applications*, §2.4, Quadratic
variation
(https://dec41.user.srcf.net/h/III_L/stochastic_calculus_and_applications/2_4),
proof of the bounded-martingale case, second-moment estimate, whose sum runs over the
untruncated grid up to `⌈2 ^ n * T⌉ * 2 ^ -n`. The source does not prove the bound for
the grid truncated at `T`. -/
public theorem Martingale.dyadic_squared_increments_second_moment_le
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {M : ℝ≥0 → Ω → ℝ} (K : ℝ) (T : ℝ≥0) (n : ℕ)
    (hM : Martingale M ℱ μ)
    (_hcomplete : ℱ.IsComplete μ)
    (_hright : ℱ.IsRightContinuous)
    (_hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (hK : 0 < K)
    (hbound : ∀ᵐ ω ∂μ, ∀ t, |M t ω| ≤ K) :
    ∫ ω, (dyadicQuadVar M T n ω) ^ 2 ∂μ ≤ 48 * K ^ 4 := by
  -- This finite-partition estimate does not require the path or filtration regularity hypotheses.
  let t (j : ℕ) : ℝ≥0 := min T ((j : ℝ≥0) / 2 ^ n)
  have mt : Monotone t := fun _ _ h => min_le_min_left _
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))
  let F : Filtration ℕ ‹MeasurableSpace Ω› := ⟨fun j => ℱ (t j), fun _ _ h => ℱ.mono (mt h),
    fun j => ℱ.le (t j)⟩
  have sampled : Martingale (fun j => M (t j)) F μ :=
    ⟨fun j => hM.stronglyAdapted (t j), fun _ _ h => hM.condExp_ae_eq (mt h)⟩
  have zero : t 0 = 0 := by simp [t]
  have bound := PartitionEstimate.partition_bound sampled K (zero ▸ h0)
    (hbound.mono fun _ h j => h (t j)) ⌈(T : ℝ) * 2 ^ n⌉₊
  unfold dyadicQuadVar
  dsimp only [t] at bound
  simp only [Nat.cast_succ] at bound
  exact bound.trans (by nlinarith only [pow_nonneg hK.le 4])

end WantedExt.Probability.DyadicSquaredIncrementsSecondMoment
