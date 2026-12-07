/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TeamGame.Dynamics
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Regularity of the solutions of the constrained adaptive dynamics of the team game

If the initial strategy of the constrained adaptive dynamics of the team game is `C^k` on
`[0, 1]`, so is the solution at every time (`hasContDiffRep_adaptiveSolution`).

## Implementation notes

* The selection gradient and the projected gradient send every element of `L^p[0, 1]` to a
  continuous function, and a `C^k` function to a `C^{k+1}` one, since `(∇E f)' = 2 f`
  (`hasContDiffRep_gradient_succ`). So `L^(m+1)` sends `L^p[0, 1]` into `C^m`.
* Splitting the exponential series after its term of order `k`,
  `exp(t L) f = ∑_{n ≤ k} tⁿ/n! Lⁿ f + L^(k+1) R f` for a bounded operator `R`
  (`exp_smul_eq_sum_add`), and each term is `C^k` when `f` is.
* The result, `hasContDiffRep_adaptiveSolution`, is undocumented; the page theorem
  `Domains.Biology.Ecology.TeamGame.constrainedAdaptiveDynamics` collects it.

## References

* C.-J. Karlsson, P. Gerlee and J. Rowlett, "An adaptive dynamics framework for microbial ecology
  and evolution", Sci. Rep. 15 (2025), 24307; numbering of arXiv:2401.17090v1 (the version read):
  Theorem 3.8.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology Nat ContDiff

namespace Domains.Biology.Ecology.TeamGame

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

local notation "E" => Lp ℝ p unitMeasure

/-- **`C^k` element of `L^p[0, 1]`.** An element of `L^p[0, 1]` is `C^k` if it has a
representative that is `k` times continuously differentiable on `[0, 1]`.

Source: introduced here, for the regularity `f₀ ∈ C^k([0, 1])` of C.-J. Karlsson, P. Gerlee and
J. Rowlett, "An adaptive dynamics framework for microbial ecology and evolution", Sci. Rep. 15
(2025), 24307; numbering of arXiv:2401.17090v1 (the version read), Theorem 3.8. -/
def HasContDiffRep (k : ℕ) (f : E) : Prop :=
  ∃ h : ℝ → ℝ, ContDiffOn ℝ k h (Icc 0 1) ∧ (f : ℝ → ℝ) =ᵐ[unitMeasure] h

namespace HasContDiffRep

variable {k : ℕ} {f g : Lp ℝ p unitMeasure}

-- `C^k` classes are closed under addition.
omit hp in
theorem add (hf : HasContDiffRep k f) (hg : HasContDiffRep k g) : HasContDiffRep k (f + g) := by
  obtain ⟨h₁, hc₁, he₁⟩ := hf
  obtain ⟨h₂, hc₂, he₂⟩ := hg
  refine ⟨h₁ + h₂, hc₁.add hc₂, ?_⟩
  filter_upwards [Lp.coeFn_add f g, he₁, he₂] with x hx h1 h2
  rw [hx, Pi.add_apply, Pi.add_apply, h1, h2]

-- `C^k` classes are closed under scalar multiplication.
omit hp in
theorem smul (c : ℝ) (hf : HasContDiffRep k f) : HasContDiffRep k (c • f) := by
  obtain ⟨h, hc, he⟩ := hf
  refine ⟨c • h, hc.const_smul c, ?_⟩
  filter_upwards [Lp.coeFn_smul c f, he] with x hx h1
  rw [hx, Pi.smul_apply, Pi.smul_apply, h1]

-- `C^k` classes are closed under subtraction.
omit hp in
theorem sub (hf : HasContDiffRep k f) (hg : HasContDiffRep k g) : HasContDiffRep k (f - g) := by
  obtain ⟨h₁, hc₁, he₁⟩ := hf
  obtain ⟨h₂, hc₂, he₂⟩ := hg
  refine ⟨h₁ - h₂, hc₁.sub hc₂, ?_⟩
  filter_upwards [Lp.coeFn_sub f g, he₁, he₂] with x hx h1 h2
  rw [hx, Pi.sub_apply, Pi.sub_apply, h1, h2]

-- A `C^k` class is `C^{k'}` for `k' ≤ k`.
omit hp in
theorem mono {k' : ℕ} (hf : HasContDiffRep k f) (hk : k' ≤ k) : HasContDiffRep k' f := by
  obtain ⟨h, hc, he⟩ := hf
  exact ⟨h, hc.of_le (by exact_mod_cast hk), he⟩

-- `C^k` classes are closed under finite sums.
omit hp in
theorem sum {ι : Type*} (s : Finset ι) {F : ι → E} (hF : ∀ i ∈ s, HasContDiffRep k (F i)) :
    HasContDiffRep k (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, contDiffOn_const (𝕜 := ℝ), ?_⟩
    simpa using Lp.coeFn_zero ℝ p unitMeasure
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

end HasContDiffRep

-- `x - 1/2` is smooth.
omit hp in
theorem hasContDiffRep_centered (k : ℕ) : HasContDiffRep k (centered : E) :=
  ⟨fun x => x - 1 / 2, ((contDiff_id (𝕜 := ℝ)).sub contDiff_const).contDiffOn, coeFn_centered⟩

/-! ### The gradient gains a derivative -/

-- `∇E(f)` is continuous.
theorem hasContDiffRep_gradient_zero (f : E) : HasContDiffRep 0 (gradient f) :=
  ⟨gradientFun f,
    (contDiffOn_zero (𝕜 := ℝ)).2 (continuous_gradientFun (integrable_extend f)).continuousOn,
    coeFn_gradient f⟩

-- `∇E` sends `C^k` to `C^{k+1}`, as `(∇E f)' = 2 f`.
theorem hasContDiffRep_gradient_succ {k : ℕ} {f : E} (hf : HasContDiffRep k f) :
    HasContDiffRep (k + 1) (gradient f) := by
  obtain ⟨h, hc, he⟩ := hf
  have hcont : ContinuousOn h (Icc 0 1) := hc.continuousOn
  have hint : ∀ x ∈ Icc (0 : ℝ) 1, IntervalIntegrable h volume 0 x := fun x hx =>
    (hcont.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable
  set U : ℝ → ℝ := fun x => 2 * (∫ y in (0 : ℝ)..x, h y) - ∫ y in (0 : ℝ)..1, h y
  have hU : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (2 * h x) (Icc 0 1) x := fun x hx => by
    have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
    have h1 : HasDerivWithinAt (fun u => ∫ y in (0 : ℝ)..u, h y) (h x) (Icc 0 1) x :=
      intervalIntegral.integral_hasDerivWithinAt_right (hint x hx)
        (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hcont x hx)
    exact (h1.const_mul 2).sub_const _
  have hdiff : DifferentiableOn ℝ U (Icc 0 1) := fun x hx => (hU x hx).differentiableWithinAt
  have hderiv : EqOn (derivWithin U (Icc 0 1)) (fun x => 2 * h x) (Icc 0 1) := fun x hx =>
    (hU x hx).derivWithin ((uniqueDiffOn_Icc zero_lt_one) x hx)
  refine ⟨U, ?_, ?_⟩
  · rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨hdiff, fun h' => absurd h' (by simp), ?_⟩
    exact (contDiffOn_const.mul hc).congr hderiv
  · have he' : ∀ᵐ x ∂unitMeasure, x ∈ Icc (0 : ℝ) 1 :=
      (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => hx)
    filter_upwards [coeFn_gradient f, he'] with x h1 hx
    rw [h1, gradientFun_eq (integrable_extend f), intervalIntegral_extend ⟨le_rfl, zero_le_one⟩ hx,
      intervalIntegral_extend ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩,
      intervalIntegral_congr_of_ae he ⟨le_rfl, zero_le_one⟩ hx,
      intervalIntegral_congr_of_ae he ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]

-- `A_c f` is continuous.
theorem hasContDiffRep_projectedGradient_zero (f : E) : HasContDiffRep 0 (projectedGradient f) := by
  rw [projectedGradient_apply]
  exact (hasContDiffRep_gradient_zero f).sub ((hasContDiffRep_centered 0).smul _)

-- `A_c` sends `C^k` to `C^{k+1}`.
theorem hasContDiffRep_projectedGradient_succ {k : ℕ} {f : E} (hf : HasContDiffRep k f) :
    HasContDiffRep (k + 1) (projectedGradient f) := by
  rw [projectedGradient_apply]
  exact (hasContDiffRep_gradient_succ hf).sub ((hasContDiffRep_centered _).smul _)

/-! ### Flows preserve regularity -/

-- An operator that sends `L^p[0, 1]` into `C⁰` and `C^k` into `C^{k+1}`.
def GainsDerivative (L : E →L[ℝ] E) : Prop :=
  (∀ f, HasContDiffRep 0 (L f)) ∧
    ∀ (k : ℕ) (f : E), HasContDiffRep k f → HasContDiffRep (k + 1) (L f)

-- The selection gradient gains a derivative.
theorem gainsDerivative_gradient : GainsDerivative (gradient : E →L[ℝ] E) :=
  ⟨hasContDiffRep_gradient_zero, fun _ _ => hasContDiffRep_gradient_succ⟩

-- The projected gradient gains a derivative.
theorem gainsDerivative_projectedGradient : GainsDerivative (projectedGradient : E →L[ℝ] E) :=
  ⟨hasContDiffRep_projectedGradient_zero, fun _ _ => hasContDiffRep_projectedGradient_succ⟩

-- `L^(n+1) f = L (Lⁿ f)`.
theorem pow_succ_apply (L : E →L[ℝ] E) (n : ℕ) (f : E) : (L ^ (n + 1)) f = L ((L ^ n) f) := by
  rw [pow_succ', mul_apply_eq_comp]

-- `L^(m+1)` sends `L^p[0, 1]` into `C^m`.
theorem GainsDerivative.pow_succ {L : E →L[ℝ] E} (hL : GainsDerivative L) (m : ℕ) (f : E) :
    HasContDiffRep m ((L ^ (m + 1)) f) := by
  induction m generalizing f with
  | zero => simpa using hL.1 f
  | succ m ih => rw [pow_succ_apply]; exact hL.2 m _ (ih f)

-- The powers of `L` preserve `C^k`.
theorem GainsDerivative.pow {L : E →L[ℝ] E} (hL : GainsDerivative L) {k : ℕ} {f : E}
    (hf : HasContDiffRep k f) (m : ℕ) : HasContDiffRep k ((L ^ m) f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [pow_succ_apply]; exact (hL.2 k _ ih).mono (Nat.le_succ k)

-- `(c A) B = c (A B)` for operators.
theorem smul_mul_operator (c : ℝ) (A B : E →L[ℝ] E) : (c • A) * B = c • (A * B) := by
  ext g : 1
  simp only [mul_apply_eq_comp, smul_apply]

-- `A (c B) = c (A B)` for operators.
theorem mul_smul_operator (c : ℝ) (A B : E →L[ℝ] E) : A * (c • B) = c • (A * B) := by
  ext g : 1
  simp only [mul_apply_eq_comp, smul_apply, map_smul]

-- `(t L)ⁿ = tⁿ Lⁿ` for operators.
theorem smul_pow_operator (t : ℝ) (L : E →L[ℝ] E) (n : ℕ) : (t • L) ^ n = t ^ n • L ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, smul_mul_operator, mul_smul_operator, smul_smul]

-- The exponential series split after its term of order `k`.
theorem exp_smul_eq_sum_add (L : E →L[ℝ] E) (t : ℝ) (k : ℕ) :
    ∃ R : E →L[ℝ] E, NormedSpace.exp (t • L) =
      ∑ n ∈ Finset.range (k + 1), ((n ! : ℝ)⁻¹ * t ^ n) • L ^ n +
        (t ^ (k + 1)) • (L ^ (k + 1) * R) := by
  set y := t • L
  have hsum := NormedSpace.expSeries_summable' (𝕂 := ℝ) y
  have hb : Summable fun i : ℕ => (((i + (k + 1))! : ℝ)⁻¹) • y ^ i := by
    refine Summable.of_norm_bounded (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) y) fun i => ?_
    rw [norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right i _))
  refine ⟨∑' i : ℕ, (((i + (k + 1))! : ℝ)⁻¹) • y ^ i, ?_⟩
  rw [NormedSpace.exp_eq_tsum ℝ]
  beta_reduce
  rw [← hsum.sum_add_tsum_nat_add (k + 1)]
  congr 1
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_pow_operator, smul_smul]
  · have : ∀ i : ℕ, (((i + (k + 1))! : ℝ)⁻¹) • y ^ (i + (k + 1)) =
        y ^ (k + 1) * ((((i + (k + 1))! : ℝ)⁻¹) • y ^ i) := fun i => by
      rw [mul_smul_operator, pow_add, (Commute.pow_pow_self y i (k + 1)).eq]
    rw [tsum_congr this, hb.tsum_mul_left, smul_pow_operator, smul_mul_operator]

-- The flow of `L` preserves `C^k`.
theorem GainsDerivative.linearFlow {L : E →L[ℝ] E} (hL : GainsDerivative L) {k : ℕ} {f : E}
    (hf : HasContDiffRep k f) (t : ℝ) : HasContDiffRep k (linearFlow L t f) := by
  obtain ⟨R, hR⟩ := exp_smul_eq_sum_add L t k
  have h1 : TeamGame.linearFlow L t f = NormedSpace.exp (t • L) f := rfl
  have h2 : NormedSpace.exp (t • L) f =
      (∑ n ∈ Finset.range (k + 1), ((n ! : ℝ)⁻¹ * t ^ n) • (L ^ n) f) +
        (t ^ (k + 1)) • (L ^ (k + 1)) (R f) := by
    rw [hR, add_apply, sum_apply]
    rfl
  rw [h1, h2]
  refine (HasContDiffRep.sum _ fun n _ => (hL.pow hf n).smul _).add ?_
  exact (hL.pow_succ k _).smul _

-- **Regularity of the solution.** If `f₀ ∈ L^p[0, 1]` has a representative that is `C^k` on
-- `[0, 1]`, so does the solution of the constrained adaptive dynamics at every time.
theorem hasContDiffRep_adaptiveSolution {k : ℕ} {f₀ : E} (hf : HasContDiffRep k f₀) (t : ℝ) :
    HasContDiffRep k (adaptiveSolution f₀ t) := by
  unfold adaptiveSolution
  split_ifs
  · exact gainsDerivative_projectedGradient.linearFlow hf t
  · exact gainsDerivative_gradient.linearFlow hf t
  · exact gainsDerivative_projectedGradient.linearFlow
      (gainsDerivative_gradient.linearFlow hf _) _
  · exact gainsDerivative_gradient.linearFlow hf t

end Domains.Biology.Ecology.TeamGame
