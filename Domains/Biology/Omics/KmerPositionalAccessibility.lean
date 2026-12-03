/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact
import MathlibExt.Probability.Statistics.GLM.Canonical

/-!
# Poisson log-linear k-mer positional model of chromatin accessibility

At each observed base, the Poisson mean is the exponential of the sum of nearby k-mer effects
minus a global offset. The fitting objective penalizes the effects with an ℓ₁ term.

## Conventions

* A genome is a sequence on `ℤ` with four possible bases. Its extension past the observed
  positions supplies k-mers at the ends without imposing a padding rule. The finite set `observed`
  specifies which bases contribute counts, since the source uses both the interval `[0,N]` and a
  count vector of length `N`. The model takes natural counts without imposing truncation.
* A length index `k : Fin K` represents length `k.val + 1`. A word records its bases from its start.
* The source sums over k-mer starts `i + j` for `-M ≤ j ≤ M - 1` and uses effect column `-j`.
  We index columns in increasing order of the physical offset `d = -j`, from `1 - M` to `M`.
* If the counts are independent Poisson given the genome and parameters, the unpenalized sum is
  their joint log-likelihood up to the count-only log-factorial terms. The penalty applies only
  to the positional effects.
* Step 3 of the source forms the total count-minus-rate residual with a plus sign. The derivative
  in the global offset is its negative, since the predictor subtracts that offset. Step 5
  subtracts the Step 3 quantity in the offset update.
* The results do not assert convergence of any fitting algorithm.

## Main definitions

* `logRate` is the linear predictor, and `rate` is its exponential.
* `logLikelihood` is the Poisson log-likelihood up to count-only terms.
* `penalizedLogLikelihood` subtracts the ℓ₁ penalty.

## Main results

* `log_rate` gives the linear formula for the log of the rate.
* `concaveOn_penalizedLogLikelihood` and `isMaxOn_of_isLocalMax` give concavity and show that
  any local maximizer is global.
* `exists_isMaxOn_penalizedLogLikelihood` gives a maximizer when the penalty weight is positive
  and some observed count is positive. Existence can fail without these hypotheses, for example
  when the observed set is nonempty and all counts are zero.
* `hasDerivAt_logLikelihood_effect` and `hasDerivAt_logLikelihood_offset` give the partial
  derivatives of the unpenalized log-likelihood.

## References

* T. Hashimoto, R. I. Sherwood, D. D. Kang et al., "A synergistic DNA logic predicts genome-wide
  chromatin accessibility", Genome Research 26 (2016), 1430–1440,
  <https://doi.org/10.1101/gr.199778.115>, Methods, "Model setup" and "Naive inference algorithm".
-/

@[expose] public section

namespace Domains.Biology.Omics.KmerPositionalAccessibility

open scoped BigOperators
open MathlibExt.Probability.Statistics

/-- A coefficient index consists of a length index `k`, a word of length `k.val + 1`, and a column
of the positional effect matrix. -/
abbrev Coordinate (K M : ℕ) := (Σ k : Fin K, Fin (k.val + 1) → Fin 4) × Fin (2 * M)

/-- The positional effects and the global offset, with their usual real vector space structure. -/
abbrev Parameters (K M : ℕ) := (Coordinate K M → ℝ) × ℝ

/-- The effect column `d` is a signed displacement from the k-mer start to the observed base,
with displacements running from `1 - M` to `M`. -/
def offset {M : ℕ} (d : Fin (2 * M)) : ℤ := (d.val : ℤ) + 1 - (M : ℤ)

/-- The word of length `k` starting at base `i`. -/
def wordAt (genome : ℤ → Fin 4) (k : ℕ) (i : ℤ) : Fin k → Fin 4 :=
  fun a => genome (i + (a.val : ℤ))

variable {K M : ℕ}

/-- The log-rate predictor at `i` is the sum of the effects of words starting at `i - offset d`
in columns `d`, for all lengths and columns, less the global offset. -/
noncomputable def logRate (genome : ℤ → Fin 4) (i : ℤ) : Parameters K M →ₗ[ℝ] ℝ where
  toFun p := (∑ k : Fin K, ∑ d : Fin (2 * M),
    p.1 (⟨k, wordAt genome (k.val + 1) (i - offset d)⟩, d)) - p.2
  map_add' p q := by
    simp [Finset.sum_add_distrib, add_sub_add_comm]
  map_smul' a p := by
    simp [smul_eq_mul, mul_sub, Finset.mul_sum]

/-- The Poisson mean at base `i` is the exponential of the log-rate predictor. -/
noncomputable def rate (genome : ℤ → Fin 4) (p : Parameters K M) (i : ℤ) : ℝ :=
  Real.exp (logRate genome i p)

/-- The log of the Poisson mean equals the log-rate predictor, a linear map of the effects and
of the global offset taken together. -/
theorem log_rate (genome : ℤ → Fin 4) (p : Parameters K M) (i : ℤ) :
    Real.log (rate genome p i) = logRate genome i p :=
  Real.log_exp _

/-- The sum of `counts i * log λᵢ - λᵢ` over the observed bases. If the counts are independent
Poisson given the genome and parameters, this is their joint log-likelihood up to constants. -/
noncomputable def logLikelihood (genome : ℤ → Fin 4) (observed : Finset ℤ)
    (counts : ℤ → ℕ) (p : Parameters K M) : ℝ :=
  ∑ i ∈ observed, ((counts i : ℝ) * logRate genome i p - rate genome p i)

/-- The Poisson log-likelihood up to count-only terms, minus `η` times the sum of the absolute
values of the effects. The global offset is not penalized. -/
noncomputable def penalizedLogLikelihood (genome : ℤ → Fin 4) (observed : Finset ℤ)
    (counts : ℤ → ℕ) (η : ℝ) (p : Parameters K M) : ℝ :=
  logLikelihood genome observed counts p - η * ∑ a : Coordinate K M, |p.1 a|

variable {genome : ℤ → Fin 4} {observed : Finset ℤ} {counts : ℤ → ℕ} {η : ℝ}

private def flatten (K M : ℕ) : Parameters K M ≃ₗ[ℝ] (Option (Coordinate K M) → ℝ) :=
  (LinearEquiv.prodComm ℝ _ _).trans (LinearEquiv.piOptionEquivProd ℝ
    (M := fun _ : Option (Coordinate K M) => ℝ)).symm

-- In the predictor's matrix, `some a` selects the word-match indicator and `none` gives `-1`.
private noncomputable def design (genome : ℤ → Fin 4) (observed : Finset ℤ) :
    Matrix observed (Option (Coordinate K M)) ℝ :=
  LinearMap.toMatrix' (LinearMap.pi fun i : observed =>
    (logRate genome i).comp (flatten K M).symm.toLinearMap)

private theorem design_mulVec (p : Parameters K M) :
    (design genome observed).mulVec (flatten K M p) = fun i : observed => logRate genome i p := by
  rw [design, LinearMap.toMatrix'_mulVec]
  funext i
  simp

private theorem predictor_design (p : Parameters K M) (i : observed) :
    GLM.glmPredictor (design genome observed) 0 (flatten K M p) i = logRate genome i p := by
  rw [GLM.glmPredictor_apply, Pi.zero_apply, add_zero, design_mulVec]

private theorem logLikelihood_eq_poissonLogLikKernel (p : Parameters K M) :
    logLikelihood genome observed counts p =
      GLM.poissonLogLikKernel (design genome observed) 0
        (fun i => (counts i : ℝ)) (flatten K M p) := by
  rw [GLM.poissonLogLikKernel_eq_sum]
  simp only [predictor_design, logLikelihood, rate]
  exact (Finset.sum_coe_sort observed
    (fun i => (counts i : ℝ) * logRate genome i p - Real.exp (logRate genome i p))).symm

/-- With nonnegative penalty weight, the objective is concave on the full parameter space. -/
theorem concaveOn_penalizedLogLikelihood (hη : 0 ≤ η) :
    ConcaveOn ℝ Set.univ
      (penalizedLogLikelihood (K := K) (M := M) genome observed counts η) := by
  have hlik : ConcaveOn ℝ Set.univ
      (logLikelihood (K := K) (M := M) genome observed counts) := by
    have h := (GLM.concaveOn_poissonLogLikKernel (design genome observed) 0
      (fun i => (counts i : ℝ))).comp_linearMap (flatten K M).toLinearMap
    simpa only [Set.preimage_univ, Function.comp_def, LinearEquiv.coe_coe,
      ← logLikelihood_eq_poissonLogLikKernel] using h
  have hpen : ConvexOn ℝ Set.univ
      (fun p : Parameters K M => ∑ c : Coordinate K M, |p.1 c|) := by
    refine ⟨convex_univ, fun p hp q hq a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    let coord : Parameters K M →ₗ[ℝ] ℝ :=
      (LinearMap.proj c).comp (LinearMap.fst ℝ _ ℝ)
    have hnorm := (convexOn_norm (E := ℝ) convex_univ).comp_linearMap coord
    simpa only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.proj_apply, Real.norm_eq_abs,
      smul_eq_mul, Set.preimage_univ, Function.comp_def, coord] using hnorm.2 hp hq ha hb hab
  exact hlik.sub (hpen.smul hη)

/-- With nonnegative penalty weight, a local maximizer of the objective is a global maximizer. -/
theorem isMaxOn_of_isLocalMax (hη : 0 ≤ η) {p : Parameters K M}
    (hp : IsLocalMax (penalizedLogLikelihood genome observed counts η) p) :
    IsMaxOn (penalizedLogLikelihood genome observed counts η) Set.univ p :=
  isMaxOn_univ_iff.2
    (IsMaxOn.of_isLocalMax_of_convex_univ hp (concaveOn_penalizedLogLikelihood hη))

private theorem poissonTerm_add_mul_abs_le (c x a : ℝ) (ha : a ≤ 1) (hc : a ≤ c) :
    c * x - Real.exp x + a * |x| ≤ (c + 1) ^ 2 := by
  obtain hx | hx := le_total 0 x
  · rw [abs_of_nonneg hx]
    nlinarith only [Real.quadratic_le_exp_of_nonneg hx, mul_le_mul_of_nonneg_right ha hx,
      sq_nonneg (x - (c + 1)), sq_nonneg (c + 1), hx]
  · rw [abs_of_nonpos hx]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) hx,
      (Real.exp_pos x).le, sq_nonneg (c + 1)]

private theorem continuous_logRate (i : ℤ) :
    Continuous (logRate (K := K) (M := M) genome i) := by
  change Continuous fun p : Parameters K M => (∑ k : Fin K, ∑ d : Fin (2 * M),
    p.1 (⟨k, wordAt genome (k.val + 1) (i - offset d)⟩, d)) - p.2
  have h (a : Coordinate K M) : Continuous (fun p : Parameters K M => p.1 a) :=
    (continuous_apply a).comp continuous_fst
  exact (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    h _).sub continuous_snd

private theorem continuous_penalizedLogLikelihood :
    Continuous (penalizedLogLikelihood (K := K) (M := M) genome observed counts η) := by
  unfold penalizedLogLikelihood logLikelihood rate
  refine (continuous_finsetSum _ fun i _ => ?_).sub
    (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp continuous_fst).abs))
  exact (continuous_const.mul (continuous_logRate i)).sub
    (Real.continuous_exp.comp (continuous_logRate i))

private theorem logLikelihood_add_abs_logRate_le (p : Parameters K M) {i : ℤ}
    (hi : i ∈ observed) (hci : 0 < counts i) :
    logLikelihood genome observed counts p + |logRate genome i p| ≤
      ∑ j ∈ observed, ((counts j : ℝ) + 1) ^ 2 := by
  have hsum : (∑ j ∈ observed, if j = i then |logRate genome j p| else 0) =
      |logRate genome i p| := by simp [hi]
  rw [← hsum, logLikelihood, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hji : j = i
  · subst j
    have h : (1 : ℝ) ≤ counts i := by exact_mod_cast Nat.succ_le_of_lt hci
    simpa [rate] using poissonTerm_add_mul_abs_le (counts i) (logRate genome i p) 1 le_rfl h
  · simpa [hji, rate] using
      poissonTerm_add_mul_abs_le (counts j) (logRate genome j p) 0 zero_le_one (Nat.cast_nonneg _)

/-- With a positive penalty weight and a positive count at some observed base, the objective
attains a global maximum. -/
theorem exists_isMaxOn_penalizedLogLikelihood (hη : 0 < η)
    (hc : ∃ i ∈ observed, 0 < counts i) :
    ∃ p : Parameters K M,
      IsMaxOn (penalizedLogLikelihood genome observed counts η) Set.univ p := by
  obtain ⟨i, hi, hci⟩ := hc
  let f : Parameters K M → ℝ := penalizedLogLikelihood genome observed counts η
  -- A maximum on the superlevel set at zero is also a maximum on the entire space.
  let S : Set (Parameters K M) := {p | f 0 ≤ f p}
  let C : ℝ := (∑ j ∈ observed, ((counts j : ℝ) + 1) ^ 2) - f 0
  let R : ℝ := C / η
  let D : ℝ := (∑ _k : Fin K, ∑ _d : Fin (2 * M), R) + C
  have hcont : Continuous f := continuous_penalizedLogLikelihood
  have hclosed : IsClosed S := isClosed_le continuous_const hcont
  have hbox : IsCompact
      (Set.univ.pi (fun _ : Coordinate K M => Set.Icc (-R) R) ×ˢ Set.Icc (-D) D) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hS : IsCompact S := hbox.of_isClosed_subset hclosed fun p hp => by
    have hp' : f 0 ≤ f p := hp
    have htotal : η * (∑ a : Coordinate K M, |p.1 a|) + |logRate genome i p| ≤ C := by
      have h := logLikelihood_add_abs_logRate_le (genome := genome) p hi hci
      change f 0 ≤ logLikelihood genome observed counts p - η * ∑ a : Coordinate K M, |p.1 a|
        at hp'
      dsimp only [C]
      linarith only [hp', h]
    have hpen : (∑ a : Coordinate K M, |p.1 a|) ≤ R := by
      apply (le_div_iff₀ hη).2
      linarith only [htotal, abs_nonneg (logRate genome i p)]
    have hlog : |logRate genome i p| ≤ C := by
      have hnonneg : 0 ≤ ∑ a : Coordinate K M, |p.1 a| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith only [htotal, mul_nonneg hη.le hnonneg]
    have hcoef (a : Coordinate K M) : |p.1 a| ≤ R :=
      (Finset.single_le_sum (fun b _ => abs_nonneg (p.1 b)) (Finset.mem_univ a)).trans hpen
    refine ⟨fun a _ => abs_le.1 (hcoef a), abs_le.1 ?_⟩
    let term (k : Fin K) (d : Fin (2 * M)) :=
      p.1 (⟨k, wordAt genome (k.val + 1) (i - offset d)⟩, d)
    have hsum : |∑ k, ∑ d, term k d| ≤ ∑ _k : Fin K, ∑ _d : Fin (2 * M), R :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun d _ => hcoef _
    have heq : p.2 = (∑ k, ∑ d, term k d) - logRate genome i p := by
      change p.2 = _ - (_ - p.2)
      rw [sub_sub_cancel]
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add hsum hlog)
  have hzero : (0 : Parameters K M) ∈ S := by
    change f 0 ≤ f 0
    exact le_rfl
  obtain ⟨p, hp, hpmax⟩ := hS.exists_isMaxOn ⟨0, hzero⟩ hcont.continuousOn
  refine ⟨p, isMaxOn_univ_iff.2 fun q => ?_⟩
  by_cases hq : q ∈ S
  · exact hpmax hq
  · exact (le_of_lt (lt_of_not_ge hq)).trans (hpmax hzero)

private theorem hasDerivAt_logLikelihood_line (p v : Parameters K M) :
    HasDerivAt (fun t : ℝ => logLikelihood genome observed counts (p + t • v))
      (∑ i ∈ observed, ((counts i : ℝ) - rate genome p i) * logRate genome i v) 0 := by
  have h := Real.hasDerivAt_line_of_hasFDerivAt
    (GLM.hasFDerivAt_poissonLogLikKernel (design genome observed) 0
      (fun i => (counts i : ℝ)) (flatten K M p)) (flatten K M v)
  have hr : (fun i : observed => (counts i : ℝ)) -
      Real.exp ∘ GLM.glmPredictor (design genome observed) 0 (flatten K M p) =
        fun i : observed => (counts i : ℝ) - rate genome p i := by
    funext i
    simp only [Pi.sub_apply, Function.comp_apply, predictor_design, rate]
  rw [Matrix.dotProduct_transpose_mulVec, design_mulVec, hr, dotProduct] at h
  rw [Finset.sum_coe_sort observed
    (fun i => ((counts i : ℝ) - rate genome p i) * logRate genome i v)] at h
  simpa only [← map_smul, ← map_add, ← logLikelihood_eq_poissonLogLikKernel] using h

private theorem logRate_effect (genome : ℤ → Fin 4) (i : ℤ) (k : Fin K)
    (s : Fin (k.val + 1) → Fin 4) (d : Fin (2 * M)) :
    logRate (K := K) (M := M) genome i (Pi.single (⟨k, s⟩, d) 1, 0) =
      if wordAt genome (k.val + 1) (i - offset d) = s then 1 else 0 := by
  let v : Coordinate K M → ℝ := Pi.single (⟨k, s⟩, d) 1
  change (∑ l : Fin K, ∑ e : Fin (2 * M),
    v (⟨l, wordAt genome (l.val + 1) (i - offset e)⟩, e)) - 0 = _
  rw [sub_zero, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single d]
    · simp [v, Pi.single_apply]
    · intro e _ he
      simp [v, he]
    · simp
  · intro l _ hl
    simp [v, hl]
  · simp

/-- The partial derivative in effect `(k, s, d)` sums the count-minus-rate residuals at observed
bases `i` where `s` starts at `i - offset d`. -/
theorem hasDerivAt_logLikelihood_effect (p : Parameters K M) (k : Fin K)
    (s : Fin (k.val + 1) → Fin 4) (d : Fin (2 * M)) :
    HasDerivAt (fun t : ℝ =>
      logLikelihood genome observed counts (p + t • (Pi.single (⟨k, s⟩, d) 1, 0)))
      (∑ i ∈ observed with wordAt genome (k.val + 1) (i - offset d) = s,
        ((counts i : ℝ) - rate genome p i)) 0 := by
  convert hasDerivAt_logLikelihood_line (genome := genome) (observed := observed)
    (counts := counts) p (Pi.single (⟨k, s⟩, d) 1, 0) using 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logRate_effect]
  split_ifs <;> simp

/-- The partial derivative in the global offset is minus the total count-minus-rate residual. -/
theorem hasDerivAt_logLikelihood_offset (p : Parameters K M) :
    HasDerivAt (fun t : ℝ => logLikelihood genome observed counts (p + t • (0, 1)))
      (-(∑ i ∈ observed, ((counts i : ℝ) - rate genome p i))) 0 := by
  have h (i : ℤ) : logRate (K := K) (M := M) genome i (0, 1) = -1 := by
    change (∑ _k : Fin K, ∑ _d : Fin (2 * M), (0 : ℝ)) - 1 = -1
    simp
  simpa only [h, mul_neg, mul_one, Finset.sum_neg_distrib] using
    hasDerivAt_logLikelihood_line (genome := genome) (observed := observed)
      (counts := counts) p (0, 1)

end Domains.Biology.Omics.KmerPositionalAccessibility
