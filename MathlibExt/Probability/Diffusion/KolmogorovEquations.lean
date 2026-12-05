/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

/-!
# Kolmogorov equations on `ℝⁿ`: integration by parts and a maximum principle

For the diffusion `dX = b(X) dt + √(2D) dW` on `ℝⁿ` (here `Fin n → ℝ`), the Fokker–Planck
operator `fokkerPlanckOp D b p = -div (b p - D ∇p)` is the formal adjoint of the generator
`L ψ = D Δψ + ⟨b, ∇ψ⟩`: for a test function `ψ` of class `C²` with compact support,

`∫ ψ · fokkerPlanckOp D b p = ∫ (D Δψ + ⟨b, ∇ψ⟩) p`

(`integral_mul_fokkerPlanckOp`). It follows from the integration by parts formula
`∫ f ∂ᵢg = -∫ ∂ᵢf g` for `C¹` functions `f, g`, `f` compactly supported
(`integral_mul_pderiv_eq_neg`). To pass from compactly supported test functions to bounded ones,
`exists_cutoff` gives cutoffs `φ_R` with `0 ≤ φ_R ≤ 1`, `φ_R = 1` on the ball of radius `R`,
`|∂ᵢφ_R| ≤ C / R` and `|∂ᵢ∂ᵢφ_R| ≤ C / R²`, with `C` depending only on `n`.

For the backward equation `-∂ₜv - Δv + ⟨b, ∇v⟩ = 0` with bounded drift `b`, a subsolution that is
bounded above on `ℝⁿ × [t₀, T]` and `≤ 0` at the final time `T` is `≤ 0`
(`le_zero_of_backwardKolmogorov`), by comparison with the barrier `ε e^{λ(T - t)} (1 + ∑ᵢ xᵢ²)`.
Norms on `Fin n → ℝ` are the sup norm `‖x‖ = maxᵢ |xᵢ|`.

## Main results

* `pderiv_mul`, `pderiv_pderiv_mul`: the product rule for partial derivatives at a point where
  both factors are differentiable, and `∂ᵢ∂ᵢ(φ U) = (∂ᵢ∂ᵢφ) U + 2 ∂ᵢφ ∂ᵢU + φ ∂ᵢ∂ᵢU` for `C²`
  functions `φ, U`.
* `integral_mul_pderiv_eq_neg`: `∫ f ∂ᵢg = -∫ ∂ᵢf g` for `C¹` functions, `f` compactly supported.
* `integral_mul_fokkerPlanckOp`: the weak form of the Fokker–Planck operator against a `C²`
  test function with compact support, for `p` of class `C²` and `b` of class `C¹`.
* `exists_cutoff`: smooth cutoffs with derivative bounds `C / R` and `C / R²`.
* `pderiv_pderiv_nonpos_of_isLocalMax`: at a local maximum of a function of class `C²` at that
  point, every first partial derivative vanishes and every pure second partial derivative is
  `≤ 0`.
* `le_zero_of_backwardKolmogorov`: the maximum principle on `ℝⁿ × [t₀, T]` for subsolutions of
  `-∂ₜv - Δv + ⟨b, ∇v⟩ ≤ 0` that are bounded above, with `b` bounded, `C²` in space and
  differentiable in time for `t₀ ≤ t < T`, and `≤ 0` at `t = T`.

## References

* P. Cardaliaguet, *Notes on Mean Field Games (from P.-L. Lions' lectures at Collège de France)*,
  version of 27 September 2013, §3.1, Definition 3.2 (weak solutions of the Fokker–Planck
  equation, tested against `∂ₜφ + Δφ + ⟨Dφ, b⟩`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MathlibExt.Probability.FokkerPlanck

variable {n : ℕ}

/-- **Product rule for partial derivatives.** If `f` and `g` are differentiable at `x`, then
`∂ᵢ(f g)(x) = ∂ᵢf(x) g(x) + f(x) ∂ᵢg(x)`.

Source: derived here from Mathlib's product rule `fderiv_mul`. -/
theorem pderiv_mul {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [pderiv, h.fderiv]
  simp only [pderiv, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

-- Linearity of partial derivatives.
theorem pderiv_sub {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [pderiv, h.fderiv]
  simp only [pderiv, FunLike.coe_sub, Pi.sub_apply]

-- Linearity of partial derivatives.
theorem pderiv_add {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [pderiv, h.fderiv]
  simp only [pderiv, FunLike.coe_add, Pi.add_apply]

-- Partial derivatives commute with multiplication by a constant.
theorem pderiv_const_mul {g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g x) (c : ℝ) (i : Fin n) :
    pderiv i (fun y => c * g y) x = c * pderiv i g x := by
  have h : HasFDerivAt (fun y => c * g y) (c • fderiv ℝ g x) x := hg.hasFDerivAt.const_mul c
  rw [pderiv, h.fderiv]
  simp [pderiv]

-- A partial derivative of a `C^(k+1)` function is `C^k`.
theorem contDiff_pderiv {f : (Fin n → ℝ) → ℝ} {k : ℕ} (hf : ContDiff ℝ (k + 1) f)
    (i : Fin n) : ContDiff ℝ k (fun y => pderiv i f y) := by
  have h := hf.fderiv_right (m := k) (by norm_cast)
  exact h.clm_apply contDiff_const

-- A partial derivative of a compactly supported function is compactly supported.
theorem hasCompactSupport_pderiv {f : (Fin n → ℝ) → ℝ} (hf : HasCompactSupport f)
    (i : Fin n) : HasCompactSupport (fun y => pderiv i f y) := by
  have h := hf.fderiv (𝕜 := ℝ)
  exact h.mono' (fun y hy => by
    by_contra hy'
    exact hy (by simp [pderiv, image_eq_zero_of_notMem_tsupport hy']))

-- A pure second partial derivative as a value of the second derivative.
theorem pderiv_pderiv_eq_fderiv_fderiv {f : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f z) (i : Fin n) :
    pderiv i (fun y => pderiv i f y) z =
      fderiv ℝ (fderiv ℝ f) z (Pi.single i 1) (Pi.single i 1) := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  simp only [pderiv]
  rw [fderiv_clm_apply hd2 (differentiableAt_const _)]
  simp

/-- **Second-order Leibniz rule.** If `φ` and `U` are `C²`, then
`∂ᵢ∂ᵢ(φ U) = (∂ᵢ∂ᵢφ) U + 2 ∂ᵢφ ∂ᵢU + φ ∂ᵢ∂ᵢU`.

Source: derived here from the product rule `pderiv_mul`. -/
theorem pderiv_pderiv_mul {φ U : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (hU : ContDiff ℝ 2 U)
    (i : Fin n) (x : Fin n → ℝ) :
    pderiv i (fun y => pderiv i (fun z => φ z * U z) y) x =
      pderiv i (fun y => pderiv i φ y) x * U x + 2 * (pderiv i φ x * pderiv i U x) +
        φ x * pderiv i (fun y => pderiv i U y) x := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hφ' : Differentiable ℝ fun y => pderiv i φ y :=
    (contDiff_pderiv (k := 1) hφ i).differentiable (by norm_num)
  have hU' : Differentiable ℝ fun y => pderiv i U y :=
    (contDiff_pderiv (k := 1) hU i).differentiable (by norm_num)
  have e : (fun y => pderiv i (fun z => φ z * U z) y) =
      fun y => pderiv i φ y * U y + φ y * pderiv i U y :=
    funext fun y => pderiv_mul (hφd y) (hUd y) i
  rw [e, pderiv_add (f := fun y => pderiv i φ y * U y) (g := fun y => φ y * pderiv i U y)
    ((hφ' x).mul (hUd x)) ((hφd x).mul (hU' x)), pderiv_mul (hφ' x) (hUd x),
    pderiv_mul (hφd x) (hU' x)]
  ring

/-- **Integration by parts on `ℝⁿ`.** If `f` and `g` are `C¹` and `f` has compact support, then
`∫ f ∂ᵢg = -∫ ∂ᵢf g`.

Source: Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, in the direction of
the `i`-th coordinate; the integrability it needs follows from the compact support. -/
theorem integral_mul_pderiv_eq_neg {f g : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hfc : HasCompactSupport f) (i : Fin n) :
    ∫ x, f x * pderiv i g x = -∫ x, pderiv i f x * g x := by
  have hf' : Continuous fun y => pderiv i f y := (contDiff_pderiv (k := 0) hf i).continuous
  have hg' : Continuous fun y => pderiv i g y := (contDiff_pderiv (k := 0) hg i).continuous
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)
  · exact (hf'.mul hg.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_pderiv hfc i).mul_right)
  · exact (hf.continuous.mul hg').integrable_of_hasCompactSupport hfc.mul_right
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right

/-- **Weak form of the Fokker–Planck operator.** For a test function `ψ` of class `C²` with
compact support, a density `p` of class `C²` and a drift `b` of class `C¹`,
`∫ ψ · fokkerPlanckOp D b p = ∫ (D Δψ + ⟨b, ∇ψ⟩) p`, where `Δψ = div ∇ψ`: the Fokker–Planck
operator is the formal adjoint of the generator `D Δ + ⟨b, ∇⟩` of `dX = b dt + √(2D) dW`.

Source: derived here by integrating by parts twice (`integral_mul_pderiv_eq_neg`); compare the
weak formulation of the Fokker–Planck equation in Cardaliaguet, *Notes on Mean Field Games*
(2013), Definition 3.2. -/
theorem integral_mul_fokkerPlanckOp {ψ p : (Fin n → ℝ) → ℝ} {b : (Fin n → ℝ) → Fin n → ℝ}
    (D : ℝ) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hp : ContDiff ℝ 2 p)
    (hb : ContDiff ℝ 1 b) :
    ∫ x, ψ x * fokkerPlanckOp D b p x =
      ∫ x, (D * divergence (grad ψ) x + ∑ i, b x i * pderiv i ψ x) * p x := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by norm_num)
  have hbi : ∀ i, ContDiff ℝ 1 fun y => b y i := fun i => contDiff_pi.1 hb i
  have hdψ : ∀ i, ContDiff ℝ 1 fun y => pderiv i ψ y := fun i => contDiff_pderiv (k := 1) hψ i
  have hdp : ∀ i, ContDiff ℝ 1 fun y => pderiv i p y := fun i => contDiff_pderiv (k := 1) hp i
  have hJ : ∀ i, ContDiff ℝ 1 fun y => flux D b p y i := fun i => by
    simp only [flux]
    exact ((hbi i).mul hp1).sub (contDiff_const.mul (hdp i))
  have hcψ : ∀ i, HasCompactSupport fun y => pderiv i ψ y := hasCompactSupport_pderiv hψc
  have hcont : ∀ i, Continuous fun y => pderiv i (fun z => pderiv i ψ z) y := fun i =>
    (contDiff_pderiv (k := 0) (hdψ i) i).continuous
  -- the integrands, all continuous with compact support
  have i1 : ∀ i, Integrable fun x => ψ x * pderiv i (fun y => flux D b p y i) x := fun i =>
    (hψ.continuous.mul
      (contDiff_pderiv (k := 0) (hJ i) i).continuous).integrable_of_hasCompactSupport
        hψc.mul_right
  have i2 : ∀ i, Integrable fun x => pderiv i ψ x * (b x i * p x) := fun i =>
    ((hdψ i).continuous.mul ((hbi i).continuous.mul hp.continuous)).integrable_of_hasCompactSupport
      (hcψ i).mul_right
  have i3 : ∀ i, Integrable fun x => pderiv i ψ x * pderiv i p x := fun i =>
    ((hdψ i).continuous.mul (hdp i).continuous).integrable_of_hasCompactSupport (hcψ i).mul_right
  have i4 : ∀ i, Integrable fun x => pderiv i (fun z => pderiv i ψ z) x * p x := fun i =>
    ((hcont i).mul hp.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv (hcψ i) i).mul_right
  have i5 : ∀ i, Integrable fun x => b x i * pderiv i ψ x * p x := fun i => by
    have := i2 i
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hL : ∫ x, ψ x * fokkerPlanckOp D b p x =
      ∑ i, ((∫ x, pderiv i ψ x * (b x i * p x)) - D * ∫ x, pderiv i ψ x * pderiv i p x) := by
    have e1 : (fun x => ψ x * fokkerPlanckOp D b p x) =
        fun x => ∑ i, -(ψ x * pderiv i (fun y => flux D b p y i) x) := by
      funext x
      simp only [fokkerPlanckOp, divergence, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
    rw [e1, integral_finsetSum (f := fun i x => -(ψ x * pderiv i (fun y => flux D b p y i) x)) _
      fun i _ => (i1 i).neg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_neg, integral_mul_pderiv_eq_neg hψ1 (hJ i) hψc i, neg_neg]
    have hsplit : (fun x => pderiv i ψ x * flux D b p x i) =
        fun x => pderiv i ψ x * (b x i * p x) - D * (pderiv i ψ x * pderiv i p x) := by
      funext x
      simp only [flux]
      ring
    rw [hsplit, integral_sub (i2 i) ((i3 i).const_mul D), integral_const_mul]
  have hR : ∫ x, (D * divergence (grad ψ) x + ∑ i, b x i * pderiv i ψ x) * p x =
      ∑ i, (D * (∫ x, pderiv i (fun z => pderiv i ψ z) x * p x) +
        ∫ x, b x i * pderiv i ψ x * p x) := by
    have e2 : (fun x => (D * divergence (grad ψ) x + ∑ i, b x i * pderiv i ψ x) * p x) =
        fun x => ∑ i, (D * (pderiv i (fun z => pderiv i ψ z) x * p x) +
          b x i * pderiv i ψ x * p x) := by
      funext x
      simp only [divergence, grad, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e2, integral_finsetSum (f := fun i x => D * (pderiv i (fun z => pderiv i ψ z) x * p x) +
      b x i * pderiv i ψ x * p x) _ fun i _ => ((i4 i).const_mul D).add (i5 i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add ((i4 i).const_mul D) (i5 i), integral_const_mul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_pderiv_eq_neg (hdψ i) hp1 (hcψ i) i]
  have : ∫ x, pderiv i ψ x * (b x i * p x) = ∫ x, b x i * pderiv i ψ x * p x := by
    congr 1
    funext x
    ring
  linear_combination this

/-- Scaling the variable scales a partial derivative: `∂ᵢ (g(R⁻¹ ·))(x) = R⁻¹ ∂ᵢg(R⁻¹ x)`. -/
private theorem pderiv_comp_smul {g : (Fin n → ℝ) → ℝ} (hg : Differentiable ℝ g) (c : ℝ)
    (i : Fin n) (x : Fin n → ℝ) :
    pderiv i (fun y => g (c • y)) x = c * pderiv i g (c • x) := by
  have h : HasFDerivAt (fun y => g (c • y)) ((fderiv ℝ g (c • x)).comp
      (c • ContinuousLinearMap.id ℝ (Fin n → ℝ))) x :=
    (hg (c • x)).hasFDerivAt.comp x ((ContinuousLinearMap.id ℝ _).hasFDerivAt.const_smul c)
  rw [pderiv, h.fderiv]
  simp [pderiv]

/-- **Smooth cutoffs on `ℝⁿ`.** There is `C ≥ 0`, depending only on `n`, such that for every
`R > 0` some `φ : ℝⁿ → ℝ` of class `C²` with compact support satisfies `0 ≤ φ ≤ 1`, `φ(x) = 1`
for `‖x‖ ≤ R`, and `|∂ᵢφ| ≤ C / R`, `|∂ᵢ∂ᵢφ| ≤ C / R²` everywhere. Here `‖x‖ = maxᵢ |xᵢ|`.

Source: derived here, as `φ(x) = β(x / R)` for a fixed smooth bump function `β`. -/
theorem exists_cutoff (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
    ∃ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, ‖x‖ ≤ R → φ x = 1) ∧
      ∀ i x, |pderiv i φ x| ≤ C / R ∧ |pderiv i (fun y => pderiv i φ y) x| ≤ C / R ^ 2 := by
  let β : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ 3 β := β.contDiff
  have hβc : HasCompactSupport β := β.hasCompactSupport
  have h1 : ∀ i, ∃ c, 0 ≤ c ∧ ∀ y, |pderiv i β y| ≤ c := fun i => by
    obtain ⟨c, hc⟩ := (contDiff_pderiv (k := 2) hβ i).continuous.bounded_above_of_compact_support
      (hasCompactSupport_pderiv hβc i)
    exact ⟨max c 0, le_max_right _ _, fun y => (hc y).trans (le_max_left _ _)⟩
  have h2 : ∀ i, ∃ c, 0 ≤ c ∧ ∀ y, |pderiv i (fun z => pderiv i β z) y| ≤ c := fun i => by
    obtain ⟨c, hc⟩ := (contDiff_pderiv (k := 1)
      (contDiff_pderiv (k := 2) hβ i) i).continuous.bounded_above_of_compact_support
      (hasCompactSupport_pderiv (hasCompactSupport_pderiv hβc i) i)
    exact ⟨max c 0, le_max_right _ _, fun y => (hc y).trans (le_max_left _ _)⟩
  choose c₁ hc₁0 hc₁ using h1
  choose c₂ hc₂0 hc₂ using h2
  refine ⟨∑ i, (c₁ i + c₂ i), Finset.sum_nonneg fun i _ => add_nonneg (hc₁0 i) (hc₂0 i),
    fun R hR => ?_⟩
  have hle₁ : ∀ i, c₁ i ≤ ∑ j, (c₁ j + c₂ j) := fun i =>
    (le_add_of_nonneg_right (hc₂0 i)).trans (Finset.single_le_sum
      (f := fun j => c₁ j + c₂ j) (fun j _ => add_nonneg (hc₁0 j) (hc₂0 j)) (Finset.mem_univ i))
  have hle₂ : ∀ i, c₂ i ≤ ∑ j, (c₁ j + c₂ j) := fun i =>
    (le_add_of_nonneg_left (hc₁0 i)).trans (Finset.single_le_sum
      (f := fun j => c₁ j + c₂ j) (fun j _ => add_nonneg (hc₁0 j) (hc₂0 j)) (Finset.mem_univ i))
  have hβd : Differentiable ℝ β := hβ.differentiable (by norm_num)
  have hβd' : ∀ i, Differentiable ℝ fun z => pderiv i β z := fun i =>
    (contDiff_pderiv (k := 2) hβ i).differentiable (by norm_num)
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  refine ⟨fun x => β (R⁻¹ • x), (hβ.of_le (by norm_num)).comp (contDiff_id.const_smul _), ?_,
    fun x => ⟨β.nonneg, β.le_one⟩, fun x hx => ?_, fun i x => ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin n → ℝ) (2 * R)) fun x hx => ?_
    apply β.zero_of_le_dist
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hRi]
    change 2 ≤ R⁻¹ * ‖x‖
    rw [le_inv_mul_iff₀ hR]
    linarith
  · apply β.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hRi]
    change R⁻¹ * ‖x‖ ≤ 1
    rw [inv_mul_le_iff₀ hR]
    linarith
  · have e1 : (fun y => pderiv i (fun x => β (R⁻¹ • x)) y) =
        fun y => R⁻¹ * pderiv i β (R⁻¹ • y) := funext fun y => pderiv_comp_smul hβd _ i y
    have e2 : pderiv i (fun y => pderiv i (fun x => β (R⁻¹ • x)) y) x =
        R⁻¹ * (R⁻¹ * pderiv i (fun z => pderiv i β z) (R⁻¹ • x)) := by
      rw [e1, show (fun y => R⁻¹ * pderiv i β (R⁻¹ • y)) =
          fun y => (fun z => R⁻¹ * pderiv i β z) (R⁻¹ • y) from rfl,
        pderiv_comp_smul ((hβd' i).const_mul _) _ i x, pderiv_const_mul ((hβd' i) _)]
    refine ⟨?_, ?_⟩
    · rw [congrFun e1 x, abs_mul, abs_of_pos hRi, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((hc₁ i _).trans (hle₁ i)) hRi.le
    · rw [e2, abs_mul, abs_mul, abs_of_pos hRi, ← mul_assoc, div_eq_inv_mul, pow_two, mul_inv]
      exact mul_le_mul_of_nonneg_left ((hc₂ i _).trans (hle₂ i)) (by positivity)

/-- **Second-order necessary condition on `ℝⁿ`.** If `f` is `C²` at a local maximum `z`, then
`∂ᵢf(z) = 0` and `∂ᵢ∂ᵢf(z) ≤ 0` for every coordinate `i`. Here `ℝⁿ` carries the sup norm.

Source: derived here from
`MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.iteratedFDeriv_two_nonpos_of_isLocalMax`. -/
theorem pderiv_pderiv_nonpos_of_isLocalMax {f : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f z) (hmax : IsLocalMax f z) (i : Fin n) :
    pderiv i f z = 0 ∧ pderiv i (fun y => pderiv i f y) z ≤ 0 := by
  refine ⟨by simp [pderiv, hmax.fderiv_eq_zero], ?_⟩
  have h := MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.iteratedFDeriv_two_nonpos_of_isLocalMax
    hf hmax (Pi.single i 1)
  rw [iteratedFDeriv_two_apply] at h
  rw [pderiv_pderiv_eq_fderiv_fderiv hf i]
  simpa using h

/-- `‖x‖² ≤ ∑ⱼ xⱼ²` for the sup norm. -/
private theorem norm_sq_le_sum_sq (x : Fin n → ℝ) : ‖x‖ ^ 2 ≤ ∑ j, x j ^ 2 := by
  have h0 : 0 ≤ Real.sqrt (∑ j, x j ^ 2) := Real.sqrt_nonneg _
  have h : ‖x‖ ≤ Real.sqrt (∑ j, x j ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j))
  calc ‖x‖ ^ 2 ≤ Real.sqrt (∑ j, x j ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ∑ j, x j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)

private theorem hasFDerivAt_barrier (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => 1 + ∑ j, y j ^ 2)
      (∑ j, (2 • x j ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => ℝ) j) x :=
  (HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j x).pow 2).const_add 1

private theorem pderiv_barrier (i : Fin n) (x : Fin n → ℝ) :
    pderiv i (fun y : Fin n → ℝ => 1 + ∑ j, y j ^ 2) x = 2 * x i := by
  rw [pderiv, (hasFDerivAt_barrier x).fderiv]
  simp [Pi.single_apply]

private theorem pderiv_pderiv_barrier (i : Fin n) (x : Fin n → ℝ) :
    pderiv i (fun y => pderiv i (fun y : Fin n → ℝ => 1 + ∑ j, y j ^ 2) y) x = 2 := by
  have e : (fun y => pderiv i (fun y : Fin n → ℝ => 1 + ∑ j, y j ^ 2) y) = fun y => 2 * y i :=
    funext fun y => pderiv_barrier i y
  have h : HasFDerivAt (fun y : Fin n → ℝ => 2 * y i)
      ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
    (hasFDerivAt_apply i x).const_mul 2
  rw [e, pderiv, h.fderiv]
  simp

/-- A function with a derivative at `a` that is maximal at `a` on `[a, b]` has derivative
`≤ 0` there. -/
private theorem deriv_nonpos_of_le_right {g : ℝ → ℝ} {g' a b : ℝ} (hab : a < b)
    (hg : HasDerivAt g g' a) (hle : ∀ t ∈ Icc a b, g t ≤ g a) : g' ≤ 0 := by
  have hs : Tendsto (slope g a) (𝓝[>] a) (𝓝 g') := by
    have := hasDerivWithinAt_iff_tendsto_slope.1 (hg.hasDerivWithinAt (s := Ioi a))
    rwa [sdiff_singleton_eq_self (by simp)] at this
  refine le_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hle t ⟨ht.1.le, ht.2.le⟩))
    (sub_nonneg.2 ht.1.le)

/-- **Maximum principle on `ℝⁿ` for bounded subsolutions with bounded drift.** Let `v` be
continuous on `ℝⁿ × [t₀, T]` with `v ≤ M` there, of class `C²` in `x` and differentiable in `t`
at every time `t₀ ≤ t < T`, and let `|bᵢ(x, t)| ≤ B` for `t₀ ≤ t < T`. If
`-∂ₜv - Δv + ⟨b, ∇v⟩ ≤ 0` on `ℝⁿ × [t₀, T)`, with `Δv = div ∇v`, and `v(x, T) ≤ 0` for every `x`,
then `v ≤ 0` on `ℝⁿ × [t₀, T]`.

Source: derived here, by comparing `v` at a maximum of `v - w` with the barrier
`w = ε e^{λ(T - t)} (1 + ∑ᵢ xᵢ²)`, `λ = 2n + nB² + 1`. -/
theorem le_zero_of_backwardKolmogorov {v : (Fin n → ℝ) → ℝ → ℝ}
    {b : (Fin n → ℝ) → ℝ → Fin n → ℝ} {t₀ T M B : ℝ}
    (hcont : ContinuousOn (fun q : (Fin n → ℝ) × ℝ => v q.1 q.2) (univ ×ˢ Icc t₀ T))
    (hM : ∀ x, ∀ t ∈ Icc t₀ T, v x t ≤ M)
    (hx : ∀ t ∈ Ico t₀ T, ContDiff ℝ 2 fun x => v x t)
    (ht : ∀ x, ∀ t ∈ Ico t₀ T, DifferentiableAt ℝ (v x) t)
    (hb : ∀ x, ∀ t ∈ Ico t₀ T, ∀ i, |b x t i| ≤ B)
    (hsub : ∀ x, ∀ t ∈ Ico t₀ T, -deriv (v x) t - divergence (grad fun y => v y t) x +
      ∑ i, b x t i * pderiv i (fun y => v y t) x ≤ 0)
    (hT : ∀ x, v x T ≤ 0) :
    ∀ x, ∀ t ∈ Icc t₀ T, v x t ≤ 0 := by
  intro x₁ t₁ ht₁
  by_contra hpos
  push Not at hpos
  set q : (Fin n → ℝ) → ℝ := fun x => 1 + ∑ j, x j ^ 2 with hq_def
  have hq1 : ∀ x, 1 ≤ q x := fun x =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hq0 : ∀ x, 0 < q x := fun x => one_pos.trans_le (hq1 x)
  set lam : ℝ := 2 * n + n * B ^ 2 + 1 with hlam
  have hlam0 : 0 ≤ lam := by positivity
  set A : ℝ := Real.exp (lam * (T - t₀)) * q x₁ with hA_def
  have hA : 0 < A := mul_pos (Real.exp_pos _) (hq0 x₁)
  set ε : ℝ := v x₁ t₁ / (2 * A) with hε_def
  have hε : 0 < ε := div_pos hpos (by positivity)
  set w : (Fin n → ℝ) → ℝ → ℝ := fun x t => ε * Real.exp (lam * (T - t)) * q x with hw_def
  have hw_ge : ∀ x, ∀ t ≤ T, ε * q x ≤ w x t := fun x t htT => by
    have h1 : 1 ≤ Real.exp (lam * (T - t)) :=
      Real.one_le_exp (mul_nonneg hlam0 (sub_nonneg.2 htT))
    have := mul_le_mul_of_nonneg_left h1 hε.le
    have := mul_le_mul_of_nonneg_right this (hq0 x).le
    simpa [hw_def] using this
  have hw_pos : ∀ x t, 0 < w x t := fun x t => by
    have := hq0 x
    simp only [hw_def]
    positivity
  have hw₁ : w x₁ t₁ ≤ v x₁ t₁ / 2 := by
    have h1 : Real.exp (lam * (T - t₁)) ≤ Real.exp (lam * (T - t₀)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht₁.1]) hlam0)
    have h2 : w x₁ t₁ ≤ ε * A := by
      simp only [hw_def, hA_def, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hq0 x₁).le) hε.le
    have h3 : ε * A = v x₁ t₁ / 2 := by
      simp only [hε_def]
      field_simp
    linarith
  set r : ℝ := ‖x₁‖ + Real.sqrt (max M 0 / ε) + 1 with hr_def
  have hfar : ∀ x, r < ‖x‖ → ∀ t ∈ Icc t₀ T, v x t - w x t < 0 := by
    intro x hx t htm
    have hs0 : 0 ≤ Real.sqrt (max M 0 / ε) := Real.sqrt_nonneg _
    have h1 : Real.sqrt (max M 0 / ε) < ‖x‖ := by linarith [norm_nonneg x₁]
    have h2 : max M 0 / ε < ‖x‖ ^ 2 :=
      (Real.sqrt_lt' (hs0.trans_lt h1)).1 h1
    have h3 : max M 0 < ε * ∑ j, x j ^ 2 := by
      have := h2.trans_le (norm_sq_le_sum_sq x)
      rwa [div_lt_iff₀ hε, mul_comm] at this
    have h4 : M < ε * q x := by
      simp only [hq_def, mul_add, mul_one]
      linarith [le_max_left M 0]
    linarith [hM x t htm, hw_ge x t htm.2]
  set K := Metric.closedBall (0 : Fin n → ℝ) r ×ˢ Icc t₀ T with hK_def
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hwc : Continuous fun p : (Fin n → ℝ) × ℝ => w p.1 p.2 := by
    simp only [hw_def, hq_def]
    fun_prop
  have hzc : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => v p.1 p.2 - w p.1 p.2) K :=
    (hcont.mono (prod_mono (subset_univ _) subset_rfl)).sub hwc.continuousOn
  have hx₁K : (x₁, t₁) ∈ K := by
    refine ⟨?_, ht₁⟩
    rw [Metric.mem_closedBall, dist_zero_right, hr_def]
    linarith [Real.sqrt_nonneg (max M 0 / ε)]
  obtain ⟨⟨xs, ts⟩, hpK, hmax⟩ := hK.exists_isMaxOn ⟨_, hx₁K⟩ hzc
  have hzs : 0 < v xs ts - w xs ts := by
    have h : v x₁ t₁ - w x₁ t₁ ≤ v xs ts - w xs ts := hmax hx₁K
    linarith
  have hglob : ∀ x, ∀ t ∈ Icc t₀ T, v x t - w x t ≤ v xs ts - w xs ts := by
    intro x t htm
    by_cases hxr : ‖x‖ ≤ r
    · have hK' : (x, t) ∈ K := ⟨by rwa [Metric.mem_closedBall, dist_zero_right], htm⟩
      exact hmax hK'
    · exact (hfar x (lt_of_not_ge hxr) t htm).le.trans hzs.le
  have hts : ts ∈ Ico t₀ T := by
    refine ⟨hpK.2.1, lt_of_le_of_ne hpK.2.2 ?_⟩
    rintro rfl
    linarith [hT xs, hw_pos xs ts]
  set c : ℝ := ε * Real.exp (lam * (T - ts)) with hc_def
  have hc : 0 < c := mul_pos hε (Real.exp_pos _)
  -- spatial derivatives at the maximum
  have hqd : ContDiff ℝ 2 q := by
    simp only [hq_def]
    fun_prop
  have hwx : ContDiff ℝ 2 fun y => w y ts := contDiff_const.mul hqd
  have hzmax : IsLocalMax (fun y => v y ts - w y ts) xs :=
    Eventually.of_forall fun y => hglob y ts ⟨hts.1, hts.2.le⟩
  have hvd : Differentiable ℝ fun y => v y ts := (hx ts hts).differentiable (by norm_num)
  have hwd : Differentiable ℝ fun y => w y ts := hwx.differentiable (by norm_num)
  have hpw : ∀ i y, pderiv i (fun y => w y ts) y = c * (2 * y i) := fun i y => by
    rw [show (fun y => w y ts) = fun y => c * q y from rfl, pderiv_const_mul ((hqd.differentiable
      (by norm_num)) y), pderiv_barrier]
  have hpw2 : ∀ i, pderiv i (fun y => pderiv i (fun y => w y ts) y) xs = c * 2 := fun i => by
    have e : (fun y => pderiv i (fun y => w y ts) y) =
        fun y => c * pderiv i (fun y => 1 + ∑ j, y j ^ 2) y :=
      funext fun y => by rw [hpw, pderiv_barrier]
    rw [e, pderiv_const_mul (((contDiff_pderiv (k := 1) hqd i).differentiable (by norm_num)) xs),
      pderiv_pderiv_barrier]
  have hsec := fun i => pderiv_pderiv_nonpos_of_isLocalMax
    ((hx ts hts).sub hwx).contDiffAt hzmax i
  have hd1 : ∀ i, pderiv i (fun y => v y ts) xs = c * (2 * xs i) := fun i => by
    have := (hsec i).1
    rw [pderiv_sub (hvd xs) (hwd xs)] at this
    rw [← hpw i xs]
    linarith
  have hd2 : ∀ i, pderiv i (fun y => pderiv i (fun y => v y ts) y) xs ≤ c * 2 := fun i => by
    have := (hsec i).2
    have e : (fun y => pderiv i (fun y => v y ts - w y ts) y) =
        fun y => pderiv i (fun y => v y ts) y - pderiv i (fun y => w y ts) y :=
      funext fun y => pderiv_sub (hvd y) (hwd y) i
    rw [e, pderiv_sub ((contDiff_pderiv (k := 1) (hx ts hts) i).differentiable (by norm_num) xs)
      ((contDiff_pderiv (k := 1) hwx i).differentiable (by norm_num) xs), hpw2] at this
    linarith
  -- time derivative at the maximum
  have hwt : HasDerivAt (fun t => w xs t) (c * (-lam) * q xs) ts := by
    have h1 : HasDerivAt (fun t => lam * (T - t)) (-lam) ts := by
      simpa using ((hasDerivAt_id ts).const_sub T).const_mul lam
    have h2 := (h1.exp.const_mul ε).mul_const (q xs)
    convert h2 using 1
    simp only [hc_def]
    ring
  have hdt : deriv (v xs) ts ≤ c * (-lam) * q xs := by
    have hg : HasDerivAt (fun t => v xs t - w xs t) (deriv (v xs) ts - c * (-lam) * q xs) ts :=
      (ht xs ts hts).hasDerivAt.sub hwt
    have := deriv_nonpos_of_le_right hts.2 hg fun t htm =>
      hglob xs t ⟨hts.1.trans htm.1, htm.2⟩
    linarith
  -- the contradiction
  have hS : 0 ≤ ∑ j, xs j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hpde := hsub xs ts hts
  simp only [divergence, grad] at hpde
  have hlap : ∑ i, pderiv i (fun y => pderiv i (fun y => v y ts) y) xs ≤ n * (c * 2) := by
    calc ∑ i, pderiv i (fun y => pderiv i (fun y => v y ts) y) xs ≤ ∑ _i : Fin n, c * 2 :=
          Finset.sum_le_sum fun i _ => hd2 i
      _ = n * (c * 2) := by simp
  have hdrift : -(c * (n * B ^ 2 + ∑ j, xs j ^ 2)) ≤
      ∑ i, b xs ts i * pderiv i (fun y => v y ts) xs := by
    have hterm : ∀ i, -(c * (B ^ 2 + xs i ^ 2)) ≤ b xs ts i * pderiv i (fun y => v y ts) xs :=
      fun i => by
        rw [hd1 i]
        have hb2 : b xs ts i ^ 2 ≤ B ^ 2 := by
          have := hb xs ts hts i
          exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
        nlinarith [sq_nonneg (b xs ts i + xs i)]
    calc -(c * (n * B ^ 2 + ∑ j, xs j ^ 2)) = ∑ i, -(c * (B ^ 2 + xs i ^ 2)) := by
          rw [Finset.sum_neg_distrib]
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  have hqxs : q xs = 1 + ∑ j, xs j ^ 2 := rfl
  have key : 0 < c * (1 + (2 * n + n * B ^ 2) * ∑ j, xs j ^ 2) := by positivity
  nlinarith

end MathlibExt.Probability.FokkerPlanck
