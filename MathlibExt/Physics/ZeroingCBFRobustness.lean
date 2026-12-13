/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith


/-!
# Robustness and input-to-state safety for zeroing control barrier functions

Under the input-to-state-safe barrier inequality `hISS` for disturbances bounded by `dbar`,
the enlargement `γ r = -α.symm (-ι r)` determined by an order isomorphism fixing zero and a
class-𝒦 function is nonnegative on `[0, ∞)` and vanishes at zero. For a disturbance bounded
pointwise by `dbar`, let `δ` be the supremum of its norm over all real times. The enlarged safe
set `{x ∈ D | 0 ≤ h x + γ δ}` contains the original safe set. It is forward invariant for
nonnegative times along every classical integral curve of the disturbed closed loop that
stays in `D` on an order-connected interval containing `0` and starts in the enlarged set.
For a positive linear order isomorphism, the enlargement is the class-𝒦 value divided by its slope.

## References

* S. Kolathaya and A. D. Ames, *Input-to-State Safety With Control Barrier Functions*,
  IEEE Control Systems Letters 3(1) (2019), 108–113, Definition 4, Theorem 1 and Remark 4 of
  arXiv:1803.03035v3, https://doi.org/10.1109/LCSYS.2018.2853698.
* A. D. Ames, X. Xu, J. W. Grizzle and P. Tabuada,
  *Control Barrier Function Based Quadratic Programs
  for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017), 3861–3876,
  https://doi.org/10.1109/TAC.2016.2638961.
-/

public section

open Set
open scoped Topology

namespace MathlibExt.Physics

/-- **Input-to-state safety for a zeroing control barrier function.** On an open domain `D` in a
finite-dimensional real inner product space, let `f`, `g`, and the feedback `k` be locally Lipschitz
and `h` be continuously differentiable. An extended class-𝒦∞ function is represented by an order
isomorphism `α : ℝ ≃o ℝ` fixing zero; this includes continuity and unboundedness in both directions.
The function `ι` is continuous and strictly increasing on `[0, ∞)`, with `ι 0 = 0`, representing a
class-𝒦 function without imposing unboundedness. Assume, for every `x ∈ D` and `‖μ‖ ≤ dbar`,
`Dh(x)(f(x) + g(x)k(x)) + Dh(x)(g(x)μ) ≥ -α(h(x)) - ι(‖μ‖)`.

Write `β r = -α (-r)`, `γ r = -α.symm (-ι r) = β⁻¹(ι r)`, and let `δ` be the actual supremum of
`‖d t‖` over all real times for a disturbance bounded pointwise by `dbar`. Then `γ` is nonnegative
on `[0, ∞)`, fixes zero, and tends to zero as its nonnegative argument tends to zero. The enlarged
safe set `Cd = {x ∈ D | 0 ≤ h x + γ δ}` contains the original safe set and is forward invariant
along every classical integral curve of `ẋ = f(x) + g(x)(k(x) + d(t))`, for nonnegative times while
the curve exists in `D`. The supremum is pointwise, and the equation is required at every time of
the interval; no assertion of global existence is made. If `α r = λ * r` with `λ > 0`, the same
invariant set is `{x ∈ D | 0 ≤ h x + ι δ / λ}`.

Sources: S. Kolathaya and A. D. Ames, *Input-to-State Safety With Control Barrier Functions*,
IEEE Control Systems Letters 3(1) (2019), 108–113, Definition 4, Theorem 1 and Remark 4 of
arXiv:1803.03035v3, https://doi.org/10.1109/LCSYS.2018.2853698;
A. D. Ames, X. Xu, J. W. Grizzle and P. Tabuada, *Control Barrier Function Based Quadratic Programs
for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017), 3861–3876,
https://doi.org/10.1109/TAC.2016.2638961. -/
public theorem zeroing_cbf_input_to_state_safety
    {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {D : Set E} (hD : IsOpen D) (f : E → E) (g : E → U →L[ℝ] E) (k : E → U)
    (hf : LocallyLipschitzOn D f) (hg : LocallyLipschitzOn D g)
    (hk : LocallyLipschitzOn D k) (h : E → ℝ) (hh : ContDiffOn ℝ 1 h D)
    (α : ℝ ≃o ℝ) (hα₀ : α 0 = 0) (ι : ℝ → ℝ)
    (hι : ContinuousOn ι (Ici 0)) (hιmono : StrictMonoOn ι (Ici 0)) (hι₀ : ι 0 = 0)
    (dbar : ℝ) (hdbar : 0 ≤ dbar)
    (hISS : ∀ x ∈ D, ∀ μ : U, ‖μ‖ ≤ dbar →
      -α (h x) - ι ‖μ‖ ≤
        fderiv ℝ h x (f x + g x (k x)) + fderiv ℝ h x (g x μ))
    (d : ℝ → U) (hd : ∀ t : ℝ, ‖d t‖ ≤ dbar) :
    let β : ℝ → ℝ := fun r => -α (-r)
    let γ : ℝ → ℝ := fun r => -α.symm (-ι r)
    let δ : ℝ := sSup (range fun t : ℝ => ‖d t‖)
    let Cd : Set E := {x ∈ D | 0 ≤ h x + γ δ}
    (∀ r s : ℝ, β s = ι r ↔ s = γ r) ∧
    (∀ r ∈ Ici (0 : ℝ), 0 ≤ γ r) ∧
    γ 0 = 0 ∧
    Filter.Tendsto γ (𝓝[Ici 0] 0) (𝓝 0) ∧
    {x ∈ D | 0 ≤ h x} ⊆ Cd ∧
    (∀ (I : Set ℝ), OrdConnected I → 0 ∈ I → ∀ q : ℝ → E,
      IsIntegralCurveOn q (fun t x => f x + g x (k x + d t)) I → MapsTo q I D →
      q 0 ∈ Cd → MapsTo q (I ∩ Ici 0) Cd) ∧
    (∀ lam : ℝ, 0 < lam → (∀ r : ℝ, α r = lam * r) →
      (∀ r : ℝ, γ r = ι r / lam) ∧ Cd = {x ∈ D | 0 ≤ h x + ι δ / lam})
    := by
  have _ := hf
  have _ := hg
  have _ := hk
  have _ := hdbar
  dsimp only
  let γ : ℝ → ℝ := fun r ↦ -α.symm (-ι r)
  let δ : ℝ := sSup (range fun t : ℝ ↦ ‖d t‖)
  have hαinv : α.symm 0 = 0 := by
    simpa only [hα₀] using α.symm_apply_apply 0
  have hγeq (r : ℝ) : α (-γ r) = -ι r := by
    simp [γ]
  have hγ₀ : γ 0 = 0 := by simp [γ, hι₀, hαinv]
  have hγnonneg (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) : 0 ≤ γ r := by
    have hi : 0 ≤ ι r := by
      rw [← hι₀]
      exact hιmono.monotoneOn (by simp) hr hr
    have ha : α.symm (-ι r) ≤ 0 := by
      rw [← hαinv]
      exact α.symm.monotone (neg_nonpos.mpr hi)
    exact neg_nonneg.mpr ha
  have hbounded : BddAbove (range fun t : ℝ ↦ ‖d t‖) :=
    ⟨dbar, by rintro _ ⟨t, rfl⟩; exact hd t⟩
  have hnorm (t : ℝ) : ‖d t‖ ≤ δ := le_csSup hbounded (mem_range_self t)
  have hδ : 0 ≤ δ := (norm_nonneg (d 0)).trans (hnorm 0)
  have hinverse (r s : ℝ) : -α (-s) = ι r ↔ s = γ r := by
    constructor
    · intro hs
      have he : α (-s) = -ι r := by linarith
      have hi := congrArg α.symm he
      simpa [γ] using congrArg Neg.neg hi
    · intro hs
      rw [hs]
      simp [γ]
  refine ⟨hinverse, hγnonneg, hγ₀, ?_, ?_, ?_, ?_⟩
  · have ht := (α.symm.continuous.continuousAt.tendsto.comp
      ((hι 0 (by simp)).tendsto.neg)).neg
    simpa [γ, hι₀, hαinv] using ht
  · intro x hx
    exact ⟨hx.1, add_nonneg hx.2 (hγnonneg δ hδ)⟩
  · intro I hI hI₀ q hq hqD h₀ t ht
    have hsub : Icc 0 t ⊆ I := hI.out hI₀ ht.1
    let η : ℝ → ℝ := fun s ↦ h (q s) + γ δ
    let η' : ℝ → ℝ := fun s ↦
      fderiv ℝ h (q s) (f (q s) + g (q s) (k (q s) + d s))
    have hbar (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivWithinAt η (η' s) (Icc 0 t) s :=
      (((hh.differentiableOn_one _ (hqD (hsub hs))).differentiableAt
        (hD.mem_nhds (hqD (hsub hs)))).hasFDerivAt.comp_hasDerivWithinAt s
          (hq.mono hsub s hs)).add_const (γ δ)
    have hpos (s : ℝ) (hs : s ∈ Ico 0 t) (hneg : η s < 0) : 0 < η' s := by
      have hsD := hqD (hsub (Ico_subset_Icc_self hs))
      have hlt : h (q s) < -γ δ := by change h (q s) + γ δ < 0 at hneg; linarith
      have ha : α (h (q s)) < -ι δ := (α.strictMono hlt).trans_eq (hγeq δ)
      have hi : ι ‖d s‖ ≤ ι δ :=
        hιmono.monotoneOn (norm_nonneg _) hδ (hnorm s)
      have hb := hISS (q s) hsD (d s) (hd s)
      have he : η' s =
          fderiv ℝ h (q s) (f (q s) + g (q s) (k (q s))) +
          fderiv ℝ h (q s) (g (q s) (d s)) := by
        simp only [η', map_add, add_assoc]
      rw [he]
      linarith
    refine ⟨hqD ht.1, ?_⟩
    change 0 ≤ η t
    by_contra! hneg
    let c := -η t / 2
    have hc : 0 < c := half_pos (neg_pos.mpr hneg)
    have hright (s : ℝ) (hs : s ∈ Ico 0 t) :
        HasDerivWithinAt (fun r ↦ -η r) (-η' s) (Ici s) s := by
      refine ((hbar s (Ico_subset_Icc_self hs)).neg.mono
        (Icc_subset_Icc_left hs.1)).congr_set ?_
      filter_upwards [Iic_mem_nhds hs.2] with r hr
      exact ⟨And.left, fun h ↦ ⟨h, hr⟩⟩
    have hle : -η t ≤ c :=
      image_le_of_deriv_right_lt_deriv_boundary
        (fun s hs ↦ (hbar s hs).neg.continuousWithinAt) hright
        ((neg_nonpos.mpr h₀.2).trans hc.le) (fun s ↦ hasDerivAt_const s c)
        (fun s hs heq ↦ by
          change -η s = c at heq
          exact neg_lt_zero.mpr (hpos s hs (by linarith))) ⟨ht.2, le_rfl⟩
    linarith [show c = -η t / 2 from rfl]
  · intro lam hlam hlin
    have hformula (r : ℝ) : γ r = ι r / lam := by
      have he := hγeq r
      rw [hlin] at he
      apply (eq_div_iff (ne_of_gt hlam)).2
      linarith
    exact ⟨hformula, congrArg (fun a ↦ {x ∈ D | 0 ≤ h x + a}) (hformula δ)⟩

end MathlibExt.Physics
