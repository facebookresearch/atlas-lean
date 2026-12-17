/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-! # Conservation of the energy function of a time-independent Lagrangian

## 1. Energy balance

The Euler–Lagrange equation cancels the configuration term in the derivative of
`L` against the derivative of the momentum, and the acceleration terms cancel
by the product rule. Thus only the explicit time derivative of `L` remains.

## 2. Natural Lagrangians

In the velocity direction `v`, the quadratic kinetic term scales by `(1 + s)²`,
so its directional derivative is twice its value. The potential term is constant
along this velocity line.
-/

open Set Matrix

namespace WantedExt.Physics

private lemma natural_energy {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (V : ℝ)
    (v : Fin n → ℝ) :
    fderiv ℝ (fun w => 1 / 2 * (w ⬝ᵥ G *ᵥ w) - V) v v - (1 / 2 * (v ⬝ᵥ G *ᵥ v) - V) =
      1 / 2 * (v ⬝ᵥ G *ᵥ v) + V := by
  let F : (Fin n → ℝ) → ℝ := fun w => 1 / 2 * (w ⬝ᵥ G *ᵥ w) - V
  let K : ℝ := v ⬝ᵥ G *ᵥ v
  have hF : DifferentiableAt ℝ F v := by
    simp only [F, Matrix.mulVec, dotProduct]
    fun_prop
  have hLine : HasDerivAt (fun s : ℝ => v + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const v).const_add v
  have hAlong : HasDerivAt (fun s : ℝ => F (v + s • v)) (fderiv ℝ F v v) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hSquare : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) 2 0 := by
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).const_add 1).fun_pow 2
  have hScaled : HasDerivAt (fun s : ℝ => 1 / 2 * ((1 + s) ^ 2 * K) - V) K 0 := by
    convert (((hSquare.mul_const K).const_mul (1 / 2)).sub_const V) using 1
    ring
  have hRadial : HasDerivAt (fun s : ℝ => F (v + s • v)) K 0 :=
    hScaled.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun s => by
      have hv : v + s • v = (1 + s) • v := by rw [add_smul, one_smul]
      change F (v + s • v) = 1 / 2 * ((1 + s) ^ 2 * K) - V
      rw [hv]
      simp only [F, K, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
  change fderiv ℝ F v v - (1 / 2 * K - V) = 1 / 2 * K + V
  rw [hAlong.unique hRadial]
  ring

/-- Take the configuration space `ℝⁿ`, written `Fin n → ℝ`, an open interval `I ⊆ ℝ`, an open set
`U ⊆ ℝⁿ`, and a Lagrangian `L : ℝ → ℝⁿ → ℝⁿ → ℝ` of arguments `(t, x, v)` that is `C²` on
`I × U × ℝⁿ`. Write `∂ᵥL t x v` for the derivative `fderiv ℝ (fun w => L t x w) v` in `v`,
`∂ₓL t x v` for the derivative `fderiv ℝ (fun y => L t y v) x` in `x`, and `∂ₜL t x v` for
`deriv (fun s => L s x v) t`, and let the energy function be `h t x v = ∂ᵥL t x v v - L t x v`.
A solution is a `C²` curve `q` on `I` with values in `U` that satisfies the Euler–Lagrange equations
`d/dt ∂ᵥL t (q t) (q' t) = ∂ₓL t (q t) (q' t)` at every `t ∈ I`, as equalities of linear forms,
with `q' = deriv q`. Then:

1. along every solution, `t ↦ h t (q t) (q' t)` has derivative `-∂ₜL t (q t) (q' t)` at every
   `t ∈ I`;
2. if `∂ₜL = 0` on `I × U × ℝⁿ`, then `h t (q t) (q' t)` is the same for all `t ∈ I`;
3. for a natural Lagrangian `L t x v = (1 / 2) * v ⬝ᵥ (G x *ᵥ v) - V x`, with `G x` a
   symmetric matrix for every `x`, `h t x v = (1 / 2) * v ⬝ᵥ (G x *ᵥ v) + V x`, kinetic plus
   potential energy.

Source: V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer, 1989,
Chapter 4; E. Noether, "Invariant variation problems", English translation by M. A. Tavel,
Transport Theory and Statistical Physics 1 (1971), 186–207. -/
public theorem energy_function_derivative {n : ℕ}
    (I : Set ℝ) (U : Set (Fin n → ℝ)) (hI : IsOpen I ∧ I.OrdConnected ∧ I.Nonempty)
    (hU : IsOpen U) (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hL : ContDiffOn ℝ 2 (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => L p.1 p.2.1 p.2.2)
      (I ×ˢ U ×ˢ univ)) (q : ℝ → Fin n → ℝ) (hq : ContDiffOn ℝ 2 q I) (hqU : ∀ t ∈ I, q t ∈ U)
    (hEL : ∀ t ∈ I,
      deriv (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t =
        fderiv ℝ (fun y => L t y (deriv q t)) (q t)) :
    let h : (ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
      fun L t x v => fderiv ℝ (fun w => L t x w) v v - L t x v
    (∀ t ∈ I, HasDerivAt (fun s => h L s (q s) (deriv q s))
      (-deriv (fun s => L s (q t) (deriv q t)) t) t) ∧
    ((∀ t ∈ I, ∀ x ∈ U, ∀ v, deriv (fun s => L s x v) t = 0) →
      ∀ s ∈ I, ∀ t ∈ I, h L s (q s) (deriv q s) = h L t (q t) (deriv q t)) ∧
    ∀ (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ),
      (∀ x, (G x).IsSymm) →
      ∀ (t : ℝ) (x v : Fin n → ℝ),
        h (fun _ x v => 1 / 2 * (v ⬝ᵥ G x *ᵥ v) - V x) t x v = 1 / 2 * (v ⬝ᵥ G x *ᵥ v) + V x := by
  let E := Fin n → ℝ
  let joint : ℝ × E × E → ℝ := fun z => L z.1 z.2.1 z.2.2
  let curve : ℝ → ℝ × E × E := fun s => (s, q s, deriv q s)
  let p : ℝ → E →L[ℝ] ℝ := fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)
  let energy : ℝ → ℝ := fun s => p s (deriv q s) - L s (q s) (deriv q s)
  have hOpen : IsOpen (I ×ˢ U ×ˢ (univ : Set E)) := hI.1.prod (hU.prod isOpen_univ)
  have hMem (s : ℝ) (hs : s ∈ I) : curve s ∈ I ×ˢ U ×ˢ (univ : Set E) :=
    ⟨hs, hqU s hs, mem_univ _⟩
  have hJoint (s : ℝ) (hs : s ∈ I) :
      HasFDerivAt joint (fderiv ℝ joint (curve s)) (curve s) :=
    ((hL.differentiableOn (by decide)).differentiableAt (hOpen.mem_nhds (hMem s hs))).hasFDerivAt
  -- The velocity covector is the joint derivative precomposed with the velocity inclusion.
  let inclV : E →L[ℝ] ℝ × E × E :=
    (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inr ℝ E E)
  have hVel (s : ℝ) (hs : s ∈ I) : p s = (fderiv ℝ joint (curve s)).comp inclV := by
    have hInsert : HasFDerivAt (fun w : E => (s, q s, w)) inclV (deriv q s) :=
      (hasFDerivAt_prodMk_right s (q s, deriv q s)).comp (deriv q s) <|
        hasFDerivAt_prodMk_right (q s) (deriv q s)
    exact ((hJoint s hs).comp (deriv q s) hInsert).fderiv
  have hEnergy (t : ℝ) (ht : t ∈ I) : HasDerivAt energy
      (-deriv (fun s => L s (q t) (deriv q t)) t) t := by
    have hq' : HasDerivAt q (deriv q t) t :=
      ((hq.differentiableOn (by decide)).differentiableAt (hI.1.mem_nhds ht)).hasDerivAt
    have hSmoothV : ContDiffOn ℝ 1 (deriv q) I := hq.deriv_of_isOpen hI.1 (by decide)
    have hq'' : HasDerivAt (deriv q) (deriv (deriv q) t) t :=
      ((hSmoothV.differentiableOn (by decide)).differentiableAt (hI.1.mem_nhds ht)).hasDerivAt
    have hCurve : HasDerivAt curve (1, deriv q t, deriv (deriv q) t) t :=
      (hasDerivAt_id' (x := t)).prodMk (hq'.prodMk hq'')
    have hSmoothD : ContDiffOn ℝ 1 (fderiv ℝ joint) (I ×ˢ U ×ˢ (univ : Set E)) :=
      hL.fderiv_of_isOpen hOpen (by decide)
    have hdJoint : DifferentiableAt ℝ (fderiv ℝ joint) (curve t) :=
      (hSmoothD.differentiableOn (by decide)).differentiableAt (hOpen.mem_nhds (hMem t ht))
    let restrict := (ContinuousLinearMap.compL ℝ E (ℝ × E × E) ℝ).flip inclV
    have hp : DifferentiableAt ℝ p t := by
      refine (restrict.differentiableAt.comp t
        (hdJoint.comp t hCurve.differentiableAt)).congr_of_eventuallyEq ?_
      filter_upwards [hI.1.mem_nhds ht] with s hs
      exact hVel s hs
    let d := fderiv ℝ joint (curve t)
    have hTimePath : HasDerivAt (fun s : ℝ => (s, q t, deriv q t)) (1, 0, 0) t :=
      (hasDerivAt_id' (x := t)).prodMk (hasDerivAt_const t (q t, deriv q t))
    have hTime : deriv (fun s => L s (q t) (deriv q t)) t = d (1, 0, 0) :=
      ((hJoint t ht).comp_hasDerivAt_of_eq t hTimePath rfl).deriv
    have hPos : fderiv ℝ (fun y => L t y (deriv q t)) (q t) (deriv q t) =
        d (0, deriv q t, 0) := by
      let inclX : E →L[ℝ] ℝ × E × E :=
        (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inl ℝ E E)
      have hInsert : HasFDerivAt (fun y : E => (t, y, deriv q t)) inclX (q t) :=
        (hasFDerivAt_prodMk_right t (q t, deriv q t)).comp (q t) <|
          hasFDerivAt_prodMk_left (q t) (deriv q t)
      exact congrArg (fun A : E →L[ℝ] ℝ => A (deriv q t))
        (((hJoint t ht).comp (q t) hInsert).fderiv)
    have hAcc : p t (deriv (deriv q) t) = d (0, 0, deriv (deriv q) t) :=
      congrArg (fun A : E →L[ℝ] ℝ => A (deriv (deriv q) t)) (hVel t ht)
    have hSplit : d (1, deriv q t, deriv (deriv q) t) =
        d (1, 0, 0) + d (0, deriv q t, 0) + d (0, 0, deriv (deriv q) t) := by
      rw [← map_add, ← map_add]
      congr 1
      simp
    have hAlong : HasDerivAt (fun s => L s (q s) (deriv q s))
        (d (1, deriv q t, deriv (deriv q) t)) t :=
      (hJoint t ht).comp_hasDerivAt t hCurve
    rw [hSplit, ← hTime, ← hPos, ← hAcc] at hAlong
    have hELt : deriv p t = fderiv ℝ (fun y => L t y (deriv q t)) (q t) := hEL t ht
    have hPair := hp.hasDerivAt.clm_apply hq''
    rw [hELt] at hPair
    convert hPair.sub hAlong using 1
    ring
  refine ⟨hEnergy, ?_, ?_⟩
  · intro hIndependent s hs t ht
    refine hI.1.is_const_of_deriv_eq_zero hI.2.1.isPreconnected
      (fun r hr => (hEnergy r hr).differentiableAt.differentiableWithinAt) ?_ hs ht
    intro r hr
    rw [(hEnergy r hr).deriv, hIndependent r hr (q r) (hqU r hr) (deriv q r)]
    simp
  · intro G V _ t x v
    exact natural_energy (G x) (V x) v

end WantedExt.Physics
