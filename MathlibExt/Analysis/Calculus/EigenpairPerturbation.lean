/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
/-!
# Perturbation of an eigenpair using its reduced resolvent

The implicit variable `y` simultaneously records the eigenvalue correction `v y` and the
right eigenvector correction `Z y`. The implicit equation has identity partial derivative.
-/

@[expose] public section

open Filter ContinuousLinearMap
open scoped Topology

namespace EigenpairPerturbation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem implicitCorrection (w : V) (v : V →L[ℝ] ℝ) (Z : V →L[ℝ] V) :
    ∃ y : (V →L[ℝ] V) → V, y 0 = 0 ∧ ContDiffAt ℝ 2 y 0 ∧
      (∀ H, fderiv ℝ y 0 H = H w) ∧
      ∀ᶠ H in 𝓝 0, y H = H (w + Z (y H)) - v (y H) • Z (y H) := by
  let F : (V →L[ℝ] V) × V → V := fun p => p.2 - p.1 (w + Z p.2) + v p.2 • Z p.2
  have hF : ContDiffAt ℝ 2 F (0, 0) := by dsimp [F]; fun_prop
  have hquad := v.hasFDerivAt.smul (x := (0 : V)) Z.hasFDerivAt
  have hright : HasFDerivAt (fun z => F (0, z)) (.id ℝ V) 0 := by
    simpa [F, Pi.add_def, Pi.smul_def] using (hasFDerivAt_id (0 : V)).add hquad
  have hInv : (fderiv ℝ F (0, 0) ∘L .inr ℝ (V →L[ℝ] V) V).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ V, ?_⟩
    exact hright.unique ((hF.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right 0 0))
  let y := hF.implicitFunction (by simp) hInv
  have h0 : y 0 = 0 := hF.implicitFunction_apply_self (by simp) hInv
  have hy : ContDiffAt ℝ 2 y 0 := hF.contDiffAt_implicitFunction (by simp) hInv
  have eqn : ∀ᶠ H in 𝓝 0, y H = H (w + Z (y H)) - v (y H) • Z (y H) := by
    filter_upwards [hF.eventually_apply_implicitFunction (by simp) hInv] with H hH
    change y H - H (w + Z (y H)) + v (y H) • Z (y H) = F (0, 0) at hH
    have hzero : y H - H (w + Z (y H)) + v (y H) • Z (y H) = 0 := by simpa [F] using hH
    linear_combination (norm := abel) hzero
  have dy := (hy.differentiableAt (by simp)).hasFDerivAt
  have dZ := Z.hasFDerivAt.comp 0 dy
  have dv := v.hasFDerivAt.comp 0 dy
  have dh := ((hasFDerivAt_id (0 : V →L[ℝ] V)).clm_apply (dZ.const_add w)).sub (dv.smul dZ)
  refine ⟨y, h0, hy, fun H => ?_, eqn⟩
  simpa [h0] using congrArg (fun L : (V →L[ℝ] V) →L[ℝ] V => L H)
    ((Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (f₁ := y)
      (f := fun H => H (w + Z (y H)) - v (y H) • Z (y H)) eqn).trans dh.fderiv)

/-- On a real Banach space `V`, let `A` and `Z` be bounded real-linear operators and `v` a
bounded real-linear functional. Suppose `A w = lam • w`, `v w = 1`, and, for every `u` in `V`,
`(lam I - A)(Z u) = u - (v u) • w` and `v (Z u) = 0`. Only these two one-sided identities
are required of `Z`; no two-sided inverse or spectral isolation is assumed.
Near the zero bounded-operator perturbation there is a twice continuously differentiable
eigenpair `(l,W)`
for `A + H`, with `v(W) = 1`, `l(0) = lam` and `W(0) = w`. Its first differentials are
`Dl(H) = v(Hw)` and `DW(H) = ZHw` (the latter in this fixed-functional normalization).
Its mixed second eigenvalue differential is `v(H Z K w) + v(K Z H w)`.

Sources: H. Caswell, *Matrix Population Models*, 2nd ed. (2001), §9.7; E. Shyu and H. Caswell,
*Calculating second derivatives of population growth rates for ecology and evolution* (2014),
equations (12)–(25), doi:10.1111/2041-210X.12179. The reduced-resolvent form is derived here. -/
theorem exists_branch (A Z : V →L[ℝ] V) (lam : ℝ) (w : V) (v : V →L[ℝ] ℝ)
    (hw : A w = lam • w) (hn : v w = 1) (hZ : ∀ u, lam • Z u - A (Z u) = u - v u • w)
    (hvZ : ∀ u, v (Z u) = 0) :
    ∃ (l : (V →L[ℝ] V) → ℝ) (W : (V →L[ℝ] V) → V),
      l 0 = lam ∧ W 0 = w ∧ ContDiffAt ℝ 2 l 0 ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ H in 𝓝 0, (A + H) (W H) = l H • W H ∧ v (W H) = 1) ∧
      (∀ H, fderiv ℝ l 0 H = v (H w) ∧ fderiv ℝ W 0 H = Z (H w)) ∧
      ∀ H K, fderiv ℝ (fderiv ℝ l) 0 H K = v (H (Z (K w))) + v (K (Z (H w))) := by
  obtain ⟨y, h0, hy, dy, eqn⟩ := implicitCorrection w v Z
  let W := fun H => w + Z (y H)
  let l := fun H : V →L[ℝ] V => lam + v (H (W H))
  have W0 : W 0 = w := by simp [W, h0]
  have Wreg : ContDiffAt ℝ 2 W 0 := by dsimp [W]; fun_prop
  have lreg : ContDiffAt ℝ 2 l 0 := by dsimp [l]; fun_prop
  have dW : ∀ H, fderiv ℝ W 0 H = Z (H w) := by
    intro H
    have d := ((Z.hasFDerivAt.comp 0 (hy.differentiableAt (by simp)).hasFDerivAt).const_add w)
    exact (congrArg (fun L : (V →L[ℝ] V) →L[ℝ] V => L H) d.fderiv).trans (congrArg Z (dy H))
  refine ⟨l, W, by simp [l], W0, lreg, Wreg, ?_, ?_, ?_⟩
  · filter_upwards [eqn] with H hH
    have e : v (y H) = v (H (W H)) := by
      simpa [W, hvZ] using congrArg v hH
    have h1 := hZ (y H)
    have h2 : y H = H (W H) - v (y H) • Z (y H) := hH
    have heig : A (Z (y H)) + H (W H) = lam • Z (y H) + v (y H) • W H := by
      dsimp [W] at ⊢
      rw [smul_add]
      change y H = H (w + Z (y H)) - v (y H) • Z (y H) at h2
      linear_combination (norm := abel) -h1 - h2
    refine ⟨?_, by simp [W, hvZ, hn]⟩
    change A (w + Z (y H)) + H (W H) = (lam + v (H (W H))) • (w + Z (y H))
    rw [map_add, hw, add_smul, smul_add lam, ← e, add_assoc]
    simpa only [add_assoc, W] using congrArg (lam • w + ·) heig
  · intro H
    refine ⟨?_, dW H⟩
    have hh := (hasFDerivAt_id (0 : V →L[ℝ] V)).clm_apply
      (Wreg.differentiableAt (by simp)).hasFDerivAt
    simpa [l, W0] using congrArg (fun L : (V →L[ℝ] V) →L[ℝ] ℝ => L H)
      (((v.hasFDerivAt.comp 0 hh).const_add lam).fderiv)
  · intro H K
    have ee : (fun B => fderiv ℝ l B K) =ᶠ[𝓝 0]
        fun B => v (B (fderiv ℝ W B K) + K (W B)) := by
      filter_upwards [Wreg.eventually (by simp)] with B hb
      have hh := (hasFDerivAt_id B).clm_apply (hb.differentiableAt (by simp)).hasFDerivAt
      exact congrArg (fun L : (V →L[ℝ] V) →L[ℝ] ℝ => L K)
        (((v.hasFDerivAt.comp B hh).const_add lam).fderiv)
    have dW' := (Wreg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
    have dl' := (lreg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
    have left := dl'.clm_apply (hasFDerivAt_const K 0)
    have ev := dW'.clm_apply (hasFDerivAt_const K 0)
    have pr := (hasFDerivAt_id (0 : V →L[ℝ] V)).clm_apply ev
    have right := v.hasFDerivAt.comp 0 (pr.add (K.hasFDerivAt.comp 0
      (Wreg.differentiableAt (by simp)).hasFDerivAt))
    simpa [W0, dW, map_add] using congrArg (fun L : (V →L[ℝ] V) →L[ℝ] ℝ => L H)
      (left.fderiv.symm.trans (ee.fderiv_eq.trans right.fderiv))

end EigenpairPerturbation
