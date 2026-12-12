/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Filter
open scoped Topology

/-- **Mixed factorial cumulants separate a shared gamma count component from both backgrounds.**
Suppose the joint log factorial generating function near zero has an additive background
for each detector and a shared term $-k\log(1-au-bv)$, with $a,b,k>0$. The mixed second
cumulant and the two mixed third cumulants recover the positive loadings and the shape.
The pure background cumulants do not enter the answer.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.1, p. 235, asks about different factor laws in product
spaces. Identification of the shared component after adding independent count backgrounds is
proved here. -/
theorem mixed_gamma_count_calibration (U V : ℝ → ℝ) (du : Differentiable ℝ U)
    (k a b : ℝ) (pk : 0 < k) (pa : 0 < a) (pb : 0 < b) :
    let D := fun u v : ℝ => 1-a*u-b*v
    let L := fun u v : ℝ => U u+V v-k*log (D u v)
    let C := fun u v : ℝ => deriv (fun y => deriv (fun x => L x y) u) v
    let c := C 0 0; let l := deriv (fun x => C x 0) 0; let r := deriv (C 0) 0
    0<c ∧ l/(2*c)=a ∧ r/(2*c)=b ∧ 4*c^3/(l*r)=k := by
  intro D L C c l r
  have dx u v : HasDerivAt (fun x => D x v) (-a) u := by
    have h := ((hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id u).const_mul a)).sub_const (b*v)
    convert h using 1 <;> simp [D]
  have dy u v : HasDerivAt (D u) (-b) v := by
    convert (hasDerivAt_const v (1-a*u)).sub ((hasDerivAt_id v).const_mul b) using 1
    · funext x; rfl
    · simp
  have raw u v (nz : D u v≠0) : deriv (fun x => L x v) u=deriv U u+k*a/D u v := by
    have g := (((du u).hasDerivAt.add_const (V v)).sub (((dx u v).log nz).const_mul k)).deriv
    convert g using 1; ring
  have curv u v (nz : D u v≠0) : C u v=k*a*b/(D u v)^2 := by
    have localEq : (fun y => deriv (fun x => L x y) u) =ᶠ[𝓝 v] (fun y => deriv U u+k*a/D u y) :=
      ((dy u v).continuousAt.eventually_ne nz).mono (fun y hy => raw u y hy)
    have h := (hasDerivAt_const v (k*a)).div (dy u v) nz
    have g := ((hasDerivAt_const v (deriv U u)).add h).deriv
    dsimp only [C]; rw [localEq.deriv_eq]; convert g using 1; ring
  have d0 : D 0 0=1 := by simp [D]
  have nz : D 0 0≠0 := d0 ▸ one_ne_zero
  have c0 : c=k*a*b := by dsimp only [c]; rw [curv _ _ nz,d0]; ring
  have dir (F H : ℝ → ℝ) (v : ℝ) (eq : F 0=1) (g : HasDerivAt F (-v) 0)
      (hx : ∀ x,F x≠0 → H x=k*a*b/(F x)^2) : deriv H 0=2*k*a*b*v := by
    have nF : F 0≠0 := eq ▸ one_ne_zero
    have h := (g.continuousAt.eventually_ne nF).mono (fun x ne => hx x ne)
    have z := ((hasDerivAt_const 0 (k*a*b)).div (g.pow 2) (pow_ne_zero _ nF)).deriv
    rw [Filter.EventuallyEq.deriv_eq h]; convert z using 1; dsimp; rw [eq]; ring
  have left : l=2*k*a*b*a := dir (fun x => D x 0) _ a d0 (dx 0 0) (fun x ne => curv x 0 ne)
  have right : r=2*k*a*b*b := dir (D 0) _ b d0 (dy 0 0) (fun x ne => curv 0 x ne)
  rw [c0,left,right]; refine ⟨mul_pos (mul_pos pk pa) pb,?_,?_,?_⟩ <;>
    field_simp [pk.ne',pa.ne',pb.ne']; ring

end MathlibExt.Probability
