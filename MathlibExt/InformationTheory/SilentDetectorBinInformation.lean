/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Two timing bins retain rate information when a detector can be silently inactive.**
An exponential event of rate $r>0$ is timed only if an independent detector is active with
unknown probability $0<p<1$. Report the first or second bin of width $h>0$, or report nothing
after time $2h$. Put $z=e^{-rh}$. The binary report of any hit has zero rate information
after allowance for unknown activity. Keeping the bin label instead gives information
$ph^2z(1-z)/(1+z)$. Both statements minimize the directional Fisher information over the
activity perturbation at fixed unit rate perturbation, with the same unique minimizing slope.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, poses testing for exponential laws with distinct
rates. Proved here: the two-bin information retained with an unknown active fraction.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem silent_detector_bin_information (r h p : ℝ) (rp : 0 < r) (hp : 0 < h)
    (pp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let z := exp (-r*h); let u := p*(1-z); let v := u*z; let w := 1-u-v
    let F := fun t b : ℝ => (p+b*t)*(1-exp (-(r+t)*h))
    let L := fun t b : ℝ => F t b*exp (-(r+t)*h)
    let d := fun b => deriv (fun t => F t b) 0; let e := fun b => deriv (fun t => L t b) 0
    let C := fun b => (d b+e b)^2/(u+v)+(d b+e b)^2/w
    let I := fun b => (d b)^2/u+(e b)^2/v+(d b+e b)^2/w
    let b₀ := -2*p*h*z^2/(1-z^2); let J := p*h^2*z*(1-z)/(1+z)
    0<J ∧ C b₀=0 ∧ I b₀=J ∧ ∀ b,C b=(b-b₀)^2*(1-z^2)^2/((u+v)*w) ∧
      I b-C b=J ∧ I b₀≤I b ∧ (I b=I b₀ ↔ b=b₀) := by
  intro z u v w F L d e C I b₀ J
  have zp : 0<z := exp_pos _
  have zl : z<1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos rp) hp)
  have zm := sub_pos.mpr zl; have zs : 0<1+z := by positivity
  have fac : 1-z^2=(1-z)*(1+z) := by ring
  have zz : 0<1-z^2 := fac ▸ mul_pos zm zs
  have up : 0<u := mul_pos pp.1 zm; have vp : 0<v := mul_pos up zp
  have mass : u+v=p*(1-z^2) := by dsimp only [u,v]; ring
  have wp : 0<w := by dsimp only [w]; nlinarith only [mass,pp.2,mul_pos pp.1 (sq_pos_of_pos zp)]
  have uv := add_pos up vp
  have dz : HasDerivAt (fun t : ℝ => exp (-(r+t)*h)) (-z*h) 0 := by
    convert (((((hasDerivAt_id (0:ℝ)).const_add r).neg).mul_const h).exp) using 1 <;> simp [z]
  have ff b : HasDerivAt (fun t => F t b) (b*(1-z)+p*h*z) 0 := by
    have lin : HasDerivAt (fun t : ℝ => p+b*t) b 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).const_mul b).const_add p)
    change HasDerivAt ((fun t : ℝ => p+b*t)*(fun t => 1-exp (-(r+t)*h))) _ 0
    convert (lin.mul (dz.const_sub 1)) using 1; simp [z]; ring
  have dd b : d b=b*(1-z)+p*h*z := (ff b).deriv
  have ee b : e b=d b*z-u*h*z := by
    rw [dd]; change deriv ((fun t : ℝ => F t b)*(fun t => exp (-(r+t)*h))) 0=_
    rw [((ff b).mul dz).deriv]; simp [F,u,z]; ring
  have total b : d b+e b=(b-b₀)*(1-z^2) := by
    rw [ee,dd]; dsimp only [b₀,u]; field_simp [zz.ne']; ring
  have any b : C b=(b-b₀)^2*(1-z^2)^2/((u+v)*w) := by
    dsimp only [C]; rw [total]; field_simp [uv.ne',wp.ne']; dsimp only [w]; ring
  have info b : I b-C b=J := by
    dsimp only [I,C]; rw [ee]; dsimp only [J,v,u]; have pp0 := pp.1.ne'
    have m : p*(1-z)+p*(1-z)*z=p*(1-z)*(1+z) := by ring
    rw [m]; field_simp [pp0,zm.ne',zp.ne',zs.ne',wp.ne']; ring
  have zero : C b₀=0 := by rw [any]; simp
  have best : I b₀=J := by linarith only [info b₀,zero]
  refine ⟨div_pos (mul_pos (mul_pos (mul_pos pp.1 (sq_pos_of_pos hp)) zp) zm) zs,
    zero,best,?_⟩; intro b
  have denom := mul_pos uv wp; have pos := sq_pos_of_pos zz
  have nonneg : 0≤C b := any b ▸ div_nonneg (mul_nonneg (sq_nonneg _) pos.le) denom.le
  refine ⟨any b,info b,by linarith only [info b,best,nonneg],?_⟩
  constructor
  · intro eq; have k : C b=0 := by linarith only [eq,best,info b]
    rw [any] at k; exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp ((div_eq_zero_iff.mp k).resolve_right denom.ne')).resolve_right pos.ne'))
  · rintro rfl; rfl

end InformationTheory
