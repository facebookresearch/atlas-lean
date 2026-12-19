/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

private theorem segmentDerivs (u v e d x : ℝ) (pos : 0 < u * x + v) (time : 0 < e * x + d) :
    let C := fun y => u*y+v; let T := fun y => e*y+d
    let S := fun y => C y*(log (C y)-log (T y))
    let G := fun y => u*(log (C y)-log (T y))+u-e*C y/T y
    HasDerivAt S (G x) x ∧ HasDerivAt G ((u*T x-e*C x)^2/(C x*(T x)^2)) x := by
  intro C T S G
  have c : HasDerivAt C u x := by simpa [C] using ((hasDerivAt_id x).const_mul u).add_const v
  have t : HasDerivAt T e x := by simpa [T] using ((hasDerivAt_id x).const_mul e).add_const d
  have p := (c.log pos.ne').sub (t.log time.ne')
  have nz : C x≠0 := pos.ne'; have nt : T x≠0 := time.ne'
  constructor
  · convert c.mul p using 1; dsimp only [G,Pi.sub_apply]; field_simp [nz,nt]; ring
  · convert ((p.const_mul u).add_const u).sub ((c.const_mul e).div t time.ne') using 1
    field_simp [nz,nt]

/-- **A profiled two-rate Poisson split cannot peak inside a nonflat affine exposure run.**
At exposure $x$ let the cumulative count be $ux+v$; the totals are $T,N$. In a closed
search interval strictly inside $(0,T)$ suppose both fitted segments have positive
counts. The profiled log likelihood, up to terms independent of $x$, has second
derivative $v^2/((ux+v)x^2)+(uT+v-N)^2/((N-ux-v)(T-x)^2)$. Every interior split is
strictly worse than an endpoint unless the cumulative line goes from the origin to the
overall total, in which case the profile is constant on the interval.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 10.49, p. 320, defines entropy from the difference between
the mean of the logarithmic convex function and its value at the mean. The strictness criterion
for the profiled two-rate Poisson split score on a linear count-versus-exposure run is proved
here. -/
theorem affine_exposure_split (T N u v l h : ℝ) (lh : l < h) (pl : 0 < l) (ht : h < T)
    (counts : ∀ x ∈ Icc l h, 0 < u * x + v ∧ u * x + v < N) :
    let C := fun x => u*x+v
    let L := fun x => C x*(log (C x)-log x)+(N-C x)*(log (N-C x)-log (T-x))
    (∀ x∈Ioo l h,deriv (deriv L) x=v^2/(C x*x^2)+(u*T+v-N)^2/((N-C x)*(T-x)^2)) ∧
      (v=0 ∧ u*T=N → ∀ x∈Icc l h,L x=N*log u) ∧
      (¬(v=0 ∧ u*T=N) → ∀ x∈Ioo l h,L x<max (L l) (L h)) := by
  intro C L
  let R := fun x => u*(log (C x)-log x)+u-C x/x+
    ((-u)*(log (N-C x)-log (T-x))-u+(N-C x)/(T-x))
  have parts x (hx : x∈Icc l h) : HasDerivAt L (R x) x ∧ HasDerivAt R
      (v^2/(C x*x^2)+(u*T+v-N)^2/((N-C x)*(T-x)^2)) x := by
    have px := pl.trans_le hx.1; have rem := sub_pos.mpr (hx.2.trans_lt ht)
    have one := segmentDerivs u v 1 0 x (counts _ hx).1 (by simpa using px)
    have two := segmentDerivs (-u) (N-v) (-1) T x (by linarith only [(counts _ hx).2])
      (by linarith only [rem])
    have c : ∀ y,-u*y+(N-v)=N-C y := fun y => by dsimp only [C]; ring
    have t : ∀ y,(-1:ℝ)*y+T=T-y := fun y => by ring
    constructor
    · convert one.1.add two.1 using 1
      · funext y; dsimp only [L,Pi.add_apply]; rw [c y,t y]; simp [C]
      · dsimp only [R]; rw [c x,t x]; simp; ring
    · convert one.2.add two.2 using 1
      · funext y; dsimp only [R,Pi.add_apply]; rw [c y,t y]; simp; ring
      · dsimp only; rw [c x,t x]; simp; dsimp only [C]; ring
  have second x (hx : x∈Ioo l h) : deriv (deriv L) x=
      v^2/(C x*x^2)+(u*T+v-N)^2/((N-C x)*(T-x)^2) := by
    have eq : deriv L =ᶠ[nhds x] R := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (parts y ⟨hy.1.le,hy.2.le⟩).1.deriv
    exact eq.deriv_eq.trans (parts _ ⟨hx.1.le,hx.2.le⟩).2.deriv
  refine ⟨second,?_,?_⟩
  · rintro ⟨rfl,hN⟩ x hx; have px := pl.trans_le hx.1; have pos := (counts _ hx).1
    have pu : 0<u := by by_contra! ne; nlinarith only [mul_nonpos_of_nonpos_of_nonneg ne px.le,pos]
    have rem := sub_pos.mpr (hx.2.trans_lt ht); dsimp only [L,C]; rw [add_zero,←hN,
      show u*T-u*x=u*(T-x) by ring,log_mul pu.ne' px.ne',log_mul pu.ne' rem.ne']; ring
  · intro ne x hx
    have convex : StrictConvexOn ℝ (Icc l h) L := strictConvexOn_of_deriv2_pos (convex_Icc ..)
      (fun y hy => (parts y hy).1.continuousAt.continuousWithinAt) (by
        intro y hy; rw [interior_Icc] at hy; change 0<deriv (deriv L) y; rw [second y hy]
        obtain ⟨a,b⟩ := counts y ⟨hy.1.le,hy.2.le⟩
        have p1 := pl.trans hy.1; have p2 := sub_pos.mpr (hy.2.trans ht)
        have d1 : 0<C y*y^2 := mul_pos a (sq_pos_of_pos p1)
        have d2 : 0<(N-C y)*(T-y)^2 := mul_pos (sub_pos.mpr b) (sq_pos_of_pos p2)
        by_cases z : v=0
        · have nz : u*T+v-N≠0 := by intro e; exact ne ⟨z,by linarith only [z,e]⟩
          exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) d1.le)
            (div_pos (sq_pos_of_ne_zero nz) d2)
        · exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero z) d1)
            (div_nonneg (sq_nonneg _) d2.le))
    let a := (h-x)/(h-l); let b := (x-l)/(h-l); have den := sub_pos.mpr lh
    have pa : 0<a := div_pos (sub_pos.mpr hx.2) den; have pb : 0<b := div_pos (sub_pos.mpr hx.1) den
    have ab : a+b=1 := by dsimp only [a,b]; field_simp; ring
    have val : a*l+b*h=x := by dsimp only [a,b]; field_simp; ring
    have e := convex.2 (show l∈Icc l h from ⟨le_rfl,lh.le⟩)
      (show h∈Icc l h from ⟨lh.le,le_rfl⟩) lh.ne pa pb ab
    simp only [smul_eq_mul,val] at e
    have ub := add_le_add (mul_le_mul_of_nonneg_left (le_max_left (L l) (L h)) pa.le)
      (mul_le_mul_of_nonneg_left (le_max_right (L l) (L h)) pb.le)
    rw [←add_mul,ab,one_mul] at ub; exact e.trans_le ub

end MathlibExt.Probability
