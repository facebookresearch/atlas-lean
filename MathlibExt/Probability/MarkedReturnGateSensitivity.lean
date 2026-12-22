/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sensitivity of a marked retry transition

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walks by transition probabilities. The
retry detector and its sharp lower sensitivity are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.MarkedReturnGateSensitivity

/-- **Early exit bins and a detected four-step retry of a checkpoint walk.** The first
checkpoint advances with chance $a$. At the second, exit with chance $b$, return to the
first with chance $c$, or stay. Starting at the first, record raw two- and three-step
exit masses. Also retain the joint mass of a four-step exit and a detected return on
that path. A return is detected with chance $d$ and there are no false positives.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walks by transition weights. The short
exit and tagged-return experiment is defined here. -/
def bins (a b c d : ℝ) := (a*b,a*b*(2-a-b-c),a*b*(a*c)*d)

/-- **Equal advance and total departure chances minimize compatible sensitivity.**
Assume $0<a<1$, $b>0$, $c>0$, $b+c<1$ and $0<d\le1$. Put $s=a+b+c$, $p=ab$,
$k=acd$ and $D(x)=x(s-x)-p$. Call $(x,y,z,e)$ a fit if $0<x<1$, $y>0$, $z>0$,
$y+z<1$, $0<e\le1$ and `bins x y z e = bins a b c d`. Then $(x,y,z,e)$ is a fit
exactly when $0<x<1$, $s-x<1$, $D(x)\ge k$, $y=p/x$, $z=s-x-p/x$ and $e=k/D(x)$.
The least $e$ over all fits is $k/D(s/2)$, and a fit has $e=k/D(s/2)$ exactly when
$x=s/2$. The marked mass is not conditioned on an exit being observed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents random walks by transition matrices.
The parameter interval and sharp sensitivity floor of the retry detector are proved here. -/
theorem floor (a b c d : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b) (hc : 0 < c)
    (hold : b + c < 1) (hd : 0 < d ∧ d ≤ 1) :
    let p := a*b; let s := a+b+c; let k := a*c*d
    let den := fun x : ℝ ↦ x*(s-x)-p; let mid := s/2; let low := k/den mid
    let fit := fun x y z e ↦ 0<x ∧ x<1 ∧ 0<y ∧ 0<z ∧ y+z<1 ∧ 0<e ∧ e≤1 ∧ bins x y z e=bins a b c d
    (∀ x y z e,fit x y z e ↔ 0<x ∧ x<1 ∧ s-x<1 ∧ k≤den x ∧
      y=p/x ∧ z=s-x-y ∧ e=k/den x) ∧
      IsLeast {e | ∃ x y z,fit x y z e} low ∧ ∀ x y z e,fit x y z e → (e=low ↔ x=mid) := by
  intro p s k den mid low fit
  have pp : 0<p := mul_pos ha.1 hb; have pk : 0<k := mul_pos (mul_pos ha.1 hc) hd.1
  have peak x : den mid-den x=(x-mid)^2 := by dsimp [den,mid]; ring
  have kk : k≤den mid := by
    have z := peak a; dsimp only [den,s,p,k] at *; nlinarith only [z,sq_nonneg (a-mid),
      mul_nonneg (mul_pos ha.1 hc).le (sub_nonneg.mpr hd.2)]
  have pm : 0<mid ∧ mid<1 := by dsimp [mid,s]; constructor <;> linarith
  have formula x y z e : fit x y z e ↔ 0<x ∧ x<1 ∧ s-x<1 ∧ k≤den x ∧
      y=p/x ∧ z=s-x-y ∧ e=k/den x := by
    constructor
    · rintro ⟨px,ub,py,pz,limit,pe,cap,obs⟩; simp only [bins,Prod.mk.injEq] at obs
      obtain ⟨h,j,w⟩ := obs; change x*y=p at h; rw [h] at j w
      have same : 2-x-y-z=2-a-b-c := mul_left_cancel₀ pp.ne' j
      have K : x*z*e=k := by
        apply mul_left_cancel₀ pp.ne'; dsimp only [k,p] at *; linear_combination w
      have dx : den x=x*z := by dsimp [den,s]; linear_combination x*same+h
      have le : k≤x*z := by nlinarith only [K,mul_nonneg (mul_pos px pz).le (sub_nonneg.mpr cap)]
      rw [dx]; exact ⟨px,ub,by dsimp [s]; linarith,le,
        (eq_div_iff px.ne').mpr (by linear_combination h),
        by dsimp [s]; linarith only [same],
        (eq_div_iff (mul_pos px pz).ne').mpr (by linear_combination K)⟩
    · rintro ⟨px,ub,limit,cap,ey,ez,ee⟩; have pd := lt_of_lt_of_le pk cap
      have xy := (eq_div_iff px.ne').mp ey; have ek := (eq_div_iff pd.ne').mp ee
      have xz : x*z=den x := by dsimp [den]; linear_combination x*ez-xy
      refine ⟨px,ub,by rw [ey]; exact div_pos pp px,(mul_pos_iff_of_pos_left px).mp (xz ▸ pd),
        by linarith only [ez,limit],by rw [ee]; exact div_pos pk pd,
        by rw [ee]; exact (div_le_one pd).mpr cap,?_⟩
      simp only [bins,Prod.mk.injEq]; dsimp only [s] at ez; dsimp only [p] at xy
      have X : x*y=a*b := by linarith only [xy]
      rw [X,xz]; exact ⟨rfl,by rw [ez]; ring,by dsimp [k] at ek; linear_combination a*b*ek⟩
  have compare x y z e (h : fit x y z e) : low≤e ∧ (e=low ↔ x=mid) := by
    obtain ⟨_,_,_,kx,_,_,ee⟩ := (formula ..).mp h
    have dx := lt_of_lt_of_le pk kx; have dm := lt_of_lt_of_le pk kk
    have eq := peak x; rw [ee]; dsimp only [low]; constructor
    · apply div_le_div_of_nonneg_left pk.le dx; nlinarith only [eq,sq_nonneg (x-mid)]
    · constructor
      · intro z; have E := (div_eq_div_iff dx.ne' dm.ne').mp z
        have D := mul_left_cancel₀ pk.ne' E; nlinarith only [D,eq,sq_nonneg (x-mid)]
      · rintro rfl; rfl
  exact ⟨formula,⟨⟨mid,p/mid,s-mid-p/mid,(formula ..).mpr
      ⟨pm.1,pm.2,by dsimp [mid] at *; linarith,kk,rfl,rfl,rfl⟩⟩,
    fun e ⟨x,y,z,h⟩ ↦ (compare x y z e h).1⟩,fun x y z e h ↦ (compare x y z e h).2⟩

end MathlibExt.Probability.MarkedReturnGateSensitivity
