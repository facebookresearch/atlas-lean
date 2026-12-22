/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Single-diversion spill patterns in a three-key ring

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes static hash buckets. The three-route
single-diversion detector and its coupled odds-scale twin are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ThreeRouteSingleSpillTwin

/-- **Unconditioned named masses when exactly one of three routing choices diverts.**
Three keys have positive odds $a,b,c$ of moving to their next ring slot instead of
staying home, independently. Record which key caused the spill only if precisely
one moved. In particular these three probabilities do not in general sum to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers address collisions in static hashing. The
one-diversion readout on a ring of three named buckets is defined here. -/
noncomputable def spill (a b c : ℝ) :=
  let D := (1+a)*(1+b)*(1+c); (a/D,b/D,c/D)

/-- **A single-diversion directory has at most two compatible positive routing laws.**
For three positive odds let $Q$ be the sum of pair products and $R$ their product.
The only alternative multiplies every odd by the positive root of
$Rt^2+(Q+R)t=1$. It coincides with the reference precisely at $Q+2R=1$ and lies
above the reference precisely below that threshold. Both solutions give the same
raw three probabilities; silence is not broken down by number of diversions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses hash buckets for static lookup. The exact
common odds-scale twin and its fold threshold for the single-diversion experiment are derived
here. -/
theorem twin (a b c : ℝ) (pos : 0 < a ∧ 0 < b ∧ 0 < c) :
    let Q := a*b+a*c+b*c; let R := a*b*c; let L := Q+R
    let t := 2/(L+Real.sqrt (L^2+4*R))
    0<t ∧ (t=1 ↔ Q+2*R=1) ∧ (1<t ↔ Q+2*R<1) ∧ ∀ A B C : ℝ,0<A → 0<B → 0<C →
      (spill A B C=spill a b c ↔ (A=a ∧ B=b ∧ C=c) ∨ (A=t*a ∧ B=t*b ∧ C=t*c)) := by
  intro Q R L t; obtain ⟨pa,pb,pc⟩ := pos
  have pr : 0<R := by dsimp [R]; positivity
  have pl : 0<L := by dsimp [L,Q]; positivity
  let v := Real.sqrt (L^2+4*R); have pv : 0≤v := Real.sqrt_nonneg _
  have root := Real.sq_sqrt (show 0≤L^2+4*R by positivity); change v^2=_ at root
  have den : 0<L+v := by linarith
  have pt : 0<t := div_pos (by norm_num) den
  have hit : R*t^2+L*t=1 := by
    change R*(2/(L+v))^2+L*(2/(L+v))=1; field_simp; linear_combination -root
  have factor z : (R*z^2+L*z)-(R*t^2+L*t)=(z-t)*(R*(z+t)+L) := by ring
  have slope z (pz : 0<z) : 0<R*(z+t)+L := by positivity
  have cert z (pz : 0<z) : R*z^2+L*z=1 ↔ z=t := by
    rw [←hit,←sub_eq_zero,factor]
    exact ⟨fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (slope _ pz).ne'),
      fun h ↦ by rw [h]; ring⟩
  have atOne := factor 1; have grow := slope 1 zero_lt_one
  have pivot : R*1^2+L*1=Q+2*R := by dsimp [L]; ring
  refine ⟨pt,?_,?_,?_⟩
  · rw [←pivot,cert 1 zero_lt_one]; exact eq_comm
  · rw [pivot,hit] at atOne; constructor
    · intro h; have k := mul_neg_of_neg_of_pos (sub_neg.mpr h) grow; linarith only [k,atOne]
    · intro h; have k := neg_of_mul_neg_left (show (1-t)*(R*(1+t)+L)<0 by linarith) grow.le
      linarith
  · intro A B C pA pB pC
    let D := (1+a)*(1+b)*(1+c); let E := (1+A)*(1+B)*(1+C); let z := E/D
    have pD : 0<D := by dsimp [D]; positivity
    have pE : 0<E := by dsimp [E]; positivity
    have pz : 0<z := div_pos pE pD
    have test z : (1+z*a)*(1+z*b)*(1+z*c)-z*D=(z-1)*(R*z^2+L*z-1) := by dsimp [D,R,L,Q]; ring
    constructor
    · intro obs; simp only [spill,Prod.mk.injEq] at obs; obtain ⟨x,y,w⟩ := obs
      have recover X Y (h : X/E=Y/D) : X=z*Y := by
        dsimp only [z]; field_simp; linear_combination (div_eq_div_iff pE.ne' pD.ne').mp h
      have aa := recover _ _ x; have bb := recover _ _ y; have cc := recover _ _ w
      have f := test z; rw [←aa,←bb,←cc] at f
      have scale : z*D=E := div_mul_cancel₀ _ pD.ne'
      rw [scale,show (1+A)*(1+B)*(1+C)=E from rfl,sub_self] at f
      rcases mul_eq_zero.mp f.symm with e|e
      · left; have eq := sub_eq_zero.mp e; rw [eq,one_mul] at aa bb cc; exact ⟨aa,bb,cc⟩
      · right; have eq := (cert z pz).mp (sub_eq_zero.mp e); rw [←eq]; exact ⟨aa,bb,cc⟩
    · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
      · rfl
      · have e := test t; rw [hit,sub_self,mul_zero] at e; have eq := sub_eq_zero.mp e
        dsimp [spill]; rw [eq]; change (t*a/(t*D),t*b/(t*D),t*c/(t*D))=(a/D,b/D,c/D); field_simp

end MathlibExt.Combinatorics.ThreeRouteSingleSpillTwin
