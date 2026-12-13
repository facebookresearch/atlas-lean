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
# Peak excess in a returning four-link hybrid

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, hybrid argument, p. 226. Vadhan telescopes differences along a hybrid sequence. The
squared-increment budget and extremal intermediate peak are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.FourLinkHybridPeakEnvelope

/-- **Squared change budget for three hidden excesses of a four-link returning hybrid.**
The endpoint excess is zero at both ends. Interior readings $x,y,z$ are relative to
the common endpoint; their sum is a separate observation. This score penalizes the
four changes, not the magnitudes of the readings themselves.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, hybrid argument, p. 226. Vadhan telescopes acceptance differences over hybrids. This
quadratic variation budget on a returning segment is defined here. -/
def energy (x y z : ℝ) := x^2+(y-x)^2+(z-y)^2+z^2

/-- **A returning four-link hybrid has two competing sharp peak envelopes.** Given
three intermediate excess readings of sum $s$ and squared-change budget $E\ge s^2/5$,
compute their greatest attainable maximum. A middle peak is optimal exactly when
$s/10$ exceeds or equals the difference between the two slack radii stated below.
The levels are signed real excesses, without probability clipping. Both component
bounds are attained even when the energy ellipse degenerates to one point.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, hybrid argument, p. 226. Vadhan studies differences along a hybrid sequence. The
energy-and-sum peak problem and the middle-versus-flank crossover are derived here. -/
theorem peak (s E : ℝ) (feasible : s ^ 2 / 5 ≤ E) :
    let v := E-s^2/5; let a := Real.sqrt (3*v/10); let b := Real.sqrt (v/5)
    let side := 3*s/10+a; let mid := 2*s/5+b
    let fit := fun x y z ↦ x+y+z=s ∧ energy x y z≤E
    IsGreatest {w | ∃ x y z,fit x y z ∧ w=max x (max y z)} (max side mid) ∧
      ((∃ x y z,fit x y z ∧ y=max side mid) ↔ a-b≤s/10) := by
  intro v a b side mid fit; have pv : 0≤v := sub_nonneg.mpr feasible
  have pa : 0≤a := Real.sqrt_nonneg _; have pb : 0≤b := Real.sqrt_nonneg _
  have aa : a^2=3*v/10 := Real.sq_sqrt (by positivity)
  have bb : b^2=v/5 := Real.sq_sqrt (by positivity)
  have form x y z (sum : x+y+z=s) : energy x y z=s^2/5+5*(y-2*s/5)^2+(x-z)^2 := by
    rw [←sum]; dsimp [energy]; ring
  have smaller (x y : ℝ) (hy : 0≤y) (h : x^2≤y^2) : x≤y := by
    by_contra! k; nlinarith only [h,mul_pos (sub_pos.mpr k) (by linarith : 0<x+y)]
  have bounds x y z (h : fit x y z) : x≤side ∧ y≤mid ∧ z≤side := by
    obtain ⟨sum,bound⟩ := h; rw [form _ _ _ sum] at bound
    have M : y-2*s/5≤b := smaller _ _ pb (by
      dsimp [v] at bb; nlinarith only [bb,bound,sq_nonneg (x-z)])
    have flank (x y z : ℝ) (sum : x+y+z=s) (h : s^2/5+5*(y-2*s/5)^2+(x-z)^2≤E) : x≤side := by
      have key : 3*(5*(y-2*s/5)^2+(x-z)^2)/10-(x-3*s/10)^2=
          (5*(y-2*s/5)+(x-z))^2/20 := by rw [←sum]; ring
      have k := smaller (x-3*s/10) a pa (by
        dsimp [v] at aa; nlinarith only [aa,key,h,sq_nonneg (5*(y-2*s/5)+(x-z))])
      dsimp [side]; linarith
    refine ⟨flank _ _ _ sum bound,by dsimp [mid]; linarith,flank z y x (by linarith) ?_⟩
    nlinarith only [bound]
  let y := 2*s/5-a/3; let x := side; let z := s-x-y
  have A : fit x y z := by
    refine ⟨by dsimp [z]; ring,?_⟩; dsimp [energy,z,x,y,side]; dsimp [v] at aa; nlinarith only [aa]
  let Y := mid; let X := (s-Y)/2
  have B : fit X Y X := by
    refine ⟨by dsimp [X]; ring,?_⟩; dsimp [X,Y,mid,energy]; dsimp [v] at bb; nlinarith only [bb]
  have cap x y z (h : fit x y z) : max x (max y z)≤max side mid := by
    obtain ⟨p,q,r⟩ := bounds _ _ _ h
    exact max_le (p.trans (le_max_left ..))
      (max_le (q.trans (le_max_right ..)) (r.trans (le_max_left ..)))
  constructor
  · refine ⟨?_,?_⟩
    · by_cases l : mid≤side
      · exact ⟨x,y,z,A,le_antisymm (by rw [max_eq_left l]; exact le_max_left ..) (cap _ _ _ A)⟩
      · refine ⟨X,Y,X,B,le_antisymm ?_ (cap _ _ _ B)⟩
        rw [max_eq_right (le_of_not_ge l)]; exact (le_max_left Y X).trans (le_max_right ..)
    · rintro _ ⟨i,j,k,h,rfl⟩; exact cap _ _ _ h
  · constructor
    · rintro ⟨i,j,k,h,e⟩; have m := (bounds _ _ _ h).2.1; rw [e] at m
      have f := (le_max_left side mid).trans m; dsimp only [side,mid] at f; linarith
    · intro h; refine ⟨X,Y,X,B,(max_eq_right ?_).symm⟩; dsimp only [Y,side,mid]; linarith

end MathlibExt.Probability.FourLinkHybridPeakEnvelope
