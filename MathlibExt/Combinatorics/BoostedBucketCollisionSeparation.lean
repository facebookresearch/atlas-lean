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
# Collision response to positive bucket boosts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses collisions at static addresses. The
two-strength separation and the admissibility of a single-strength alternative are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BoostedBucketCollisionSeparation

/-- **Pooled collision after increasing one address weight by a factor $1+t$.**
Here $q$ is the initial total of squared masses and $x$ the chosen bucket mass in a
normalized directory. Both independent draws use the changed distribution. The other
masses are scaled only by normalization; no outcomes are suppressed by the reader.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes static hash collisions. The controlled
single-bucket intervention and its collision readout are defined here. -/
noncomputable def readout (q x t : ℝ) := (q+t*(2+t)*x^2)/(1+t*x)^2

/-- **Two positive boosts break the single-level collision ambiguity.** Given baseline
collision $0<q\le1$, take two distinct increasing positive boost increments. Two
candidate interior bucket masses have identical boosted collisions at both levels
exactly when they are equal. At just the first level the only other algebraic answer
is a stated fractional-linear transform; it belongs to the open unit interval exactly
under the stated pair of strict inequalities. Realizability of the other buckets is
not assumed for every candidate in that interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses bucket collisions in table lookup. The
positive-boost inverse and one-strength admissibility window are derived here. -/
theorem distinguish (q x y t u : ℝ) (base : 0 < q ∧ q ≤ 1) (mass : 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1)
    (levels : 0 < t ∧ t < u) :
    let A := 2+t-q*t; let D := A+2*t*(2+t)*x; let twin := (2*q-A*x)/D
    ((readout q x t=readout q y t ∧ readout q x u=readout q y u) ↔ x=y) ∧
      (readout q x t=readout q y t ↔ x=y ∨ y=twin) ∧
      (0<twin ∧ twin<1 ↔ A*x<2*q ∧ 2*q<A+(A+2*t*(2+t))*x) := by
  intro A D twin; obtain ⟨pq,lq⟩ := base; obtain ⟨px,lx,py,ly⟩ := mass; obtain ⟨pt,tu⟩ := levels
  have k0 : 0<A := by dsimp [A]; nlinarith only [mul_nonneg pt.le (sub_nonneg.mpr lq)]
  have den : 0<D := by dsimp [D]; positivity
  let f := fun z ↦ (2+z-q*z)*(x+y)+2*z*(2+z)*x*y-2*q
  have factor z (pz : 0<z) : readout q x z=readout q y z ↔ x=y ∨ f z=0 := by
    dsimp only [readout]; rw [div_eq_div_iff (by positivity) (by positivity)]
    have e : (q+z*(2+z)*x^2)*(1+z*y)^2-(q+z*(2+z)*y^2)*(1+z*x)^2=z*(x-y)*f z := by
      dsimp [f]; ring
    rw [←sub_eq_zero,e,mul_assoc,mul_eq_zero]; simp [pz.ne',mul_eq_zero,sub_eq_zero]
  have grow : f t<f u := by
    have one := mul_nonneg (mul_nonneg (sub_nonneg.mpr lq) (add_pos px py).le)
      (sub_nonneg.mpr tu.le)
    have two := mul_pos (mul_pos (mul_pos (sub_pos.mpr tu) px) py) (show 0<2+t+u by linarith)
    dsimp only [f]; nlinarith only [one,two]
  constructor
  · rw [factor t pt,factor u (pt.trans tu)]; grind
  constructor
  · rw [factor t pt]; dsimp only [twin]; rw [eq_div_iff den.ne']; dsimp [f,D,A]; constructor <;>
      rintro (h|h) <;> first | exact .inl h | right; linear_combination h
  · dsimp only [twin]; rw [lt_div_iff₀ den,div_lt_iff₀ den]; dsimp only [D]; constructor <;>
      rintro ⟨h,k⟩ <;> constructor <;> linarith

end MathlibExt.Combinatorics.BoostedBucketCollisionSeparation
