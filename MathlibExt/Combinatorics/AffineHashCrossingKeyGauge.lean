/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-!
# Affine hash families from crossing keys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65. Vadhan constructs hashes from a slope and an intercept. The
blind comparison experiment and its identifiable parameters are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AffineHashCrossingKeyGauge
variable {F I : Type*} [Field F]

/-- **Value of a named affine hash at a key.** Its two coefficient tables give the
slope and the intercept, respectively; equality of values at a key is an observable
collision even when the values themselves are not visible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65. Vadhan constructs hashes with two field parameters. The
collision-only observation setting is defined here. -/
def value (s b : I → F) (i : I) (x : F) := s i*x+b i

/-- **Two nonparallel anchor hashes calibrate every map meeting them at distinct keys.**
Over a field fix anchor rows $i,j$ of different slopes in both candidate families and
the reference crossing key $z$. For each other row supply two distinct keys where it
meets the respective anchors in the reference family. The comparison family has all
the specified collisions precisely when it multiplies all reference outputs by one
nonzero scalar and adds the same affine function of the input to every row. No
observations of numerical output values are required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65. Vadhan represents hashes by affine lines. The crossing-key
identification criterion is proved here. -/
theorem calibrate (s b S B : I → F) (i j : I) (z : F) (x y : I → F)
    (sl : s i ≠ s j) (SL : S i ≠ S j) (meet : value s b i z = value s b j z)
    (anchors : ∀ k, k ≠ i → k ≠ j → x k ≠ y k ∧ value s b k (x k) = value s b i (x k) ∧
      value s b k (y k) = value s b j (y k)) :
    (value S B i z = value S B j z ∧ ∀ k, k ≠ i → k ≠ j →
      value S B k (x k) = value S B i (x k) ∧ value S B k (y k) = value S B j (y k)) ↔
      ∃ a d e : F, a ≠ 0 ∧ ∀ k, S k=a*s k+d ∧ B k=a*b k+e := by
  constructor
  · rintro ⟨hit,all⟩; let a := (S i-S j)/(s i-s j); let d := S i-a*s i; let e := B i-a*b i
    have scale : a*(s i-s j)=S i-S j := div_mul_cancel₀ _ (sub_ne_zero.mpr sl)
    have sj : S j=a*s j+d := by dsimp [d]; linear_combination scale
    have bj : B j=a*b j+e := by
      dsimp only [value] at meet hit; dsimp [e]; linear_combination -hit+a*meet-z*scale
    refine ⟨a,d,e,div_ne_zero (sub_ne_zero.mpr SL) (sub_ne_zero.mpr sl),?_⟩
    intro k; by_cases ki : k=i
    · subst k; dsimp only [d,e]; constructor <;> ring
    by_cases kj : k=j
    · subst k; exact ⟨sj,bj⟩
    obtain ⟨xy,l,r⟩ := anchors k ki kj; obtain ⟨L,R⟩ := all k ki kj
    dsimp only [value] at l r L R
    have atX : (S k-a*s k-d)*x k+(B k-a*b k-e)=0 := by
      dsimp only [d,e]; linear_combination L-a*l
    have atY : (S k-a*s k-d)*y k+(B k-a*b k-e)=0 := by
      linear_combination R-a*r+y k*sj+bj
    have zero : S k-a*s k-d=0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr xy); linear_combination atX-atY
    constructor
    · linear_combination zero
    · linear_combination atX-x k*zero
  · rintro ⟨a,d,e,_,eq⟩; have f k t : value S B k t=a*value s b k t+d*t+e := by
      obtain ⟨u,v⟩ := eq k; simp only [value,u,v]; ring
    refine ⟨by rw [f,f,meet],?_⟩; intro k ki kj; obtain ⟨_,u,v⟩ := anchors k ki kj
    exact ⟨by rw [f,f,u],by rw [f,f,v]⟩

end MathlibExt.Combinatorics.AffineHashCrossingKeyGauge
