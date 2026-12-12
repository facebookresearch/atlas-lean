/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Four ordered bucket loads with hidden tolls

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers static bucket addresses. The one-parameter
family of four-bucket fits with label-dependent charges is derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.FourBucketTollContinuum

/-- **Six pair scores for four increasing centered loads and four arbitrary tolls.**
Use zero, $a$, $a+b$ and $a+b+c$ as the centered load levels. A pair reports its load
product plus the sum of its two tolls. Record pairs in the order 01, 02, 03, 12, 13,
23. Centering the first load entails no restriction when the four tolls are free.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan studies bucket addresses. The product-plus-tolls
readout of four ordered levels is defined here. -/
def six (a b c h i j k : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (h+i,h+j,h+k,a*(a+b)+i+j,a*(a+b+c)+i+k,(a+b)*(a+b+c)+j+k)

/-- **Every positive first spacing produces one and only one four-bucket fit.** For
strictly positive reference spacings and any positive new first spacing $t$, the final
spacing is $ac/t$, and the middle spacing is the positive quadratic root below. The
six unchanged observations uniquely prescribe all four new tolls. Thus the arbitrary
positive first spacing parametrizes a genuine continuum of increasing centered fits,
even with the original bucket order known and every distinct pair observed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers collisions at fixed bucket addresses. The
ordered four-level ambiguity and its explicit parametrization are derived here. -/
theorem fits (a b c h i j k t : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pt : 0 < t) :
    let v := a*c/t; let L := t+v; let K := b*(a+b+c)
    let u := (Real.sqrt (L^2+4*K)-L)/2; let w := (t*(t+u)-a*(a+b))/2
    0<u ∧ 0<v ∧ ∀ B C H I J K' : ℝ,0<B → 0<C →
      (six a b c h i j k=six t B C H I J K' ↔
        B=u ∧ C=v ∧ H=h+w ∧ I=i-w ∧ J=j-w ∧ K'=k-w) := by
  intro v L K u w
  have pv : 0<v := div_pos (mul_pos pa pc) pt
  have pl : 0<L := add_pos pt pv; have pk : 0<K := mul_pos pb (add_pos (add_pos pa pb) pc)
  have sq := Real.sq_sqrt (show 0≤L^2+4*K by positivity)
  have gt : L<Real.sqrt (L^2+4*K) := by
    by_contra! z; nlinarith only [sq,pk,mul_nonneg (sub_nonneg.mpr z)
      (add_nonneg pl.le (Real.sqrt_nonneg (L^2+4*K)))]
  have pu : 0<u := by dsimp [u]; linarith only [gt]
  have quad : u*(u+L)=K := by dsimp [u]; nlinarith only [sq]
  have vert : t*v=a*c := by dsimp [v]; field_simp
  refine ⟨pu,pv,?_⟩; intro B C H I J K' pB _
  constructor
  · intro eq; simp only [six,Prod.mk.injEq] at eq; obtain ⟨s1,s2,s3,s4,s5,s6⟩ := eq
    have z : t*C=a*c := by linear_combination s4+s3-s5-s2
    have cv : C=v := mul_left_cancel₀ pt.ne' (z.trans vert.symm); subst C
    have middle : B*(B+L)=K := by dsimp only [L,K]; linear_combination s5+s2-s6-s1
    have factor : (B-u)*(B+u+L)=0 := by linear_combination middle-quad
    have bu := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right
       (add_pos (add_pos pB pu) pl).ne')
    subst B; dsimp only [w]; exact ⟨rfl,rfl,by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; dsimp only [L,K] at quad
    simp only [six,Prod.mk.injEq,w]; refine ⟨by ring,by ring,by ring,by ring,?_,?_⟩
    · linear_combination -vert
    · linear_combination -quad-vert

end MathlibExt.Combinatorics.FourBucketTollContinuum
