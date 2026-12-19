/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic

/-!
# Alternating triple address words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65. Vadhan constructs hash functions from affine maps over a field.
The alternating-composition observations and their singular fibers are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AlternatingTripleAffineAddresses

/-- **The two alternating three-pass affine addresses at one key.** The maps with
slope and intercept $(a,b)$ and $(c,d)$ are applied in opposite palindrome orders.
The two outputs retain their order, but no intermediate key is available.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65. Vadhan defines affine hash functions on fields. The alternating
triple observations are defined here. -/
def triples {F : Type*} [Field F] (a b c d x : F) :=
  (a*(c*(a*x+b)+d)+b,c*(a*(c*x+d)+b)+d)

/-- **A cubic slope gauge and a singular offset line classify competing triples.** Over
a field take different nonzero reference slopes. Two keys, zero and one, suffice.
For each possible common cube-root-of-unity multiplier of the slopes, let $h=1+AC$
and $D=h^2-AC$. If $D$ is nonzero both intercepts are prescribed; otherwise a single
compatibility equation decides whether a whole affine line of intercepts fits.
The criterion also applies in positive characteristic and does not divide by three.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65. Vadhan constructs affine hash families over fields. The
alternating three-pass inverse and its singular offset condition are proved here. -/
theorem fibers {F : Type*} [Field F] [DecidableEq F] (a b c d A B C D : F)
    (sep : a * c * (a - c) ≠ 0) :
    let u := (1+a*c)*b+a*d; let v := c*b+(1+a*c)*d
    let h := 1+A*C; let det := h^2-A*C
    (triples a b c d 0=triples A B C D 0 ∧ triples a b c d 1=triples A B C D 1) ↔
      (∃ z : F,z^3=1 ∧ A=z*a ∧ C=z*c) ∧
      (if det=0 then h*u=A*v ∧ D=(u-h*B)/A
       else B=(h*u-A*v)/det ∧ D=(h*v-C*u)/det) := by
  intro u v h det
  have ac : a*c≠0 := left_ne_zero_of_mul sep
  have an := left_ne_zero_of_mul ac; have cn := right_ne_zero_of_mul ac
  have slopes : (A^2*C=a^2*c ∧ A*C^2=a*c^2) ↔ ∃ z : F,z^3=1 ∧ A=z*a ∧ C=z*c := by
    constructor
    · rintro ⟨p,q⟩; have nz : A*C≠0 := by
        rcases eq_or_ne A 0 with z|z; · simp [z,an,cn] at p
        exact mul_ne_zero z (fun h ↦ by simp [h,an,cn] at p)
      have cr : A*c=C*a := by
        apply mul_left_cancel₀ nz; linear_combination c*p-a*q
      let z := A/a; have za : z*a=A := div_mul_cancel₀ _ an
      have zc : C=z*c := by apply mul_right_cancel₀ an; linear_combination -cr-c*za
      use z; refine ⟨?_,za.symm,zc⟩
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 an) cn)
      rw [← za,zc] at p; linear_combination p
    · rintro ⟨z,unit,za,zc⟩; rw [za,zc]; constructor
      · calc _ = (a^2*c)*z^3 := by ring
             _ = _ := by rw [unit,mul_one]
      · calc _ = (a*c^2)*z^3 := by ring
             _ = _ := by rw [unit,mul_one]
  have data : (triples a b c d 0=triples A B C D 0 ∧ triples a b c d 1=triples A B C D 1) ↔
      (A^2*C=a^2*c ∧ A*C^2=a*c^2) ∧ h*B+A*D=u ∧ C*B+h*D=v := by
    dsimp [triples,h,u,v]; simp only [Prod.mk.injEq]; constructor
    · rintro ⟨⟨p,q⟩,r,s⟩; exact ⟨⟨by linear_combination p-r,by linear_combination q-s⟩,
          by linear_combination -p,by linear_combination -q⟩
    · rintro ⟨⟨p,q⟩,r,s⟩; exact ⟨⟨by linear_combination -r,by linear_combination -s⟩,
          by linear_combination -p-r,by linear_combination -q-s⟩
  rw [data,slopes]; constructor
  · rintro ⟨z,p,q⟩; refine ⟨z,?_⟩; obtain ⟨t,unit,at',_⟩ := z
    have nz : A≠0 := by rw [at']; exact mul_ne_zero (fun h ↦ by simp [h] at unit) an
    by_cases zero : det=0
    · simp only [zero,↓reduceIte]; dsimp only [det] at zero
      exact ⟨by linear_combination B*zero-h*p+A*q,(eq_div_iff nz).mpr (by linear_combination p)⟩
    · simp only [zero,↓reduceIte]; dsimp only [det]
      exact ⟨(eq_div_iff zero).mpr (by linear_combination h*p-A*q),
        (eq_div_iff zero).mpr (by linear_combination h*q-C*p)⟩
  · rintro ⟨z,cond⟩; refine ⟨z,?_⟩; obtain ⟨t,unit,at',_⟩ := z
    have nz : A≠0 := by rw [at']; exact mul_ne_zero (fun h ↦ by simp [h] at unit) an
    by_cases zero : det=0
    · simp only [zero,↓reduceIte] at cond; obtain ⟨e,d⟩ := cond; have p := (eq_div_iff nz).mp d
      dsimp only [det] at zero; refine ⟨by linear_combination p,?_⟩
      apply mul_left_cancel₀ nz; linear_combination h*p+e-B*zero
    · simp only [zero,↓reduceIte] at cond; obtain ⟨r,s⟩ := cond
      have p := (eq_div_iff zero).mp r; have q := (eq_div_iff zero).mp s
      constructor <;> apply mul_right_cancel₀ zero <;> dsimp only [det] at *
      · linear_combination h*p+A*q
      · linear_combination C*p+h*q

end MathlibExt.Combinatorics.AlternatingTripleAffineAddresses
