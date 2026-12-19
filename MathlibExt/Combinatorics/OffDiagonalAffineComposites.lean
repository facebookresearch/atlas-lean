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
# Off-diagonal composition probes of affine hash keys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan constructs affine hash keys over a
finite field. Recovery from ordered compositions rather than individual evaluations is proved
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OffDiagonalAffineComposites

/-- **Slope and offset returned by an ordered composition probe.** The outer map has
coefficients $(a_i,b_i)$ and the inner one $(a_j,b_j)$. Both coefficients of the composite
are read, but no individual map is read directly. The diagonal probes will not be used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan evaluates affine hash functions.
This two-key composition readout is defined here. -/
def probe {I F : Type*} [Semiring F] (a b : I → F) (i j : I) := (a i*a j,a i*b j+b i)

/-- **Exact affine families with indistinguishable off-diagonal compositions.** Over a
field, let every reference slope be nonzero and take three distinct anchor names. A rival
must have the same slopes or their global negatives. In the first case the rival adds
one constant to every offset, annihilated by one plus each slope. In the negative case
the two offsets at each site sum to a common constant, and twice each reference offset
is that constant times one minus its slope. Both descriptions remain valid in characteristic
two where their alternatives may coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan constructs pairwise-independent
affine keys over a finite field. These off-diagonal probe ambiguities are established here
without a finiteness requirement. -/
theorem fibers {I F : Type*} [Field F] (a b A B : I → F) (i j k : I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (nz : ∀ s, a s ≠ 0) :
    (∀ s t,s≠t → probe a b s t=probe A B s t) ↔
      ((∀ s,A s=a s) ∧ ∃ c : F,∀ s,B s=b s+c ∧ (1+a s)*c=0) ∨
      ((∀ s,A s= -a s) ∧ ∃ c : F,∀ s,B s=c-b s ∧ (2:F)*b s=(1-a s)*c) := by
  classical
  have third (s t : I) : ∃ z,z≠s ∧ z≠t := by
    by_cases h : i=s ∨ i=t <;> by_cases v : j=s ∨ j=t <;>
      first | exact ⟨i,by tauto⟩ | exact ⟨j,by tauto⟩ | exact ⟨k,by grind⟩
  constructor
  · intro obs
    have prod s t (ne : s≠t) := congrArg Prod.fst (obs s t ne)
    have p s t (ne : s≠t) : a s*a t=A s*A t := prod s t ne
    have q s t (ne : s≠t) : a s*b t+b s=A s*B t+B s := congrArg Prod.snd (obs s t ne)
    have sq : (a i)^2=(A i)^2 := by
      apply mul_right_cancel₀ (mul_ne_zero (nz j) (nz k))
      linear_combination a i*a k*p i j ij+A i*A j*p i k ik-(A i)^2*p j k jk
    have root : (A i-a i)*(A i+a i)=0 := by linear_combination -sq
    rcases mul_eq_zero.mp root with r|r
    · have eq := sub_eq_zero.mp r
      have sl s : A s=a s := by
        by_cases h : i=s; · simpa [h] using eq
        apply mul_left_cancel₀ (nz i); simpa [eq] using (p i s h).symm
      have off s : B s-b s=B i-b i := by
        obtain ⟨t,ts,ti⟩ := third s i
        apply mul_left_cancel₀ (nz t); have u := q t s ts; have v := q t i ti
        rw [sl] at u v; linear_combination v-u
      left; refine ⟨sl,B i-b i,?_⟩; intro s; have os := off s
      obtain ⟨t,ts,_⟩ := third s s; have v := q s t ts.symm; rw [sl] at v
      exact ⟨by linear_combination os,by linear_combination -v-os-a s*off t⟩
    · have eq : A i= -a i := by linear_combination r
      have sl s : A s= -a s := by
        by_cases h : i=s; · simpa [h] using eq
        apply mul_left_cancel₀ (nz i); have v := p i s h; rw [eq] at v; linear_combination v
      have off s : B s+b s=B i+b i := by
        obtain ⟨t,ts,ti⟩ := third s i
        apply mul_left_cancel₀ (nz t); have u := q t s ts; have v := q t i ti
        rw [sl] at u v; linear_combination u-v
      right; refine ⟨sl,B i+b i,?_⟩; intro s; have os := off s
      obtain ⟨t,ts,_⟩ := third s s; have v := q s t ts.symm; rw [sl] at v
      exact ⟨by linear_combination os,by linear_combination v+os-a s*off t⟩
  · rintro (⟨sl,c,h⟩|⟨sl,c,h⟩) s t _ <;> apply Prod.ext
    · simp [probe,sl]
    · dsimp [probe]; rw [sl,(h t).1,(h s).1]; linear_combination -(h s).2
    · simp [probe,sl]
    · dsimp [probe]; rw [sl,(h t).1,(h s).1]; linear_combination (h s).2

end MathlibExt.Combinatorics.OffDiagonalAffineComposites
