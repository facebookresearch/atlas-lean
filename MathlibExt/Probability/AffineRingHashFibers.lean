/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic

/-!
# Affine hashing over rings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan proves the
affine construction over a finite field. The ring-valued fiber classification and restricted-key
criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AffineRingHashFibers
open Finset
variable {R : Type*} [CommRing R] [DecidableEq R]

/-- **Affine evaluation.** Use one ring element as the slope and a second as the intercept.
The finite uniform family counts different seeds separately even if one examines only one key.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan uses the
affine formula over a finite field. The commutative-ring setting is used here. -/
def value (s : R × R) (x : R) := s.1*x + s.2

/-- **Two-output seed fiber.** Collect the slope-intercept pairs giving the requested values
at two keys in a finite commutative ring. Dividing its size by the square of the ring size
gives the uniform-seed joint probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, Construction 3.23 and Proposition 3.24, pp. 64–65. The source's
two-point count is for distinct field inputs. This definition permits nonunit differences and
equal inputs. -/
def fiber [Fintype R] (x y u v : R) := univ.filter fun s : R × R ↦ value s x = u ∧ value s y = v

/-- **Which output pairs are attainable?** Over a finite commutative ring the
key difference times the slope must equal the output difference. If this equation has no
solution, no seed realizes the pair. Conversely, each solving slope extends to a seed by solving
for its intercept.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan proves
uniqueness over a field. The kernel-size formula in the presence of zero divisors is derived
here. -/
theorem count [Fintype R] (x y u v : R) :
    (fiber x y u v).Nonempty ↔ (∃ t, t*(y-x) = v-u) := by
  constructor
  · rintro ⟨⟨t,b⟩,h⟩; obtain ⟨h1,h2⟩ := (mem_filter.mp h).2
    exact ⟨t,by dsimp [value] at h1 h2; linear_combination h2-h1⟩
  · rintro ⟨t,h⟩; refine ⟨(t,u-t*x),mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
    · dsimp [value]; ring
    · dsimp [value]; linear_combination h

/-- **Multiplicity from the annihilator.** For a finite commutative ring and any slope solving
the required difference equation, the number of realizing seeds equals the number of ring
elements killed by multiplication by the key difference. This is a count, without a field
or a uniformity assumption on individual outputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, Construction 3.23 and Proposition 3.24, pp. 64–65. The field
construction has a unique seed for two prescribed values. The kernel translation for arbitrary
rings is proved here. -/
theorem multiplicity [Fintype R] (x y u v t : R) (ht : t * (y - x) = v - u) :
    #(fiber x y u v) = #{a : R | a*(y-x) = 0} := by
  apply card_bij (fun s _ ↦ s.1-t)
  · intro s hs; obtain ⟨hx,hy⟩ := (mem_filter.mp hs).2; simp only [mem_filter,mem_univ,true_and]
    unfold value at hx hy; linear_combination hy-hx-ht
  · intro s hs z hz e; obtain ⟨sx,_⟩ := (mem_filter.mp hs).2; obtain ⟨zx,_⟩ := (mem_filter.mp hz).2
    have l : s.1 = z.1 := by linear_combination e
    apply Prod.ext l; unfold value at sx zx
    rw [l] at sx; exact add_left_cancel (sx.trans zx.symm)
  · intro a ha; have e := (mem_filter.mp ha).2
    refine ⟨(a+t,u-(a+t)*x),mem_filter.mpr ⟨mem_univ _,?_,?_⟩,by simp⟩
    · dsimp [value]; ring
    · dsimp [value]; linear_combination ht+e

/-- **Precisely the unit differences give ideal two-key hashing.** Over a finite commutative
ring the uniform affine family has exactly one seed for every pair of output values at two
fixed input keys if and only if their difference is a unit. Thus a restricted set of keys
has the ideal law on every distinct pair exactly when all its nonzero pair differences are
units. In particular a field is sufficient but is not required for a small restricted domain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, Construction 3.23 and Proposition 3.24, pp. 64–65. Proposition 3.24
proves the field case. The necessary and sufficient ring criterion is derived here. -/
theorem ideal [Fintype R] (x y : R) :
    (∀ u v, #(fiber x y u v) = 1) ↔ IsUnit (y-x) := by
  constructor
  · intro h; obtain ⟨t,ht⟩ := (count x y 0 1).mp (card_pos.mp (by rw [h]; decide))
    exact isUnit_iff_exists_inv.mpr ⟨t,by simpa [mul_comm] using ht⟩
  · rintro ⟨d,hd⟩ u v
    have ht : ((v-u)*↑d⁻¹)*(y-x) = v-u := by rw [← hd]; simp [mul_assoc]
    rw [multiplicity _ _ _ _ _ ht,← hd]
    have e : univ.filter (fun a : R ↦ a*↑d=0) = {0} := by
      ext a; simp only [mem_filter,mem_univ,true_and,mem_singleton]; constructor
      · intro H; have j := congrArg (· * (↑(d⁻¹) : R)) H; simpa [mul_assoc] using j
      · rintro rfl; simp
    rw [e,card_singleton]

end MathlibExt.Probability.AffineRingHashFibers
