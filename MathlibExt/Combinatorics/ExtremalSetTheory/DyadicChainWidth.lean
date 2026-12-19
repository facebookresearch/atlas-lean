/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! # Divisibility antichains in the first twice-n positive integers -/

@[expose] public section
namespace DyadicWidth

/-- **The odd-core bucket of a positive integer.**
Remove all powers of two and divide the resulting odd integer by two, rounding down.
Thus the odd cores 1, 3, 5 and so on receive consecutive bucket numbers starting at zero.
The bounds and comparisons below concern positive integers only.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 1, Exercise 1.8, p. 19,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the
certificate used here for the exercise's pigeonhole argument. -/
def bucket (x : Nat) := ordCompl[2] x / 2

private theorem core {x : Nat} (h : 0 < x) : ordCompl[2] x = 2*bucket x+1 := by
  have odd := Nat.not_dvd_ordCompl Nat.prime_two h.ne'; rw [Nat.dvd_iff_mod_eq_zero] at odd
  unfold bucket; omega

/-- **Two positive entries in the same bucket are comparable by divisibility.**
The smaller power of two multiplying their common odd core divides the larger power. In
the interval from one to $2n$ both entries have bucket number strictly below $n$.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 1, Exercise 1.8, p. 19,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. These odd-part facts
give the chain partition used in the proof here. -/
theorem chain {x y n : Nat} (hx : 0 < x) (hy : 0 < y) (bound : x ≤ 2 * n)
    (same : bucket x = bucket y) : bucket x < n ∧ (x ∣ y ∨ y ∣ x) := by
  have lx := Nat.ordCompl_le x 2; have cx := core hx; have cy := core hy
  have equal : ordCompl[2] x = ordCompl[2] y := by omega
  have ex := Nat.ordProj_mul_ordCompl_eq_self x 2
  have ey := Nat.ordProj_mul_ordCompl_eq_self y 2
  refine ⟨by omega,?_⟩
  rw [←ex,←ey,equal]
  rcases le_total (x.factorization 2) (y.factorization 2) with le|le
  · exact Or.inl (mul_dvd_mul_right (pow_dvd_pow 2 le) _)
  · exact Or.inr (mul_dvd_mul_right (pow_dvd_pow 2 le) _)

/-- **Sharp width and saturation of the odd-core buckets.**
Any subset $S$ of the positive interval ending at $2n$ with no distinct comparable elements
has at most $n$ elements. At equality its bucket image is all of $0,\ldots,n-1$ and each
bucket contains only one member of $S$. The $n$ integers strictly above $n$ form a witness
to sharpness; these claims also hold for the empty interval.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 1, Exercise 1.8, p. 19,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks for
two comparable entries above the threshold. The sharpness witness and equality certificate are
supplied here. -/
theorem width (n : Nat) (S : Finset Nat) (inside : ∀ x ∈ S, 0 < x ∧ x ≤ 2 * n)
    (anti : ∀ x ∈ S, ∀ y ∈ S, x ∣ y → x = y) :
    S.card ≤ n ∧ (S.card=n ↔ S.image bucket = Finset.range n) ∧ Set.InjOn bucket (S : Set Nat) ∧
    ∀ i j : Fin n, n+1+i.val ∣ n+1+j.val → i=j := by
  have inj : Set.InjOn bucket (S : Set Nat) := by
    intro x hx y hy e
    rcases (chain (inside x hx).1 (inside y hy).1 (inside x hx).2 e).2 with d|d
    · exact anti _ hx _ hy d
    · exact (anti _ hy _ hx d).symm
  have sub : S.image bucket ⊆ Finset.range n := by
    intro k hk; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (chain (inside x hx).1 (inside x hx).1 (inside x hx).2 rfl).1
  have card := Finset.card_image_of_injOn inj
  have le := Finset.card_le_card sub
  refine ⟨by simpa [card] using le,⟨fun e => Finset.eq_of_subset_of_card_le sub (by simp [card,e]),
    fun e => by rw [←card,e,Finset.card_range]⟩,inj,?_⟩
  intro i j d; obtain ⟨k,hk⟩ := d
  by_cases k0 : k=0
  · simp [k0] at hk
  by_cases k1 : k=1
  · simp [k1] at hk; exact Fin.ext hk.symm
  · have lb := Nat.mul_le_mul_left (n+1+i.val) (show 2 ≤ k by omega); omega

end DyadicWidth
