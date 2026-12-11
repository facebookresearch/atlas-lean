/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Representation of four times a prime by a square and 27 times a square

The norm of a cubic Jacobi sum is $p$. Its congruence modulo $(\zeta_3-1)^2$ forces its second
Eisenstein coefficient to be divisible by three and fixes the first coefficient modulo three.

## References

* Chaofan Chen, [*Rings of integers, Gauss-Jacobi sums, and their applications*](https://math.uchicago.edu/~may/REU2012/REUPapers/ChenC.pdf),
  §4.2, Proposition 4.18 and Corollary 4.19, pp. 24–25.
-/

open scoped ComplexConjugate

namespace Nat.Prime

private lemma eisenstein_coordinates {ζ z : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hz : z ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ∃ a b : ℤ, z = a + b * ζ := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
    push_cast
    linear_combination (b : ℂ) * d * hζ

/-- **Representation of $4p$ by $L^2+27M^2$.** For every prime $p\equiv 1\pmod 3$, there exist
integers $L,M$ with $4p=L^2+27M^2$ and $L\equiv 1\pmod 3$.

Source: Chaofan Chen, *Rings of Integers, Gauss-Jacobi Sums, and Their Applications*,
[University of Chicago REU paper](https://math.uchicago.edu/~may/REU2012/REUPapers/ChenC.pdf)
(2012), §4.2, Corollary 4.19, pp. 24–25. -/
public theorem four_mul_eq_sq_add_twentySeven_mul_sq {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ L M : ℤ, 4 * (p : ℤ) = L ^ 2 + 27 * M ^ 2 ∧ L ≡ 1 [ZMOD 3] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by decide)⟩
  have hz : ζ ^ 2 + ζ + 1 = 0 := by simpa using hζ.isRoot_cyclotomic (by decide)
  have hconj : conj ζ = -1 - ζ := by
    rw [← Complex.inv_eq_conj (hζ.norm'_eq_one (by decide))]
    apply (inv_eq_of_mul_eq_one_right ?_)
    linear_combination -hz
  have hd : 3 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hd hζ
  have h3 : χ ^ 3 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have h1 : χ ≠ 1 := by rintro rfl; simp at hχ
  have h2 : χ * χ ≠ 1 := fun h ↦ h1 (by rw [← h3, pow_succ, pow_two, h, one_mul])
  have hJ := jacobiSum_mul_jacobiSum_inv
    (by rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]; exact hp.ne_zero.symm) h1 h1 h2
  have hstar : χ.ringHomComp (starRingEnd ℂ) = χ⁻¹ := MulChar.star_eq_inv χ
  rw [← hstar, jacobiSum_ringHomComp, ZMod.card] at hJ
  obtain ⟨z, hmem, he⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2 < 3) h3 h3 hd hζ
  obtain ⟨u, v, rfl⟩ := eisenstein_coordinates hz hmem
  let a : ℤ := -1 + 3 * v
  let b : ℤ := 3 * (v - u)
  have he' : jacobiSum χ χ = (a : ℂ) + b * ζ := by
    rw [he]; dsimp [a, b]; push_cast
    linear_combination ((u : ℂ) + v * ζ - 3 * v) * hz
  rw [he'] at hJ
  change ((a : ℂ) + b * ζ) * conj ((a : ℂ) + b * ζ) = p at hJ
  rw [map_add, map_mul, map_intCast, map_intCast, hconj] at hJ
  have hn : (a : ℂ) ^ 2 - a * b + (b : ℂ) ^ 2 = p := by
    linear_combination hJ + (b : ℂ) ^ 2 * hz
  have hn' : a ^ 2 - a * b + b ^ 2 = (p : ℤ) := by exact_mod_cast hn
  refine ⟨2 * a - b, v - u, ?_, ?_⟩
  · rw [← hn']; dsimp [b]; ring
  · change (2 * a - b) % 3 = 1 % 3
    dsimp [a, b]; omega

end Nat.Prime
