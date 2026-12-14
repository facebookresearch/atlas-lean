/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Zolotarev's lemma

## References

* Abhinav Kumar, *Theory of Numbers*, MIT 18.781 (Spring 2012), Lecture 10,
  [“Zolotarev's Definition”, p. 2](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/785c307302fa0fd1113b0fd6bdaf6f4a_MIT18_781S12_lec10.pdf#page=2).
* Li-Yuan Wang and Hai-Liang Wu, [*Applications of Lerch's theorem and permutations concerning
  quadratic residues*](https://arxiv.org/abs/1810.03006v4), §1, p. 1, prime-modulus case.
-/

open Matrix Equiv.Perm

/-- **Zolotarev's lemma.** For an odd prime $p$ and an integer $a$ not divisible by $p$,
multiplication by $a$ permutes all residue classes modulo $p$, with sign equal to the Legendre
symbol $(a/p)$. See Wang and Wu, *Applications of Lerch's theorem and permutations concerning
quadratic residues*, §1, p. 1; Kumar, *Theory of Numbers*, Lecture 10, p. 2. -/
public theorem legendreSym.sign_mulLeft {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) :
    (sign (Units.mulLeft (Units.mk0 (a : ZMod p) ha)) : ℤ) = legendreSym p a := by
  classical
  let e := (ZMod.finEquiv p).toEquiv
  let τ := Units.mulLeft (Units.mk0 (a : ZMod p) ha)
  let σ := e.symm.permCongr τ
  let V := vandermonde e
  have hscale : V.submatrix σ id =
      Matrix.of (fun i j : Fin p ↦ (a : ZMod p) ^ (j : ℕ) * V i j) := by
    ext i j
    change (e (e.symm (a * e i))) ^ (j : ℕ) = (a : ZMod p) ^ (j : ℕ) * e i ^ (j : ℕ)
    rw [e.apply_symm_apply, mul_pow]
  have hdet := congrArg det hscale
  rw [det_permute, det_mul_row] at hdet
  have hV : V.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr e.injective
  have hsgn := mul_right_cancel₀ hV hdet
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp
  have hexp : (∑ j : Fin p, (j : ℕ)) = p * (p / 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) p, Finset.sum_range_id]
    have h₂ : p - 1 = (p / 2) * 2 := by have := Nat.odd_iff.mp hodd; omega
    rw [h₂, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [Finset.prod_pow_eq_pow_sum, hexp, pow_mul, ZMod.pow_card, ← legendreSym.eq_pow] at hsgn
  rw [show σ = e.symm.permCongr τ from rfl, sign_permCongr] at hsgn
  have hne : (-1 : ZMod p) ≠ 1 :=
    Ring.neg_one_ne_one_of_char_ne_two (by rwa [ZMod.ringChar_zmod_n])
  change (sign τ : ℤ) = legendreSym p a
  rcases Int.units_eq_one_or (sign τ) with hs | hs <;>
    rcases legendreSym.eq_one_or_neg_one p ha with hl | hl <;>
    rw [hs, hl] at hsgn ⊢ <;> norm_num at hsgn ⊢ <;>
      exact (hne (by first | exact hsgn | exact hsgn.symm)).elim
