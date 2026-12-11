/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Frobenius exponent blocks for elements of orders thirteen and fifteen

## References
* Robert B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 6](https://web.archive.org/web/20210519211936id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter6.pdf),
  §6.4, problems 9–10, p. 13 and [worked solutions](https://web.archive.org/web/20210519211914id_/https://faculty.math.illinois.edu/~r-ash/Algebra/SolutionsChap6-10.pdf), p. 4.
-/

namespace MetaMathlibExt
open FiniteField
universe u
private lemma same_block (p : ℕ) [Fact p.Prime] {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod p) E] {a : E} {n i j k : ℕ} (ha : IsPrimitiveRoot a n) (hn : n ≠ 0)
    (h : j * p ^ k ≡ i [MOD n]) : minpoly (ZMod p) (a ^ i) = minpoly (ZMod p) (a ^ j) := by
  let F := ZMod p
  let σ := frobeniusAlgEquivOfAlgebraic F E
  have H := minpoly.algEquiv_eq (σ ^ k) (a ^ j)
  have e : (σ^k) (a^j) = a^(j*p^k) := by
    rw [AlgEquiv.coe_pow,coe_frobeniusAlgEquivOfAlgebraic,pow_iterate,ZMod.card]
    exact (pow_mul ..).symm
  rw [e] at H; have eqn := ((ha.isOfFinOrder hn).pow_eq_pow_iff_modEq).mpr (ha.eq_orderOf ▸ h)
  rwa [eqn] at H

/-- **Frobenius blocks for the powers of elements of orders thirteen and fifteen.**
In characteristic three the exponents modulo thirteen group as $\{0\}$, $\{1,3,9\}$,
$\{2,6,5\}$, $\{4,12,10\}$ and $\{7,8,11\}$. In characteristic two, modulo fifteen, the
blocks are $\{0\}$, $\{1,2,4,8\}$, $\{3,6,9,12\}$, $\{5,10\}$ and $\{7,14,13,11\}$.
For an element of the indicated order in a finite field, every power has the same minimal
polynomial over the prime field as the power indexed by the first exponent of its block.

Source: R. B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 6](https://web.archive.org/web/20210519211936id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter6.pdf),
§6.4, problems 9–10, p. 13 and [worked solutions](https://web.archive.org/web/20210519211914id_/https://faculty.math.illinois.edu/~r-ash/Algebra/SolutionsChap6-10.pdf), p. 4. -/
public theorem finite_field_thirteen_fifteen_minpoly_blocks :
    (∀ (E : Type u) [Field E] [Finite E] [Algebra (ZMod 3) E] (a : E), IsPrimitiveRoot a 13 →
      ∀ i : Fin 13, minpoly (ZMod 3) (a ^ i.val) =
        minpoly (ZMod 3) (a ^ (![0,1,2,1,4,2,2,7,7,1,4,7,4] i : ℕ))) ∧
    (∀ (E : Type u) [Field E] [Finite E] [Algebra (ZMod 2) E] (a : E), IsPrimitiveRoot a 15 →
      ∀ i : Fin 15, minpoly (ZMod 2) (a ^ i.val) =
        minpoly (ZMod 2) (a ^ (![0,1,1,3,1,5,3,7,1,3,5,7,3,7,7] i : ℕ))) := by
  constructor
  · intro E _ _ _ a ha i
    have t : ∀ i : Fin 13, ∃ k : Fin 3,
        (![0,1,2,1,4,2,2,7,7,1,4,7,4] i : ℕ)*3^k.val ≡ i.val [MOD 13] := by decide +kernel
    obtain ⟨k,h⟩ := t i; exact same_block 3 ha (by decide) h
  · intro E _ _ _ a ha i
    have t : ∀ i : Fin 15, ∃ k : Fin 4,
        (![0,1,1,3,1,5,3,7,1,3,5,7,3,7,7] i : ℕ)*2^k.val ≡ i.val [MOD 15] := by decide +kernel
    obtain ⟨k,h⟩ := t i; exact same_block 2 ha (by decide) h

end MetaMathlibExt
