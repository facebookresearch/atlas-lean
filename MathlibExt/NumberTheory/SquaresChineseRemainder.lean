/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Squares and their roots modulo coprime factors

## References

* Keith Conrad, [*The Chinese remainder theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf),
  14 September 2025 version, §4, Theorem 4.5 (p. 6) and Theorem 4.8 (p. 7).
-/

namespace ZMod

-- The lower bounds specify the moduli in Conrad's definition of the set of squares.
/-- **Counting square residues for coprime moduli.** For coprime natural numbers $m,n\ge 2$,
the number of distinct squares modulo $mn$, including zero, is the product of the numbers
of distinct squares modulo $m$ and $n$. See Keith Conrad, *The Chinese remainder theorem*,
§4, Theorem 4.5, p. 6. -/
public theorem card_isSquare_mul_of_coprime {m n : ℕ} (_hm : 2 ≤ m) (_hn : 2 ≤ n)
    (h : m.Coprime n) : Nat.card {x : ZMod (m * n) // IsSquare x} =
      Nat.card {x : ZMod m // IsSquare x} * Nat.card {y : ZMod n // IsSquare y} := by
  let e := chineseRemainder h
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine (e.toEquiv.subtypeEquiv fun x ↦ ?_).trans Equiv.subtypeProdEquivProd
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨(e y).1, congrArg Prod.fst (map_mul e y y)⟩,
      ⟨(e y).2, congrArg Prod.snd (map_mul e y y)⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨e.symm (a, b), e.injective ?_⟩
    rw [map_mul, e.apply_symm_apply]
    exact Prod.ext ha hb

private noncomputable def sqRootsEquivPi {m : ℕ} (hm : m ≠ 0) (a : ℤ) :
    {x : ZMod m // x ^ 2 = a} ≃
      ∀ p : m.primeFactors, {x : ZMod (p ^ m.factorization p) // x ^ 2 = a} := by
  let e := equivPi m hm
  refine (e.toEquiv.subtypeEquiv fun x ↦ ?_).trans Equiv.subtypePiEquivPi
  change x ^ 2 = (a : ZMod m) ↔ ∀ p, e x p ^ 2 = _
  rw [← e.injective.eq_iff, map_pow, map_intCast]
  exact funext_iff

/-- **Testing a square congruence at prime powers.** For a positive integer $m$ and an integer
$a$, the congruence $x^2\equiv a\pmod m$ is solvable if and only if it is solvable modulo
$p^{v_p(m)}$ for every prime $p$ dividing $m$. See Keith Conrad, *The Chinese remainder theorem*,
§4, Theorem 4.8, p. 7. -/
public theorem exists_sq_eq_intCast_iff_primeFactors {m : ℕ} (hm : m ≠ 0) (a : ℤ) :
    (∃ x : ZMod m, x ^ 2 = a) ↔
      ∀ p : m.primeFactors, ∃ x : ZMod (p ^ m.factorization p), x ^ 2 = a := by
  simpa only [Classical.nonempty_pi, nonempty_subtype] using (sqRootsEquivPi hm a).nonempty_congr

/-- **Counting square roots by prime powers.** For a positive integer $m$ and an integer $a$,
the number of residue classes $x$ modulo $m$ satisfying $x^2\equiv a\pmod m$ is the product,
over the primes $p$ dividing $m$, of the corresponding numbers modulo $p^{v_p(m)}$.
See Keith Conrad, *The Chinese remainder theorem*, §4, Theorem 4.8, p. 7. -/
public theorem card_sq_eq_intCast_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) (a : ℤ) :
    Nat.card {x : ZMod m // x ^ 2 = a} =
      ∏ p ∈ m.primeFactors, Nat.card {x : ZMod (p ^ m.factorization p) // x ^ 2 = a} := by
  rw [Nat.card_congr (sqRootsEquivPi hm a), Nat.card_pi]
  exact Finset.prod_coe_sort m.primeFactors fun p ↦
    Nat.card {x : ZMod (p ^ m.factorization p) // x ^ 2 = a}

end ZMod
