/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Finite.Basic

/-!
# The totient of the totient complement

For infinitely many natural numbers $n$, Euler's totient satisfies
$\varphi(n) < \varphi(n - \varphi(n))$. The witnesses are $n = 15 \cdot 2^k$ for $k \ge 1$,
the case $m = 5$ of Grytczuk, Luca and Wójtowicz's construction.

## References

* A. Grytczuk, F. Luca and M. Wójtowicz,
  *A conjecture of Erdős concerning inequalities for the Euler totient function*,
  Publicationes Mathematicae Debrecen 59 (2001), no. 1–2, 9–16, Theorem 3 and Remark 1.
  https://doi.org/10.5486/pmd.2001.2340
* T. F. Bloom, *Erdős Problems*, Problem 1064, second part. https://www.erdosproblems.com/1064
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064Wanted

/-- Erdős Problem 1064, second part: `φ(n) < φ(n - φ(n))` for infinitely many `n`. -/
def totientDeficitInfinitelyOften : Prop :=
  {n : ℕ | Nat.totient n < Nat.totient (n - Nat.totient n)}.Infinite

/--
Resolved true: Grytczuk, Luca and Wójtowicz proved that `φ(n) < φ(n - φ(n))` for infinitely many
`n`; for example `n = 15 · 2^k` (`k ≥ 1`) has `φ(n) = 4 · 2^k` and `φ(n - φ(n)) = φ(11 · 2^k) = 5 ·
2^k`. Source: T. F. Bloom, Erdős Problems, Problem #1064, https://www.erdosproblems.com/1064 (status
PROVED); resolution: F. Luca and C. Pomerance, On some problems of Mąkowski-Schinzel and Erdős
concerning the arithmetical functions φ and σ, Colloq. Math. (2002), 111-130; A. Grytczuk, F. Luca
and M. Wójtowicz, A conjecture of Erdős concerning inequalities for the Euler totient function,
Publ. Math. Debrecen (2001), 9-16, Luca-Pomerance: φ(n) > φ(n - φ(n)) has density 1;
Grytczuk-Luca-Wójtowicz: φ(n) < φ(n - φ(n)) infinitely often, e.g. n = 15 · 2^k
(erdosproblems.com/1064), https://www.erdosproblems.com/1064.
-/
theorem totientDeficitInfinitelyOften_holds : totientDeficitInfinitelyOften := by
  have hinj : Function.Injective (fun k : ℕ => 15 * 2 ^ (k + 1)) := by
    apply StrictMono.injective
    intro i j hij
    exact mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ hij))
      (by decide)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  have hpow : Nat.totient (2 ^ (k + 1)) = 2 ^ k := by
    simpa using Nat.totient_prime_pow_succ Nat.prime_two k
  have h15 : Nat.totient (15 * 2 ^ (k + 1)) = 8 * 2 ^ k := by
    rw [Nat.totient_mul ((show Nat.Coprime 15 2 by decide).pow_right _), hpow,
      show Nat.totient 15 = 8 by decide]
  have h11 : Nat.totient (11 * 2 ^ (k + 1)) = 10 * 2 ^ k := by
    rw [Nat.totient_mul ((show Nat.Coprime 11 2 by decide).pow_right _), hpow,
      show Nat.totient 11 = 10 by decide]
  have hsub : 15 * 2 ^ (k + 1) - Nat.totient (15 * 2 ^ (k + 1)) = 11 * 2 ^ (k + 1) := by
    rw [h15]
    simp only [pow_succ', ← mul_assoc, ← Nat.sub_mul]
    rfl
  change Nat.totient (15 * 2 ^ (k + 1)) <
    Nat.totient (15 * 2 ^ (k + 1) - Nat.totient (15 * 2 ^ (k + 1)))
  rw [hsub, h15, h11]
  exact mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) _)

end MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064Wanted
