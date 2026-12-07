/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Absolute summability of multiplicative arithmetic functions

A multiplicative complex arithmetic function `F` is absolutely summable when its values at prime
powers are bounded by products: if `‖F (p ^ (k + 1))‖ ≤ b p * d k` for every prime `p` and every
`k`, where `b` and `d` are nonnegative summable sequences, then `∑ n, ‖F n‖` is finite
(`summable_of_prime_power_bound`).
-/

namespace MetaMathlibExt

/-- **Absolute summability from bounds at prime powers.** Let $F$ be a multiplicative complex
arithmetic function. Suppose $b,d$ are nonnegative summable sequences and
$|F(p^{k+1})| \le b(p)d(k)$ for every prime $p$ and every $k \ge 0$. Then $\sum_n |F(n)|$ is
finite.

Source: standard argument from unique factorization. Distinct $n \ge 1$ give distinct finite
sets of pairs $(p, \nu_p(n))$, where $p$ runs over the primes dividing $n$ and $\nu_p(n) \ge 1$ is
the exponent of $p$ in $n$, and multiplicativity bounds $|F(n)|$ by the product of
$b(p)\,d(\nu_p(n) - 1)$ over these pairs. Hence $\sum_{n \ge 1} |F(n)|$ is at most
the sum, over all finite sets of pairs $(p, k)$ with $p$ prime and $k \ge 1$, of the product of
$b(p)\,d(k - 1)$ over the set, and this sum is at most
$\exp\left(\sum_p b(p) \sum_k d(k)\right)$. -/
public theorem summable_of_prime_power_bound {F : ArithmeticFunction ℂ} (hF : F.IsMultiplicative)
    {b d : ℕ → ℝ} (hb : Summable b) (hd : Summable d)
    (hb₀ : ∀ n, 0 ≤ b n) (hd₀ : ∀ n, 0 ≤ d n)
    (h : ∀ p k : ℕ, p.Prime → ‖F (p ^ (k + 1))‖ ≤ b p * d k) :
    Summable (fun n => ‖F n‖) := by
  let w (q : ℕ × ℕ) := b q.1 * d (q.2 - 1)
  have hd' : Summable (fun e : ℕ => d (e - 1)) := (summable_nat_add_iff 1).mp (by simpa)
  have hw : Summable w := hb.mul_of_nonneg hd' hb₀ (fun k => hd₀ _)
  have hall := summable_finsetProd_of_summable_nonneg (f := w)
    (fun q => mul_nonneg (hb₀ _) (hd₀ _)) hw
  let graph (n : ℕ) := (n + 1).factorization.graph
  have hinj : Function.Injective graph := by
    intro m n hmn
    exact Nat.succ.inj (Nat.factorization_inj m.succ_ne_zero n.succ_ne_zero
      (Finsupp.graph_inj.mp hmn))
  apply (summable_nat_add_iff 1).mp
  refine (hall.comp_injective hinj).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  change ‖F (n + 1)‖ ≤ ∏ q ∈ (n + 1).factorization.graph, w q
  rw [hF.multiplicative_factorization F n.succ_ne_zero, Finsupp.prod, norm_prod,
    Finsupp.graph, Finset.prod_map]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  change ‖F (p ^ _)‖ ≤ b p * d ((n + 1).factorization p - 1)
  simpa [hk] using h p k (Nat.prime_of_mem_primeFactors hp)

end MetaMathlibExt
