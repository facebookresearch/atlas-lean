/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCyclicCompositionCountModEqSumLogSeriesMod

/-! # Cyclic compositions by parity of the number of parts -/

namespace MetaMathlibExt

-- A block of even size produces an even total length for every repetition count. An odd
-- block does so only for even repetition counts, and stays odd only for odd counts.
private lemma split_parities (D : Finset ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ k ∈ D, ∑ s ∈ (Finset.range 2).filter (fun s ↦ k * s % 2 = 0), f k s) =
      (∑ k ∈ D, f k 0) + ∑ k ∈ D.filter Even, f k 1 ∧
    (∑ k ∈ D, ∑ s ∈ (Finset.range 2).filter (fun s ↦ k * s % 2 = 1), f k s) =
      ∑ k ∈ D.filter Odd, f k 1 := by
  constructor
  · rw [Finset.sum_filter, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro k _; simp [Finset.sum_filter, Finset.sum_range_succ, Nat.even_iff]
  · rw [Finset.sum_filter]; apply Finset.sum_congr rfl
    intro k _; simp [Finset.sum_filter, Finset.sum_range_succ, Nat.odd_iff]

private lemma half_double_sum (D : Finset ℕ) (w a : ℕ → ℚ) :
    (1 / 2 : ℚ) * ∑ k ∈ D, w k * (2 * a k) = ∑ k ∈ D, w k * a k := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Cyclic compositions with an even or odd number of parts.** For a set $A$ of allowed
part sizes, write $J(x)=\sum_{j\in A,\ j>0}x^j$. The cyclic compositions, counted up to
rotation, with an even or odd number of parts have respective generating functions
$$h^A_{2,0}(x)=\tfrac12\sum_{k\ge1}\frac{\varphi(k)}k\log\frac1{1-J(x^k)^2}
+\tfrac12\sum_{r\ge1}\frac{\varphi(2r)}{2r}\log\frac{1+J(x^{2r})}{1-J(x^{2r})},$$
$$h^A_{2,1}(x)=\tfrac12\sum_{r\ge0}\frac{\varphi(2r+1)}{2r+1}
\log\frac{1+J(x^{2r+1})}{1-J(x^{2r+1})}.$$
At degree $n$ these are divisor sums, with $\log(1/(1-y^2))=2L_{2,0}(y)$ and
$\log((1+y)/(1-y))=2L_{2,1}(y)$. Both counts at $n=0$ vanish.

Source: J. P. Bowman, *Compositions with an Odd Number of Parts, and Other Congruences*,
Journal of Integer Sequences 27 (2024), Article 24.3.6,
[Corollary 6, p. 11](https://cs.uwaterloo.ca/journals/JIS/VOL27/Bowman/bowman4.pdf#page=11);
Theorem 3 and Remark 4, p. 9, give the residue series. -/
public theorem cyclicCompositionCountMod_two_eq_sum (A : Set ℕ)
    [DecidablePred (· ∈ A)] (n : ℕ) :
    (cyclicCompositionCountMod (setMultiplicity A) 2 0 n : ℚ)
        = (1 / 2 : ℚ) * ∑ k ∈ n.divisors, ((Nat.totient k : ℚ) / k)
            * (2 * PowerSeries.coeff (n / k)
                ((logSeriesMod 2 0).subst (partSeries (setMultiplicity A))))
          + (1 / 2 : ℚ) * ∑ k ∈ n.divisors.filter Even, ((Nat.totient k : ℚ) / k)
            * (2 * PowerSeries.coeff (n / k)
                ((logSeriesMod 2 1).subst (partSeries (setMultiplicity A)))) ∧
      (cyclicCompositionCountMod (setMultiplicity A) 2 1 n : ℚ)
        = (1 / 2 : ℚ) * ∑ k ∈ n.divisors.filter Odd, ((Nat.totient k : ℚ) / k)
            * (2 * PowerSeries.coeff (n / k)
                ((logSeriesMod 2 1).subst (partSeries (setMultiplicity A)))) := by
  rw [cyclicCompositionCountMod_eq_sum_logSeriesMod A (by decide : 0 < 2),
    cyclicCompositionCountMod_eq_sum_logSeriesMod A (by decide : 1 < 2)]
  simp only [half_double_sum]
  exact split_parities n.divisors (fun k s ↦ ((Nat.totient k : ℚ) / k) *
    PowerSeries.coeff (n / k) ((logSeriesMod 2 s).subst (partSeries (setMultiplicity A))))

end MetaMathlibExt
