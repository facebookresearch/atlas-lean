/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinary
public import MathlibExt.Combinatorics.Additive.PolynomialFreimanRuzsa.ImprovedPFR

/-!
# Binary coset covers with exponent eleven

The polynomial Freiman–Ruzsa theorem with exponent eleven, `PFR_conjecture_improv` of the PFR
project (ported under `MathlibExt.Combinatorics.Additive.PolynomialFreimanRuzsa`), covers a
nonempty finite set `A` of doubling at most `K` in a vector space over `𝔽₂` by fewer than
`2 K ^ 11` translates of a subspace with at most `|A|` elements. Since `2 ≤ K ^ ε` once
`K ≥ 2 ^ (1 / ε)`, the number `11` is an admissible asymptotic coset-cover exponent.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted

open scoped Pointwise

/-- **Statement of Liao's simplified exponent-11 coset-cover bound.** The proposition that $11$
is an admissible asymptotic coset-cover exponent: for every $\varepsilon > 0$ there is $K_0 \ge 1$
such that for every real $K \ge K_0$, every $n \in \mathbb{N}$ and every nonempty finite set
$A \subseteq \mathbb{F}_2^n$ with $|A + A| \le K|A|$, there is a subspace $H$ of $\mathbb{F}_2^n$
with $|H| \le |A|$ such that $A$ is covered by at most $K^{11 + \varepsilon}$ translates of $H$.

Source: J.-J. Liao, arXiv:2404.09639, Theorem 1.2 and the implication `C ≤ C' + 1`. -/
def liao2024SimplifiedUpperBound11 : Prop :=
  IsAsymptoticCosetCoverExponent 11

/-- **Liao's simplified coset-cover bound with exponent 11.** The number $11$ is an admissible
asymptotic coset-cover exponent: for every $\varepsilon > 0$ there is $K_0 \ge 1$ such that for
every real $K \ge K_0$, every $n \in \mathbb{N}$ and every nonempty finite set
$A \subseteq \mathbb{F}_2^n$ with $|A + A| \le K|A|$, there is a subspace $H$ of $\mathbb{F}_2^n$
with $|H| \le |A|$ such that $A$ is covered by at most $K^{11 + \varepsilon}$ translates
of $H$.

Source: J.-J. Liao, arXiv:2404.09639, Theorem 1.2 and the implication `C ≤ C' + 1`. -/
theorem liao2024SimplifiedUpperBound11_holds :
  liao2024SimplifiedUpperBound11 := by
  intro ε hε
  have hK₀ : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / ε) := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨(2 : ℝ) ^ (1 / ε), hK₀, ?_⟩
  intro K hK n A hAne hA
  have hK1 : 1 ≤ K := hK₀.trans hK
  have hKpos : 0 < K := one_pos.trans_le hK1
  -- `2 ≤ K ^ ε`, since `K ≥ 2 ^ (1 / ε)`.
  have htwo : (2 : ℝ) ≤ K ^ ε := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
      _ ≤ K ^ ε := Real.rpow_le_rpow (by positivity) hK hε.le
  have hdoub : (Nat.card ↥((A : Set (BinaryAmbientSpace n)) + (A : Set (BinaryAmbientSpace n))) :
      ℝ) ≤ K * (A : Set (BinaryAmbientSpace n)).ncard := by
    rw [← Finset.coe_add, Nat.card_coe_set_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hA
  obtain ⟨H, c, hc, -, hcard, hH, hcov⟩ :=
    PFR_conjecture_improv (G := BinaryAmbientSpace n) (A := (A : Set (BinaryAmbientSpace n)))
      (K := K) (Finset.coe_nonempty.mpr hAne) A.finite_toSet hdoub
  refine ⟨H, ?_, hc.toFinset, ?_, ?_⟩
  · rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at hH
    exact hH
  · calc ((hc.toFinset.card : ℕ) : ℝ) = (Nat.card c : ℝ) := by
          rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card c hc]
      _ ≤ 2 * K ^ (11 : ℝ) := hcard.le
      _ ≤ K ^ ε * K ^ (11 : ℝ) := by gcongr
      _ = Real.rpow K (11 + ε) := by
          rw [Real.rpow_eq_pow, Real.rpow_add hKpos, mul_comm]
  · rw [Set.Finite.coe_toFinset]
    exact hcov

end MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted
