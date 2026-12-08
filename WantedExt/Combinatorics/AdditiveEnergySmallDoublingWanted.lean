/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

@[expose] public section

namespace MathlibExt.Combinatorics.AdditiveEnergySmallDoublingWanted

open scoped Pointwise

/-- **Additive energy to small-doubling bridge in abelian groups.** Large additive or multiplicative
energy of a finite subset $A$ in an abelian group forces a polynomial-density subset
$A' \subseteq A$ with polynomial doubling and controlled iterated sumsets via Balog–Szemerédi–Gowers
and Plünnecke–Ruzsa.

There exist absolute constants $c_1, C_1, C_2 > 0$ such that the following holds for every abelian
group $(G, +)$, every finite nonempty subset $A \subseteq G$, and every real parameter $K \ge 1$.
Write the additive energy of $A$ as

$$E_+(A) = |\{(a_1, a_2, a_3, a_4) \in A^4 : a_1 + a_2 = a_3 + a_4\}|.$$

1.  **Cauchy–Schwarz lower bound:** Always $E_+(A) \ge |A|^4 / |A + A|$ and
   $E_+(A) \ge |A|^4 / |A - A|$.

2.  **Energy-to-doubling extraction:** If $E_+(A) \ge |A|^3 / K$, then there exists a nonempty
   subset $A' \subseteq A$ such that

$$|A'| \ge c_1 K^{-C_1} |A| \qquad \text{and} \qquad |A' - A'| \le C_2 K^{C_2} |A'|.$$

Moreover, for all nonnegative integers $k, l$, the Plünnecke–Ruzsa inequality gives

$$|k A' - l A'| \le (C_2 K^{C_2})^{k + l} |A'|.$$

The identical statement holds in any multiplicative abelian group (in particular
$\mathbb{F}_p^\times$) for multiplicative energy $E_\times(A)$ and iterated product/quotient sets.

Source: T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006), §2.5,
Theorem 2.29 and §6.5, [DOI: 10.1017/cbo9780511755149](https://doi.org/10.1017/cbo9780511755149). -/
public theorem_wanted additive_energy_small_doubling_bridge :
    ∃ (c₁ C₁ C₂ : ℝ), 0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (G : Type*) [AddCommGroup G] [DecidableEq G] (A : Finset G) (K : ℝ),
        A.Nonempty → 1 ≤ K →
        (A.card : ℝ) ^ 4 / ((A + A).card : ℝ) ≤ (Finset.addEnergy A A : ℝ) ∧
        (A.card : ℝ) ^ 4 / ((A - A).card : ℝ) ≤ (Finset.addEnergy A A : ℝ) ∧
        (((A.card : ℝ) ^ 3 / K ≤ (Finset.addEnergy A A : ℝ)) →
          ∃ A' : Finset G, A' ⊆ A ∧ A'.Nonempty ∧
            c₁ * K ^ (-C₁) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
            ((A' - A').card : ℝ) ≤ C₂ * K ^ C₂ * (A'.card : ℝ) ∧
            ∀ k l : ℕ, (((k • A') - (l • A')).card : ℝ) ≤
              (C₂ * K ^ C₂) ^ (k + l) * (A'.card : ℝ))) ∧
      (∀ (H : Type*) [CommGroup H] [DecidableEq H] (A : Finset H) (K : ℝ),
        A.Nonempty → 1 ≤ K →
        (A.card : ℝ) ^ 4 / ((A * A).card : ℝ) ≤ (Finset.mulEnergy A A : ℝ) ∧
        (A.card : ℝ) ^ 4 / ((A / A).card : ℝ) ≤ (Finset.mulEnergy A A : ℝ) ∧
        (((A.card : ℝ) ^ 3 / K ≤ (Finset.mulEnergy A A : ℝ)) →
          ∃ A' : Finset H, A' ⊆ A ∧ A'.Nonempty ∧
            c₁ * K ^ (-C₁) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
            ((A' / A').card : ℝ) ≤ C₂ * K ^ C₂ * (A'.card : ℝ) ∧
            ∀ k l : ℕ, (((A' ^ k) / (A' ^ l)).card : ℝ) ≤
              (C₂ * K ^ C₂) ^ (k + l) * (A'.card : ℝ)))

end MathlibExt.Combinatorics.AdditiveEnergySmallDoublingWanted
