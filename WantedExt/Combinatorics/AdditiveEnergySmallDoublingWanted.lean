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

/-- **Additive energy to small-doubling bridge in abelian groups.** There are absolute constants
$c_1, C_1, C_2 > 0$ such that for every abelian group, every finite nonempty set $A$ and every
real $K \ge 1$: the Cauchy–Schwarz bounds $E_+(A) \ge |A|^4 / |A + A|$ and
$E_+(A) \ge |A|^4 / |A - A|$ hold; if $E_+(A) \ge |A|^3 / K$ then some nonempty $A' \subseteq A$
has $|A'| \ge c_1 K^{-C_1} |A|$ and $|A' - A'| \le C_2 K^{C_2} |A'|$, and moreover
$|kA' - lA'| \le (C_2 K^{C_2})^{k+l} |A'|$ for all $k, l \ge 0$. The identical statement holds in
multiplicative notation for $E_\times(A)$, with product, quotient and iterated product/quotient
sets (in particular over $\mathbb{F}_p^\times$). Here `Finset.addEnergy A A` (resp.
`Finset.mulEnergy A A`) counts the page's additive (resp. multiplicative) quadruples up to
relabelling, and `k • A'` (resp. `A' ^ k`) is the $k$-fold sumset (resp. product set) by
`Finset.mem_nsmul` (resp. `Finset.mem_pow`). Finiteness is `Finset`; `DecidableEq` is the usual
formalization requirement for pointwise operations and energy.

Source: T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006), §2.5,
Theorem 2.29 and §6.5, DOI: 10.1017/cbo9780511755149. -/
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
