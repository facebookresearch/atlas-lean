/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Energy

namespace WantedExt.GraphTheory.NoncommutativeBalogSzemerediGowers

open scoped Pointwise

/-- **Non-commutative Balog–Szemerédi–Gowers theorem.** There exist absolute constants
$C_1, C_2 > 0$ such that the following holds. Let $G$ be a group, $A \subseteq G$ a finite
nonempty set, and $K \ge 1$ a real number whose multiplicative energy satisfies
$E_\times(A) \ge |A|^3 / K$, where $E_\times(A)$ is the number of quadruples
$(a_1, a_2, a_3, a_4) \in A^4$ with $a_1 a_2 = a_3 a_4$. Then there is a finite symmetric
set $H \subseteq G$ with $H^{-1} = H$ and a finite symmetric set $X \subseteq H \cdot H$
such that $X^{-1} = X$, $|X| \le C_1 K^{C_1}$, and $H \cdot H \subseteq X \cdot H$.
Moreover, $|H| \le C_2 K^{C_2} |A|$ and some left translate $gH$ meets $A$ in at least
$|A| / (C_2 K^{C_2})$ elements.

The constants are taken in `ℕ`. The energy is `Finset.mulEnergy`, which counts
$a_1 a_3 = a_2 a_4$; this equals the displayed count by swapping the middle coordinates.

Source: T. Tao, *Product set estimates for non-commutative groups*, Combinatorica 28(5)
(2008), 547–594, Theorem 5.4(iv) and Definition 3.8,
https://doi.org/10.1007/s00493-008-2271-7. -/
public theorem_wanted noncommutativeBalogSzemerediGowers :
    ∃ C1 C2 : ℕ, 0 < C1 ∧ 0 < C2 ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] (A : Finset G) (K : ℝ),
        A.Nonempty → 1 ≤ K →
        (A.card : ℝ) ^ 3 / K ≤ (Finset.mulEnergy A A : ℝ) →
        ∃ H : Finset G,
          H⁻¹ = H ∧
          (∃ X : Finset G,
            X⁻¹ = X ∧
            X ⊆ H * H ∧
            (X.card : ℝ) ≤ (C1 : ℝ) * K ^ C1 ∧
            H * H ⊆ X * H) ∧
          (H.card : ℝ) ≤ (C2 : ℝ) * K ^ C2 * (A.card : ℝ) ∧
          (∃ g : G, (A.card : ℝ) / ((C2 : ℝ) * K ^ C2) ≤ (((g • H) ∩ A).card : ℝ))

end WantedExt.GraphTheory.NoncommutativeBalogSzemerediGowers
