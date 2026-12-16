/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate
public import MathlibExt.InformationTheory.BinaryKrawtchouk
import Batteries.Util.ProofWanted

/-! # The Delsarte linear program on the binary cube -/

public section

namespace MathlibExt.InformationTheory

open Finset MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate

/-- **Delsarte's linear programming bound.** For natural $n,d$, let $A(n,d)$ be the greatest
size of a binary length-$n$ code with distinct words at Hamming distance at least $d$. With
$K_k$ the binary length-$n$ Krawtchouk polynomials, maximize $\sum_{i=0}^n a_i$ over nonnegative
real $a_i$ with $a_0=1$, $a_i=0$ for $0<i<d$, and $\sum_{i=0}^n a_iK_k(i)\ge0$ for each
$0\le k\le n$. The maximum exists and bounds $A(n,d)$ from above. In particular, for real
coefficients $b_0>0$ and $b_k\ge0$ for $1\le k\le n$, put $f(i)=\sum_{k=0}^n b_kK_k(i)$.
If $f(i)\le0$ at each integer $d\le i\le n$, then $A(n,d)\le f(0)/b_0$.

Source: R. J. McEliece, E. R. Rodemich, H. Rumsey and L. R. Welch, [*New upper bounds on the rate of a code via the Delsarte–MacWilliams inequalities*](https://doi.org/10.1109/TIT.1977.1055688), IEEE Transactions on Information Theory 23(2) (1977), §II, (2.2)–(2.4), p. 159, and §III, Theorem 1, p. 161. -/
theorem_wanted delsarteLinearProgrammingBound (n d : ℕ) :
    let K := fun k i : Fin (n + 1) ↦ Rat.castHom ℝ ((binaryKrawtchouk n k).eval (i : ℚ))
    let values : Set ℝ := {s | ∃ a : Fin (n + 1) → ℝ, a 0 = 1 ∧ (∀ i, 0 ≤ a i) ∧
      (∀ i, 0 < i.val → i.val < d → a i = 0) ∧ (∀ k, 0 ≤ ∑ i, a i * K k i) ∧ s = ∑ i, a i}
    (∃ best : ℝ, IsGreatest values best ∧ (codeNumber n d : ℝ) ≤ best) ∧
      ∀ b : Fin (n + 1) → ℝ, 0 < b 0 → (∀ k, k ≠ 0 → 0 ≤ b k) →
        let f := fun i ↦ ∑ k, b k * K k i
        (∀ i, d ≤ i.val → f i ≤ 0) → (codeNumber n d : ℝ) ≤ f 0 / b 0

end MathlibExt.InformationTheory
