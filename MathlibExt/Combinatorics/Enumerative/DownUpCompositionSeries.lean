/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-! # Down/up compositions counted by weight, length and final part -/

@[expose] public section
namespace MetaMathlibExt

/-- The last index $k - 1$ of a tuple with $k > 0$ parts lies in `Fin k`, that is, $k - 1 < k$. -/
theorem downUpCompositionCount_last_lt {k : ℕ} (h : 0 < k) : k - 1 < k :=
  Nat.sub_lt h Nat.one_pos

/-- **Down/up compositions.** A down/up (descending wiggly) composition of $n$ with $k$ parts is a
sequence $(\sigma_1, \dots, \sigma_k)$ of positive integers with sum $n$ such that
$\sigma_1 > \sigma_2 < \sigma_3 > \sigma_4 < \cdots$, that is, $\sigma_i > \sigma_{i+1}$ for odd
$i$ and $\sigma_i < \sigma_{i+1}$ for even $i$. For $n, k, j \ge 0$, $w(n, k, j)$ is the number of
down/up compositions of $n$ with $k$ parts whose last part $\sigma_k$ equals $j$, where the empty
composition ($k = 0$) is taken to have last part $0$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Section 3 (the set `W`, OEIS A025049). -/
def downUpCompositionCount (n k j : ℕ) : ℕ :=
  ((Finset.Nat.antidiagonalTuple k n).filter fun c =>
    (∀ i, 0 < c i) ∧
      (∀ i i' : Fin k, (i' : ℕ) = i + 1 →
        ((i : ℕ) % 2 = 0 → c i' < c i) ∧ ((i : ℕ) % 2 = 1 → c i < c i')) ∧
      (if h : 0 < k then c ⟨k - 1, downUpCompositionCount_last_lt h⟩ else 0) = j).card

/-- **Generating function of down/up compositions with an even number of parts.** $F(x, y, z)$ is
the formal power series in $\mathbb{Q}[[x, y, z]]$ whose coefficient of $x^n y^k z^j$ is the
number of down/up compositions of $n$ with $k$ parts and last part $j$ when $k$ is even, and $0$
when $k$ is odd. The empty composition, with last part $0$, contributes the constant term $1$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Section 3.1 (definition of `F`). -/
noncomputable def downUpEvenGF : MvPowerSeries (Fin 3) ℚ := fun e =>
  if e 1 % 2 = 0 then (downUpCompositionCount (e 0) (e 1) (e 2) : ℚ) else 0

end MetaMathlibExt
