/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas
import all MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasBishopsWhiteEqQuasi
import Mathlib.Tactic.LinearCombination

/-!
# Quasi-polynomial formula for bishops on black squares

This module proves `bishopsBlack_eq_quasi` for all natural board sizes and bishop counts. The
black-square count is the extended Stirling sum of `bishopsBlack_eq_sum`, which has
$\lfloor m/2 \rfloor = (m - \pi(m)) / 2$ in place of $\lceil m/2 \rceil$, so the expansion used
for `bishopsWhite_eq_quasi` applies with $z = \pi(m)$.

## References

* Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
  Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 10 (`jis-2025-25.8.6-thm-10`).
-/

namespace MetaMathlibExt

open Finset

/-- **Quasi-polynomial formula for bishops on the black squares.** Let $R_K(m, k)$ be the
number of nonattacking placements of $k$ bishops on the black squares $(i, j)$, with $i + j$
odd, of the board $\{1, \dots, m\}^2$, and let $c_{k,d}(z)$ be the constituent coefficients of
the bishop quasi-polynomials. For all natural numbers $m$ and $k$,
$$R_K(m, k) = \sum_{d=0}^{2k} c_{k,d}(\pi(m)) \, m^d$$
in $\mathbb{C}$, where $\pi(m) \in \{0, 1\}$ is the remainder of $m$ modulo $2$.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6,
[Theorem 10, (14), p. 10](https://cs.uwaterloo.ca/journals/JIS/VOL28/Santos/santos3.pdf#page=10). -/
public theorem bishopsBlack_eq_quasi (m k : ℕ) :
    (bishopsBlack m k : ℂ) =
      ∑ d ∈ range (2 * k + 1), bishopColorQuasiCoeff k d ((m % 2 : ℕ) : ℂ) * (m : ℂ) ^ d := by
  have h : 2 * (m / 2) = m - m % 2 := by omega
  have hc : (2 : ℂ) * ((m / 2 : ℕ) : ℂ) = m - (m % 2 : ℕ) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, h, Nat.cast_sub (Nat.mod_le m 2)]
  rw [bishopsBlack_eq_sum]
  push_cast
  exact colorSum_eq_quasi _ m k _ (Nat.div_le_self m 2) (by linear_combination hc / 2)

end MetaMathlibExt
