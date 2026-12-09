/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquares
import Mathlib.Tactic.Ring

/-!
# Choudhry's square-triple family (3.33)

Explicit polynomial witnesses verify the entries and their elementary symmetric functions,
including degenerate parameters. Source: Ajai Choudhry, *Three Integers Whose Sum, Product,
and the Sum of the Products of the Integers, Taken Two at a Time, Are Perfect Squares*,
INTEGERS 26 (2026), Article A35, Theorem 2, family (3.33).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresWanted

private abbrev shiftedQuartic (m n : ℤ) : ℤ :=
  m ^ 4 - 6 * m ^ 2 * n ^ 2 + n ^ 4

private abbrev firstDegreeTwelve (m n : ℤ) : ℤ :=
  m ^ 12 - 26 * m ^ 10 * n ^ 2 + 79 * m ^ 8 * n ^ 4
    - 44 * m ^ 6 * n ^ 6 + 79 * m ^ 4 * n ^ 8
    - 26 * m ^ 2 * n ^ 10 + n ^ 12

private abbrev secondDegreeTwelve (m n : ℤ) : ℤ :=
  m ^ 12 - 10 * m ^ 10 * n ^ 2 + 15 * m ^ 8 * n ^ 4
    - 204 * m ^ 6 * n ^ 6 + 15 * m ^ 4 * n ^ 8
    - 10 * m ^ 2 * n ^ 10 + n ^ 12

/-- **Choudhry's family (3.33) of square triples with square symmetric functions.** For all
integers $m$ and $n$, let $Q = m^4 - 6 m^2 n^2 + n^4$,
$P = m^{12} - 26 m^{10} n^2 + 79 m^8 n^4 - 44 m^6 n^6 + 79 m^4 n^8 - 26 m^2 n^{10} + n^{12}$ and
$R = m^{12} - 10 m^{10} n^2 + 15 m^8 n^4 - 204 m^6 n^6 + 15 m^4 n^8 - 10 m^2 n^{10} + n^{12}$,
and put $a = (m^4 - n^4)^2 Q^2 R^2$, $b = 64 m^4 n^4 (m^2 - n^2)^4 R^2$ and
$c = 4 m^2 n^2 (m^2 + n^2)^2 Q^2 P^2$. Then each of $a$, $b$, $c$, $a + b + c$, $ab + bc + ca$
and $abc$ is the square of an integer.

Source: Ajai Choudhry, "Three Integers Whose Sum, Product, and the Sum of the Products of the
Integers, Taken Two at a Time, Are Perfect Squares", Theorem 2, family (3.33). -/
theorem hasSquareElementarySymmetricFunctions_family333_and_entries_square
    (m n : ℤ) :
    let a := (m ^ 4 - n ^ 4) ^ 2 * (m ^ 4 - 6 * m ^ 2 * n ^ 2 + n ^ 4) ^ 2
      * (m ^ 12 - 10 * m ^ 10 * n ^ 2 + 15 * m ^ 8 * n ^ 4 - 204 * m ^ 6 * n ^ 6 + 15 * m ^ 4 *
        n ^ 8 - 10 * m ^ 2 * n ^ 10 + n ^ 12) ^ 2
    let b := 64 * m ^ 4 * n ^ 4 * (m ^ 2 - n ^ 2) ^ 4
      * (m ^ 12 - 10 * m ^ 10 * n ^ 2 + 15 * m ^ 8 * n ^ 4 - 204 * m ^ 6 * n ^ 6 + 15 * m ^ 4 *
        n ^ 8 - 10 * m ^ 2 * n ^ 10 + n ^ 12) ^ 2
    let c := 4 * m ^ 2 * n ^ 2 * (m ^ 2 + n ^ 2) ^ 2
      * (m ^ 4 - 6 * m ^ 2 * n ^ 2 + n ^ 4) ^ 2 * (m ^ 12 - 26 * m ^ 10 * n ^ 2 + 79 * m ^ 8 * n
        ^ 4 - 44 * m ^ 6 * n ^ 6 + 79 * m ^ 4 * n ^ 8 - 26 * m ^ 2 * n ^ 10 + n ^ 12) ^ 2
    HasSquareElementarySymmetricFunctions a b c ∧
      IsSquare a ∧ IsSquare b ∧ IsSquare c
 := by
  intro a b c
  have ha : IsSquare a := ⟨(m ^ 4 - n ^ 4) * shiftedQuartic m n *
      secondDegreeTwelve m n, by dsimp only [a]; ring⟩
  have hb : IsSquare b := ⟨8 * m ^ 2 * n ^ 2 * (m ^ 2 - n ^ 2) ^ 2 *
      secondDegreeTwelve m n, by dsimp only [b]; ring⟩
  have hc : IsSquare c := ⟨2 * m * n * (m ^ 2 + n ^ 2) * shiftedQuartic m n *
      firstDegreeTwelve m n, by dsimp only [c]; ring⟩
  have hsum : IsSquare (a + b + c) := by
    refine ⟨m ^ 20 - 14 * m ^ 18 * n ^ 2 + 13 * m ^ 16 * n ^ 4 +
      664 * m ^ 14 * n ^ 6 - 1806 * m ^ 12 * n ^ 8 + 3308 * m ^ 10 * n ^ 10 -
      1806 * m ^ 8 * n ^ 12 + 664 * m ^ 6 * n ^ 14 + 13 * m ^ 4 * n ^ 16 -
      14 * m ^ 2 * n ^ 18 + n ^ 20, ?_⟩
    dsimp only [a, b, c, shiftedQuartic, firstDegreeTwelve, secondDegreeTwelve]
    ring
  have hpairs : IsSquare (a * b + b * c + c * a) := by
    refine ⟨2 * m * n * (m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2) ^ 2 *
      shiftedQuartic m n * secondDegreeTwelve m n *
      (m ^ 16 - 24 * m ^ 14 * n ^ 2 + 284 * m ^ 12 * n ^ 4 -
        936 * m ^ 10 * n ^ 6 + 1606 * m ^ 8 * n ^ 8 - 936 * m ^ 6 * n ^ 10 +
        284 * m ^ 4 * n ^ 12 - 24 * m ^ 2 * n ^ 14 + n ^ 16), ?_⟩
    dsimp only [a, b, c, shiftedQuartic, firstDegreeTwelve, secondDegreeTwelve]
    ring
  exact ⟨⟨hsum, hpairs, (ha.mul hb).mul hc⟩, ha, hb, hc⟩

end MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresWanted
