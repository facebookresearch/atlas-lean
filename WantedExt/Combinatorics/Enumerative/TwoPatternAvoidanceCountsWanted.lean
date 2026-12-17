/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Inv
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Combinatorics.Enumerative.AscentDescent123132
public import MathlibExt.Combinatorics.Enumerative.AscentDescent132321
public import MathlibExt.Combinatorics.Enumerative.AscentDescent213231
public import MathlibExt.Combinatorics.Enumerative.PermutationStatistics
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import WantedExt.Combinatorics.Enumerative.OddFibonacciWanted
public import MathlibExt.Combinatorics.Enumerative.TwoPatternAvoidanceCountsTwoPatternAvoiderCountLengthThree

/-!
# Permutations avoiding two patterns of length three

The enumeration of `S_n(τ, ρ)` for pairs of length-`3` patterns (Simion and
Schmidt), as recalled in Han, *Joint Distributions of 10 Classical Statistics
over Permutations Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article
A18, Theorem 1. The definition `twoPatternAvoiderCount` is defined, and the theorem
`twoPatternAvoiderCount_length_three` is proved, in
`MathlibExt.Combinatorics.Enumerative.TwoPatternAvoidanceCountsTwoPatternAvoiderCountLengthThree`.
Patterns are permutations of `Fin 3` built from zero-based
one-line values by `pattern3` (e.g. `pattern3 ![0, 1, 2]` is `123`); containment is
the classical `HasPattern` of `OddFibonacciWanted`.

The joint distribution of the ten statistics `asc`, `des`, `lrmax`, `rlmax`, `lrmin`, `rlmin`,
`dasc`, `ddes`, `pk`, `vl` (Section 1 of the source) is the power series `classicalStatGF` over
`MvPolynomial (Fin 10) ℚ`, defined in `MathlibExt.Combinatorics.Enumerative.AscentDescent132321`,
where its closed form for $132$ and $321$ (Theorem 3) is proved. The closed forms of Theorems 2
and 5 are stated here after clearing denominators. Theorems 4 and 6 and Corollary 5 are false as
printed and are not stated.
-/

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

@[expose] public section

/-- **Permutations of length three avoiding $123$ and $132$.** Exactly $4$ permutations of
$\{0, 1, 2\}$ avoid both patterns $123$ and $132$, that is, $A_3(123, 132) = 4$: of the six
permutations of length $3$, only $123$ and $132$ themselves are excluded.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 1. -/
public theorem twoPatternAvoiderCount_three_123_132 :
    twoPatternAvoiderCount 3 (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1]) = 4 := by
  decide

/-- **Permutations of length four avoiding $132$ and $321$.** Exactly $7$ permutations of
$\{0, 1, 2, 3\}$ avoid both patterns $132$ and $321$, that is,
$A_4(132, 321) = 7 = 1 + \binom{4}{2}$.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 1. -/
public theorem twoPatternAvoiderCount_four_132_321 :
    twoPatternAvoiderCount 4 (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) = 7 := by
  decide

/-- **Ascents and descents of $123$ and $132$.** Writing permutations of $\{0, 1, 2\}$ in
one-based one-line notation, the identity $123$ has two ascents and no descents,
$\operatorname{asc}(123) = 2$ and $\operatorname{des}(123) = 0$, and $132$ has one of each,
$\operatorname{asc}(132) = \operatorname{des}(132) = 1$.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Section 1 (`asc`, `des`). -/
public theorem permAscents_permDescents_small :
    permAscents (1 : Equiv.Perm (Fin 3)) = 2 ∧ permDescents (1 : Equiv.Perm (Fin 3)) = 0 ∧
      permAscents (pattern3 ![0, 2, 1]) = 1 ∧ permDescents (pattern3 ![0, 2, 1]) = 1 := by
  decide

/-- **Left-to-right and right-to-left extrema of $132$ and $213$.** Writing permutations of
$\{0, 1, 2\}$ in one-based one-line notation, $132$ has $2$ left-to-right maxima, $2$
right-to-left maxima, $1$ left-to-right minimum and $2$ right-to-left minima, and $213$ has $2$
left-to-right maxima, $1$ right-to-left maximum, $2$ left-to-right minima and $2$ right-to-left
minima.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Section 1
(`lrmax`, `rlmax`, `lrmin`, `rlmin`). -/
public theorem permExtrema_small :
    permLeftToRightMaxCount (pattern3 ![0, 2, 1]) = 2 ∧
      permRightToLeftMaxCount (pattern3 ![0, 2, 1]) = 2 ∧
      permLeftToRightMinCount (pattern3 ![0, 2, 1]) = 1 ∧
      permRightToLeftMinCount (pattern3 ![0, 2, 1]) = 2 ∧
      permLeftToRightMaxCount (pattern3 ![1, 0, 2]) = 2 ∧
      permRightToLeftMaxCount (pattern3 ![1, 0, 2]) = 1 ∧
      permLeftToRightMinCount (pattern3 ![1, 0, 2]) = 2 ∧
      permRightToLeftMinCount (pattern3 ![1, 0, 2]) = 2 := by
  decide

/-- **Double ascents, double descents, peaks and valleys in length three.** Writing permutations
of $\{0, 1, 2\}$ in one-based one-line notation, and $\operatorname{dasc}$,
$\operatorname{ddes}$, $\operatorname{pk}$ and $\operatorname{vl}$ for the numbers of double
ascents, double descents, peaks and valleys, $\operatorname{dasc}(123) = 1$,
$\operatorname{ddes}(321) = 1$, $\operatorname{dasc}(132) = \operatorname{ddes}(132) = 0$,
$\operatorname{pk}(132) = 1$, $\operatorname{vl}(132) = 0$, $\operatorname{pk}(213) = 0$ and
$\operatorname{vl}(213) = 1$.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Section 1
(`dasc`, `ddes`, `pk`, `vl`). -/
public theorem permDoubleAscents_peaks_small :
    permDoubleAscents (pattern3 ![0, 1, 2]) = 1 ∧
      permDoubleDescents (pattern3 ![2, 1, 0]) = 1 ∧
      permDoubleAscents (pattern3 ![0, 2, 1]) = 0 ∧
      permDoubleDescents (pattern3 ![0, 2, 1]) = 0 ∧
      permPeaks (pattern3 ![0, 2, 1]) = 1 ∧ permValleys (pattern3 ![0, 2, 1]) = 0 ∧
      permPeaks (pattern3 ![1, 0, 2]) = 0 ∧ permValleys (pattern3 ![1, 0, 2]) = 1 := by
  decide

/-- **Ten classical statistics over permutations avoiding $123$ and $132$.** Let $F$ be the
joint generating function of the ten classical statistics over the permutations avoiding both
patterns $123$ and $132$: a formal power series in $x$ over
$\mathbb{Q}[p, q, u, v, s, t, y, z, \ell, m]$ in which $x$ marks the length and
$p, q, u, v, s, t, y, z, \ell, m$ mark the numbers of ascents, descents, left-to-right maxima,
right-to-left maxima, left-to-right minima, right-to-left minima, double ascents, double
descents, peaks and valleys, respectively. Then
$$
(1 - \ell m p q s v x^2 - q s x z - q s v x z + q^2 s^2 v x^2 z^2)\, F = 1 +
s x \bigl(t u v + p t^2 u^2 v x - q(\ell m p v x + z + v z)\bigr) +
q^2 s^3 t u v^2 x^3 \bigl(\ell p u x (m - z) + z(-1 - m p t u x + z + p t u x z)\bigr) +
q s^2 v x^2 \bigl(q z^2 + p t^2 u x \bigl(m(u + v) - u(1 + v) z\bigr) +
t u \bigl(-z - v(-1 + \ell p (m - u) x + z)\bigr)\bigr).
$$

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 2
(`integers-2026-A18-thm-2`). -/
public theorem_wanted classicalStatGF_123_132 :
    let x : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.X
    let p : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 0)
    let q : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 1)
    let u : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 2)
    let v : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 3)
    let s : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 4)
    let t : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 5)
    let y : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 6)
    let z : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 7)
    let ℓ : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 8)
    let m : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 9)
    (1 - ℓ * m * p * q * s * v * x ^ 2 - q * s * x * z - q * s * v * x * z + q ^ 2 * s ^ 2 * v *
        x ^ 2 * z ^ 2) *
        classicalStatGF (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1]) =
      1 + s * x * (t * u * v + p * t ^ 2 * u ^ 2 * v * x - q * (ℓ * m * p * v * x + z + v * z))
        + q ^ 2 * s ^ 3 * t * u * v ^ 2 * x ^ 3 * (ℓ * p * u * x * (m - z) + z * (-1 - m * p * t * u
        * x + z + p * t * u * x * z)) + q * s ^ 2 * v * x ^ 2 * (q * z ^ 2 + p * t ^ 2 * u * x * (m
        * (u + v) - u * (1 + v) * z) + t * u * (-z - v * (-1 + ℓ * p * (m - u) * x + z)))

/-- **Ten classical statistics over permutations avoiding $213$ and $231$.** Let $F$ be the
joint generating function of the ten classical statistics over the permutations avoiding both
patterns $213$ and $231$: a formal power series in $x$ over
$\mathbb{Q}[p, q, u, v, s, t, y, z, \ell, m]$ in which $x$ marks the length and
$p, q, u, v, s, t, y, z, \ell, m$ mark the numbers of ascents, descents, left-to-right maxima,
right-to-left maxima, left-to-right minima, right-to-left minima, double ascents, double
descents, peaks and valleys, respectively. Then
$(1 - ptuxy)(1 - qsvxz)\bigl((1 - ptxy)(1 - qvxz) - \ell mpqtvx^2\bigr)\, F$ equals
$$
svx\Bigl(qz(qvxz - 1) + p^2t^3u^2x^2y\bigl(\ell(m - 1)qvx - (y - 1)(qvxz - 1)\bigr) +
t\bigl(u(1 - qvxz)(1 + pqxyz) + pqxz(\ell mqvx + y - qvxyz)\bigr) -
pt^2ux\bigl(-\ell quvx - u(y - 1)(qvxz - 1) + (1 + pqxyz)(\ell mqvx + y - qvxyz)\bigr)\Bigr) -
qs^2tuv^2x^2\Bigl(mptx(ptuxy - 1)\bigl(1 + (\ell - 1)qvxz\bigr) -
(ptxy - 1)\bigl((1 - z)(qvxz - 1) +
ptux\bigl(z(1 + \ell qvx - qvxz) + y(z - 1)(qvxz - 1)\bigr)\bigr)\Bigr) +
(ptuxy - 1)\bigl(\ell mpqtvx^2 - (1 - ptxy)(1 - qvxz)\bigr).
$$

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 5
(`integers-2026-A18-thm-5`). -/
public theorem_wanted classicalStatGF_213_231 :
    let x : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.X
    let p : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 0)
    let q : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 1)
    let u : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 2)
    let v : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 3)
    let s : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 4)
    let t : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 5)
    let y : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 6)
    let z : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 7)
    let ℓ : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 8)
    let m : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 9)
    ((1 - p * t * u * x * y) * (1 - q * s * v * x * z) * ((1 - p * t * x * y) * (1 - q * v * x * z)
        - ℓ * m * p * q * t * v * x ^ 2)) *
        classicalStatGF (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0]) =
      s * v * x * (q * z * (q * v * x * z - 1) + p ^ 2 * t ^ 3 * u ^ 2 * x ^ 2 * y * (ℓ * (m - 1) *
        q * v * x - (y - 1) * (q * v * x * z - 1)) + t * (u * (1 - q * v * x * z) * (1 + p * q * x *
        y * z) + p * q * x * z * (ℓ * m * q * v * x + y - q * v * x * y * z)) - p * t ^ 2 * u * x *
        (-ℓ * q * u * v * x - u * (y - 1) * (q * v * x * z - 1) + (1 + p * q * x * y * z) * (ℓ * m *
        q * v * x + y - q * v * x * y * z))) - q * s ^ 2 * t * u * v ^ 2 * x ^ 2 * (m * p * t * x *
        (p * t * u * x * y - 1) * (1 + (ℓ - 1) * q * v * x * z) - (p * t * x * y - 1) * ((1 - z) *
        (q * v * x * z - 1) + p * t * u * x * (z * (1 + ℓ * q * v * x - q * v * x * z) + y * (z - 1)
        * (q * v * x * z - 1)))) + (p * t * u * x * y - 1) * (ℓ * m * p * q * t * v * x ^ 2 - (1 - p
        * t * x * y) * (1 - q * v * x * z))

end

end MetaMathlibExt
