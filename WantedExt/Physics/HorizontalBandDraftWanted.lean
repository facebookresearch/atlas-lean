/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Order.Field.Rat

/-! # Draft lookup in a table of horizontal bands -/

namespace WantedExt.Physics

/-- Volume below a tabulated height, summing area times thickness over earlier bands. -/
public def horizontalBandVolume {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (k : Fin (n + 1)) : ℚ :=
  ∑ i : Fin n, if i.val < k.val then a i * (h i.succ - h i.castSucc) else 0

/-- The increasing finite scan selects the first band whose upper volume reaches `q`,
or `none` when no band qualifies. -/
public def horizontalBandIndex {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (q : ℚ) : Option (Fin n) :=
  Fin.find? fun i => decide (q ≤ horizontalBandVolume h a i.succ)

/-- Draft for a rational target volume `q`: write `Cᵢ` for the cumulative volume at height
`hᵢ` and `aᵢ` for band `i`'s area. Return `none` if `q < 0` or `q > Cₙ`. Otherwise choose
the least `i < n` with `q ≤ Cᵢ₊₁`; return `none` if there is no such band, and
`some (hᵢ + (q - Cᵢ) / aᵢ)` if there is one, using rational division
(division by zero gives zero). `none` is distinct from the rational height `some 0`. -/
public def horizontalBandDraft {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (q : ℚ) : Option ℚ :=
  if q < 0 ∨ horizontalBandVolume h a (Fin.last n) < q then none
  else (horizontalBandIndex h a q).map fun i =>
    h i.castSucc + (q - horizontalBandVolume h a i.castSucc) / a i

/-- A nonempty table has rational heights `0 = h₀ < ⋯ < hₙ` and positive rational band areas.
All quantities use one consistent system of length, area and volume units; `q` is volume,
not load mass. The prefix volumes start at zero and each increment is area times thickness.
They are strictly increasing and all divisors are nonzero.

The draft lookup rejects exactly the volumes outside `[0, Cₙ]`. For every in-range volume,
the increasing scan finds its first successful band `i : Fin n`. Earlier tests fail,
`Cᵢ ≤ q ≤ Cᵢ₊₁`, and `Cᵢ < q` when `i > 0`. The returned height is
`hᵢ + (q - Cᵢ) / aᵢ`. Zero volume returns `some 0`, full volume returns `some hₙ`, and every
positive shared knot selects the band below it. Empty tables, repeated heights and zero-area
bands are excluded hypotheses.

Sources: G. Strang and E. Herman, *Calculus Volume 2*, §2.2, “Determining Volumes by Slicing,”
the constant-cross-section cylinder,
https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing;
T. Driscoll and R. Braun, *Fundamentals of Numerical Computation*, §5.2, “Piecewise linear
interpolation,” Eq. (5.2.1), https://fncbook.com/pwlin/. Here the interpolation pairs are
(cumulative volume, height); the finite scan and lower-band knot convention specify the segment. -/
public theorem_wanted horizontalBandDraft_spec (n : ℕ) (hn : 0 < n)
    (h : Fin (n + 1) → ℚ) (hzero : h 0 = 0) (hh : StrictMono h)
    (a : Fin n → ℚ) (ha : ∀ i, 0 < a i) :
    let C := horizontalBandVolume h a
    let I := horizontalBandIndex h a
    let D := horizontalBandDraft h a
    C 0 = 0 ∧
    (∀ i : Fin n, C i.succ = C i.castSucc + a i * (h i.succ - h i.castSucc)) ∧
    StrictMono C ∧
    (∀ i : Fin n, 0 < h i.succ - h i.castSucc ∧ a i ≠ 0) ∧
    (∀ q : ℚ, D q = none ↔ q < 0 ∨ C (Fin.last n) < q) ∧
    (∀ q : ℚ, 0 ≤ q → q ≤ C (Fin.last n) →
      ∃ i : Fin n, I q = some i ∧
        (∀ j : Fin n, j < i → C j.succ < q) ∧
        C i.castSucc ≤ q ∧ q ≤ C i.succ ∧
        (0 < i.val → C i.castSucc < q) ∧
        D q = some (h i.castSucc + (q - C i.castSucc) / a i)) ∧
    D 0 = some 0 ∧
    D (C (Fin.last n)) = some (h (Fin.last n)) ∧
    (∀ i : Fin n, I (C i.succ) = some i ∧ D (C i.succ) = some (h i.succ))

end WantedExt.Physics
