/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.WangTilesWanted

/-- A unit square with fixed north, east, south and west edge colors.
Tiles are placed without rotation or reflection. -/
structure WangTile (Color : Type*) where
  north : Color
  east : Color
  south : Color
  west : Color

/-- A tiling assigns a member of the finite tile set to each integer lattice point. -/
abbrev Tiling {Color : Type*} (T : Finset (WangTile Color)) :=
  (ℤ × ℤ) → {t : WangTile Color // t ∈ T}

def IsValidAt {Color : Type*} {T : Finset (WangTile Color)}
    (t : Tiling T) (p : ℤ × ℤ) : Prop :=
  (t p).val.north = (t (p.1, p.2 + 1)).val.south ∧
  (t p).val.south = (t (p.1, p.2 - 1)).val.north ∧
  (t p).val.east = (t (p.1 + 1, p.2)).val.west ∧
  (t p).val.west = (t (p.1 - 1, p.2)).val.east

def IsValid {Color : Type*} {T : Finset (WangTile Color)} (t : Tiling T) : Prop :=
  ∀ p : ℤ × ℤ, IsValidAt t p

/-- Periodicity requires two nonparallel integer translations. -/
def IsPeriodic {Color : Type*} {T : Finset (WangTile Color)} (t : Tiling T) : Prop :=
  ∃ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 ≠ 0 ∧
    Function.Periodic t u ∧ Function.Periodic t v

def IsAperiodic {Color : Type*} (T : Finset (WangTile Color)) : Prop :=
  (∃ t : Tiling T, IsValid t) ∧ ¬ ∃ t : Tiling T, IsValid t ∧ IsPeriodic t

def IsNWDeterministic {Color : Type*} (T : Finset (WangTile Color)) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, s.north = t.north → s.west = t.west → s = t

/-- A square tiling matches all neighboring cells within the square;
edges on its outer boundary are unconstrained. -/
def IsValidSquare {Color : Type*} {T : Finset (WangTile Color)} {n : ℕ}
    (t : Fin n × Fin n → {s : WangTile Color // s ∈ T}) : Prop :=
  ∀ p q : Fin n × Fin n,
    (p.1 = q.1 ∧ p.2.val + 1 = q.2.val → (t p).val.north = (t q).val.south) ∧
    (p.1 = q.1 ∧ q.2.val + 1 = p.2.val → (t p).val.south = (t q).val.north) ∧
    (p.2 = q.2 ∧ p.1.val + 1 = q.1.val → (t p).val.east = (t q).val.west) ∧
    (p.2 = q.2 ∧ q.1.val + 1 = p.1.val → (t p).val.west = (t q).val.east)

/-- **Compactness for Wang tilings.** A finite set of fixed-orientation Wang tiles
that tiles arbitrarily large squares admits a valid tiling of the whole integer plane.
The hypothesis uses every square size, equivalently arbitrarily large sizes by restriction.
The ambient color type need not be finite, and no separate nonemptiness hypothesis is needed.

Source: J. Kari, "Theory of cellular automata: a survey", *Theoretical Computer Science*
334(1–3):3–33 (2005), Section 2.8. -/
theorem_wanted wang_tiling_compactness {Color : Type*} (T : Finset (WangTile Color))
    (hSquares : ∀ n : ℕ,
      ∃ t : Fin n × Fin n → {s : WangTile Color // s ∈ T}, IsValidSquare t) :
    ∃ t : Tiling T, IsValid t

end Cslib.WangTilesWanted
