/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# RECTANGULAR SPIRAL GALAXIES is NP-complete

Source:
E. D. Demaine, M. Löffler and C. Schmidt, "Rectangular Spiral Galaxies are still hard",
Computational Geometry 110 (2023), 101949, doi:10.1016/j.comgeo.2022.101949, Section 1
(Rectangular Galaxies) and Theorem 2.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.SpiralGalaxiesWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies

/-!
# RECTANGULAR SPIRAL GALAXIES is NP-complete

Rectangular Galaxies (Demaine, Löffler and Schmidt, Section 1) is Spiral Galaxies in which the
polyomino galaxies are required to be rectangles, an additional restriction beyond `180°`
rotational symmetry around the unique center contained in each rectangle. The question is
whether the puzzle has such a solution. Demaine, Löffler and Schmidt show it NP-complete even
for puzzles whose solutions use only `1 × 1`, `1 × 3` and `3 × 1` galaxies (Theorem 2).

The board, the centres (doubled coordinates) and the galaxy conditions are those of
`MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies`; the extra condition is that every galaxy
is an axis-parallel rectangle of cells, rows `r₁ ≤ r < r₂` and columns `c₁ ≤ c < c₂`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: a Spiral Galaxies puzzle, drawn on its doubled lattice
(`SpiralGalaxies.SpiralGalaxiesInstance`). -/
abbrev RectangularSpiralGalaxiesInstance := SpiralGalaxies.SpiralGalaxiesInstance

/-- Well-formedness: that of the Spiral Galaxies puzzle (a board with `m, n ≥ 1`). -/
def WellFormed (i : RectangularSpiralGalaxiesInstance) : Prop :=
  SpiralGalaxies.WellFormed i

/-- The puzzle has a Spiral Galaxies solution (`SpiralGalaxies.IsSolution`) all of whose galaxies
are rectangles of cells. -/
def RectangularSpiralGalaxiesFeasible (i : RectangularSpiralGalaxiesInstance) : Prop :=
  ∃ g : Fin (SpiralGalaxies.rows i) × Fin (SpiralGalaxies.cols i) →
      Fin (SpiralGalaxies.centres i).length, SpiralGalaxies.IsSolution i g ∧
    ∀ j : Fin (SpiralGalaxies.centres i).length, ∃ r₁ r₂ c₁ c₂ : ℕ,
      ∀ p : Fin (SpiralGalaxies.rows i) × Fin (SpiralGalaxies.cols i),
      g p = j ↔ (r₁ ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < r₂ ∧ c₁ ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) < c₂)

open Classical in
/-- RECTANGULAR SPIRAL GALAXIES as a decision problem over bitstrings. -/
noncomputable def rectangularSpiralGalaxiesDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := RectangularSpiralGalaxiesInstance) x with
  | some i => decide (WellFormed i ∧ RectangularSpiralGalaxiesFeasible i)
  | none => false

/-- **RECTANGULAR SPIRAL GALAXIES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted rectangularSpiralGalaxies_mem_NP :
    rectangularSpiralGalaxiesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to RECTANGULAR SPIRAL GALAXIES.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Demaine, Löffler and Schmidt (2023), Theorem 2. -/
public theorem_wanted satDec_polyManyOneRed_rectangularSpiralGalaxies :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rectangularSpiralGalaxiesDec

end MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies
