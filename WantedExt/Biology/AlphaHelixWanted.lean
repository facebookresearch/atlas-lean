/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace WantedExt.Biology.AlphaHelixWanted

/-- Three-dimensional Euclidean coordinates, with lengths measured in ångströms. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- An ideal circular helical backbone, given by three real numbers and three points of
three-dimensional Euclidean space: the radius `radiusAngstrom` and the pitch `pitchAngstrom`,
both in ångströms, the residues per turn `residuesPerTurn` (the continuous residue-coordinate
advance in one complete turn), and the N, H and carbonyl O offsets `nitrogenOffset`,
`hydrogenOffset` and `carbonylOxygenOffset`. No condition is imposed on these six values.
Residues are indexed by `ℤ` in the N-to-C direction, and the offsets are fixed in a frame
rotating with each residue. Every residue has an N–H donor and a C=O acceptor; chain ends
and defects are omitted. -/
structure HelicalBackbone where
  radiusAngstrom : ℝ
  /-- Continuous residue-coordinate advance in one complete turn. -/
  residuesPerTurn : ℝ
  pitchAngstrom : ℝ
  nitrogenOffset : Point
  hydrogenOffset : Point
  carbonylOxygenOffset : Point

/-- The backbone point at continuous residue coordinate `t`: with r = `radiusAngstrom`,
n = `residuesPerTurn` and p = `pitchAngstrom`, it is
(r cos(2πt/n), r sin(2πt/n), p t/n), at distance |r| from the third coordinate axis
and at height p t/n along it. Division by zero gives zero, so for n = 0 the point is
(r, 0, 0) for every t. Integer coordinates mark residues; when n ≠ 0, a turn advances
`t` by n and the height by p. -/
noncomputable def HelicalBackbone.position (h : HelicalBackbone) (t : ℝ) : Point :=
  WithLp.toLp 2 ![
    h.radiusAngstrom * Real.cos (2 * Real.pi * t / h.residuesPerTurn),
    h.radiusAngstrom * Real.sin (2 * Real.pi * t / h.residuesPerTurn),
    h.pitchAngstrom * t / h.residuesPerTurn]

/-- An atom's position is the backbone position plus its fixed local offset rotated
through the residue's helical angle about the pitch axis. -/
noncomputable def HelicalBackbone.atomPosition
    (h : HelicalBackbone) (offset : Point) (i : ℤ) : Point :=
  let θ := 2 * Real.pi * (i : ℝ) / h.residuesPerTurn
  h.position (i : ℝ) + WithLp.toLp 2 ![
    offset 0 * Real.cos θ - offset 1 * Real.sin θ,
    offset 0 * Real.sin θ + offset 1 * Real.cos θ,
    offset 2]

/-- Fixed geometric bonding surrogate for donor N–H at `j` and carbonyl O at `i`:
N–O distance is at most 2.8 Å, and H lies strictly between N and O on a straight line.
The cutoff refers to N–O, not H–O. The value 2.8 Å is the N–H····O distance that
J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.9, gives for the α helix;
reading it as the N–O distance, using it as an upper bound and requiring exact
collinearity are ideal-model conventions, and McMurry states none of them. -/
noncomputable def HelicalBackbone.nhCarbonylHydrogenBond
    (h : HelicalBackbone) (j i : ℤ) : Prop :=
  let n := h.atomPosition h.nitrogenOffset j
  let hydrogen := h.atomPosition h.hydrogenOffset j
  let o := h.atomPosition h.carbonylOxygenOffset i
  0 < dist n hydrogen ∧
  0 < dist hydrogen o ∧
  dist n o ≤ 14 / 5 ∧
  dist n o = dist n hydrogen + dist hydrogen o

/-- An ideal regular α helix has 3.6 residues per turn and pitch 5.4 Å, with a
positive-radius circular backbone `HelicalBackbone.position`. These values are exact
idealizations; residues per turn is a continuous advance, and all lengths are in ångströms.
Residues are indexed by all integers in the N-to-C direction, with N–H and C=O groups at
every residue, omitting chain ends and missing-donor exceptions. Atom positions come from
fixed local N, H and carbonyl O offsets rotated and translated with the backbone.
The fixed geometric criterion `HelicalBackbone.nhCarbonylHydrogenBond` holds exactly when
the donor index `j` equals `i + 4`, where `i` is the acceptor index, excluding all other pairings.
The value 2.8 Å is the N–H····O distance that McMurry gives for the α helix; reading it as
the N–O distance, using it as an upper bound rather than an exact value, and requiring exact
collinearity are modeling conventions, and McMurry states none of them. McMurry gives the
3.6 residues per turn, the 5.4 Å pitch and the pairing of groups four residues apart.
Stabilization is represented only by these hydrogen bonds; no energy function or global
thermodynamic stability is asserted.

Sources: J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.9, "Protein Structure",
https://openstax.org/books/organic-chemistry/pages/26-9-protein-structure;
E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli,
*Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer (2025),
Chapter 2, Section III.A, "α-Helix", "Hydrogen bonds" and "Amino acids per turn". -/
public def_wanted alphaHelixModel :
    { h : HelicalBackbone //
      0 < h.radiusAngstrom ∧
      h.residuesPerTurn = 18 / 5 ∧
      h.pitchAngstrom = 27 / 5 ∧
      ∀ i j : ℤ, h.nhCarbonylHydrogenBond j i ↔ j = i + 4 }

end WantedExt.Biology.AlphaHelixWanted
