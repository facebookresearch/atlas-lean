/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.TracelessRotation.Chamber
public import Mathlib.Topology.Algebra.Group.Quotient
import MathlibExt.LinearAlgebra.Matrix.OrthogonalCompact
import Mathlib.Tactic

/-!
# The rotation orbit topology in spectral gap coordinates
-/

public noncomputable section
open Matrix Set Function Topology NNReal
namespace Topology.TracelessRotation

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "G" => specialOrthogonalGroup (Fin 3) ℝ
local notation "Q" => Quotient (MulAction.orbitRel G space)

/-- **Orbit of a section point.** The rotation orbit of `sectionMatrix u` in the orbit space. -/
@[expose]
def orbitSection (u : ℝ≥0 × ℝ≥0) : Q := Quotient.mk _ (sectionMatrix u)

lemma orbitSection_bijective : Bijective orbitSection := by
  constructor
  · intro u v e; have eq := Quotient.exact e
    have ⟨_,_,un⟩ := unique_gaps (sectionMatrix u)
    exact (un u (MulAction.mem_orbit_self _)).trans (un v eq).symm
  · rintro ⟨A⟩; obtain ⟨u,h,_⟩ := unique_gaps A; exact ⟨u,(Quotient.sound h).symm⟩

/-- **Rotation orbits of traceless symmetric three-by-three matrices form a closed quadrant.**
With its quotient topology the space of rotation conjugacy classes is homeomorphic to the two
nonnegative real spectral gaps. Its inverse sends the gaps to the orbit of the unique ordered
trace-zero diagonal with those consecutive differences.

Source: Identifying the orbit space is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.10x, printed p. 158.
The marked gap coordinates are derived here. -/
def quadrant : Q ≃ₜ (ℝ≥0 × ℝ≥0) := by
  let e := Equiv.ofBijective orbitSection orbitSection_bijective
  have : ContinuousInv G := ⟨by
    apply Continuous.subtype_mk; exact continuous_subtype_val.matrix_transpose⟩
  have : ContinuousSMul G space := ⟨continuous_rotation⟩
  exact (e.toHomeomorphOfContinuousClosed (continuous_quotient_mk'.comp section_closed.continuous)
    ((MulAction.isClosedMap_quotient (α := G) (β := space)).comp section_closed.isClosedMap)).symm

lemma quadrant_read (u : ℝ≥0 × ℝ≥0) : quadrant (orbitSection u) = u :=
  quadrant.apply_symm_apply u

lemma orbit_coordinates (A : space) (u : ℝ≥0 × ℝ≥0) : quadrant (Quotient.mk _ A) = u ↔
    A ∈ MulAction.orbit G (sectionMatrix u) := by
  conv_lhs => rw [← quadrant_read u, quadrant.injective.eq_iff]
  exact Quotient.eq

/-- **Each rotation orbit has the coset topology of its stabilizer.**
For a real symmetric traceless three-by-three matrix, the orbit as a matrix subspace is
homeomorphic to the group of proper rotations modulo its stabilizer. The coset of a rotation
maps to its actual conjugate of the marked matrix.

Source: Derived here for the orbit and isotropy groups posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, printed p. 158; 29.Jx states
the compact-group orbit homeomorphism used here, and 29.10x asks for these rotation orbits. -/
def orbit_chart (A : space) : (G ⧸ MulAction.stabilizer G A) ≃ₜ MulAction.orbit G A := by
  let e := (MulAction.orbitEquivQuotientStabilizer G A).symm
  have hc : Continuous e := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    ((continuous_rotation.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

lemma orbit_read (A : space) (R : G) : (orbit_chart A (R : G ⧸ _)).val = R • A := by rfl

end Topology.TracelessRotation
