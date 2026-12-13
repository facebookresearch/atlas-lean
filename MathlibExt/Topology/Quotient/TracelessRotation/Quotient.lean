/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.TracelessRotation.Chamber
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Star.Unitary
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

private lemma compact_rotations : CompactSpace G := by
  apply isCompact_iff_compactSpace.mp
  have closed : IsClosed (G : Set M) := by
    change IsClosed ((unitary M : Set M) ∩ {A : M | A.det = 1})
    exact isClosed_unitary.inter (isClosed_eq continuous_id.matrix_det continuous_const)
  let box : Set M := univ.pi (fun _ : Fin 3 => univ.pi (fun _ : Fin 3 => Icc (-1:ℝ) 1))
  have compact : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  apply compact.of_isClosed_subset closed; intro A h i _ j _
  have e := congrArg (fun B : M => B i i) (orthoR (⟨A,h⟩ : G))
  change ((⟨A,h⟩ : G).val*(⟨A,h⟩ : G).valᵀ) i i = (1 : M) i i at e
  have one : ∑ k, A i k ^ 2 = 1 := by simpa [Matrix.mul_apply,sq] using e
  have le := Finset.single_le_sum (f := fun k => A i k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [one] at le; exact ⟨by nlinarith,by nlinarith⟩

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
trace-zero diagonal with those consecutive differences. No eigenframe is chosen continuously.

Source: Identifying the orbit space is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§29, Problem 29.10x, printed p. 158. The marked gap coordinates are derived here. -/
def quadrant : Q ≃ₜ (ℝ≥0 × ℝ≥0) := by
  let e := Equiv.ofBijective orbitSection orbitSection_bijective
  have : CompactSpace G := compact_rotations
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
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§29, printed p. 158; 29.Jx states the compact-group orbit homeomorphism used here, and
29.10x asks for these rotation orbits. -/
def orbit_chart (A : space) : (G ⧸ MulAction.stabilizer G A) ≃ₜ MulAction.orbit G A := by
  have : CompactSpace G := compact_rotations
  let e := (MulAction.orbitEquivQuotientStabilizer G A).symm
  have hc : Continuous e := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    ((continuous_rotation.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

lemma orbit_read (A : space) (R : G) : (orbit_chart A (R : G ⧸ _)).val = R • A := by rfl

end Topology.TracelessRotation
