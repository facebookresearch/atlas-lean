/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Curie's symmetry principle -/

namespace WantedExt.Physics

open Matrix
open scoped InnerProductSpace Matrix

universe u v w

private abbrev Vector3 := Fin 3 → ℝ
private abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Orthogonal3 := Matrix.orthogonalGroup (Fin 3) ℝ

private def polar (g : Orthogonal3) (v : Vector3) : Vector3 := g.val *ᵥ v

private noncomputable def axial (g : Orthogonal3) (v : Vector3) : Vector3 :=
  g.val.det • polar g v

@[instance_reducible]
private def polarAction : MulAction Orthogonal3 Vector3 where
  smul := polar
  one_smul v := one_mulVec v
  mul_smul g h v := (mulVec_mulVec v g.val h.val).symm

@[instance_reducible]
private noncomputable def axialAction : MulAction Orthogonal3 Vector3 where
  smul := axial
  one_smul v := by
    change (1 : Matrix3).det • ((1 : Matrix3) *ᵥ v) = v
    simp
  mul_smul g h v := by
    change (g.val * h.val).det • ((g.val * h.val) *ᵥ v) =
      g.val.det • (g.val *ᵥ (h.val.det • (h.val *ᵥ v)))
    rw [det_mul, mulVec_smul, mulVec_mulVec, mul_smul]

private def polarStabilizer (v : Vector3) : Subgroup Orthogonal3 :=
  letI := polarAction
  MulAction.stabilizer Orthogonal3 v

private noncomputable def axialStabilizer (v : Vector3) : Subgroup Orthogonal3 :=
  letI := axialAction
  MulAction.stabilizer Orthogonal3 v

private def inversion : Orthogonal3 :=
  ⟨-(1 : Matrix3), by rw [mem_orthogonalGroup_iff]; simp⟩

private def reflectsPlane (g : Orthogonal3) (n : Vector3) : Prop :=
  let normal : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 n
  ∀ v : Vector3, WithLp.toLp 2 (polar g v) = (ℝ ∙ normal)ᗮ.reflection (WithLp.toLp 2 v)

/-- **Curie's symmetry principle.** For two actions of a group `G` and a map `Φ` commuting with
those actions, the stabilizer of each `x` is contained in the stabilizer of `Φ x`. Equivalently, an
element moving `Φ x` also moves `x`. The inclusion can be strict, as for the constant zero map
on polar vectors.

On `ℝ³`, the polar action of `g ∈ O(3)` is matrix multiplication, and the axial action is the
same multiplication times `det g`. The stabilizer of a nonzero polar vector `E` consists of
proper rotations fixing `E` and reflections in planes containing `E`. It is isomorphic to `O(2)`;
it contains neither inversion `-I` nor reflection in the plane normal to `E`. The stabilizer of a
nonzero axial vector `B` consists of the matrices `±R`, with `R ∈ SO(3)` fixing `B` as an ordinary
vector. It is isomorphic to `SO(2) × ℤ/2`, contains inversion and reflection in the plane normal
to `B`, and contains no reflection in a plane containing `B`. A plane with nonzero normal `n`
contains the vector `v` when `n ⬝ᵥ v = 0`.

Every response from axial to polar vectors or from polar to axial vectors that commutes with the
respective actions of all of `O(3)` is the zero map. A subgroup containing inversion has no
nonzero fixed polar vector, while inversion fixes every axial vector.

Source: P. Curie, *Sur la symétrie dans les phénomènes physiques, symétrie d'un champ électrique
et d'un champ magnétique*, J. Phys. Theor. Appl. 3 (1894), 393–415, §§I and IV,
https://doi.org/10.1051/jphystap:018940030039300. Curie states the symmetry principle and
identifies the electric and magnetic symmetry groups. The source does not prove the abstract
group-action statement, the group isomorphisms, or the zero-response assertions for arbitrary
equivariant maps in the form below. -/
public theorem_wanted curieSymmetryPrinciple :
    (∀ (G : Type u) (X : Type v) (Y : Type w) [Group G] [MulAction G X] [MulAction G Y]
        (Φ : X → Y), (∀ (g : G) (x : X), Φ (g • x) = g • Φ x) →
      (∀ x, MulAction.stabilizer G x ≤ MulAction.stabilizer G (Φ x)) ∧
        ∀ (g : G) (x : X), g • Φ x ≠ Φ x → g • x ≠ x) ∧
    (∃ e : Vector3, polarStabilizer e < polarStabilizer 0) ∧
    (∀ e : Vector3, e ≠ 0 →
      (∀ g : Orthogonal3, g ∈ polarStabilizer e ↔
        (g.val.det = 1 ∧ polar g e = e) ∨
        ∃ n : Vector3, n ≠ 0 ∧ n ⬝ᵥ e = 0 ∧ reflectsPlane g n) ∧
      Nonempty (polarStabilizer e ≃* Matrix.orthogonalGroup (Fin 2) ℝ) ∧
      inversion ∉ polarStabilizer e ∧
      ∀ g : Orthogonal3, reflectsPlane g e → g ∉ polarStabilizer e) ∧
    (∀ b : Vector3, b ≠ 0 →
      (∀ g : Orthogonal3, g ∈ axialStabilizer b ↔
        ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          R.val *ᵥ b = b ∧ (g.val = R.val ∨ g.val = -R.val)) ∧
      Nonempty (axialStabilizer b ≃*
        (Matrix.specialOrthogonalGroup (Fin 2) ℝ × Multiplicative (ZMod 2))) ∧
      inversion ∈ axialStabilizer b ∧
      (∃ g : Orthogonal3, reflectsPlane g b ∧ g ∈ axialStabilizer b) ∧
      ∀ (g : Orthogonal3) (n : Vector3), n ≠ 0 → n ⬝ᵥ b = 0 →
        reflectsPlane g n → g ∉ axialStabilizer b) ∧
    (∀ P : Vector3 → Vector3, (∀ g b, P (axial g b) = polar g (P b)) → P = 0) ∧
    (∀ M : Vector3 → Vector3, (∀ g e, M (polar g e) = axial g (M e)) → M = 0) ∧
    (∀ H : Subgroup Orthogonal3, inversion ∈ H → ∀ e : Vector3,
      (∀ g ∈ H, polar g e = e) ↔ e = 0) ∧
    ∀ b : Vector3, axial inversion b = b

end WantedExt.Physics
