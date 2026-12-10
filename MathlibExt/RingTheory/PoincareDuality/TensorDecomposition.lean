/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.TensorProduct
public import Mathlib.Algebra.Algebra.Equiv

/-!
# Bundled graded algebras and their tensor products

To run inductions over finite families of Poincaré duality algebras, such as the tensor products
`A*(M₁) ⊗ ⋯ ⊗ A*(M_k)` of Chow rings of matroids in the proof of the Hodge–Riemann relations of
K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
(2018), Section 7, we bundle a commutative `ℝ`-algebra with a grading by subspaces, a dimension
and a degree map into one structure, `GradedPDData`.

## Main definitions

* `GradedPDData`: a carrier type with `CommRing` and `Algebra ℝ` instances, a grading
  `ℕ → Submodule ℝ carrier`, a dimension `r` and a degree map `carrier →ₗ[ℝ] ℝ`;
  `GradedPDData.IsPD` says that it is a Poincaré duality algebra.
* `GradedPDData.tensor`: the tensor product, graded by `tensorGrading`, with degree `tensorDeg`
  and the sum of the dimensions; `GradedPDData.unit`: `ℝ` (lifted to the universe at hand),
  concentrated in degree `0`, of dimension `0`.
* `GradedPDData.Equiv`: an algebra isomorphism that maps each graded piece onto the corresponding
  graded piece, preserves the degree maps and the dimensions; `Equiv.refl`, `Equiv.symm`,
  `Equiv.trans`, `Equiv.tensorCongr`, `Equiv.tensorAssoc`, `Equiv.tensorComm`, `Equiv.tensorUnit`.

## Main results

* `GradedPDData.IsPD.tensor`, `GradedPDData.isPD_unit`, `GradedPDData.Equiv.isPD_iff`.
* `GradedPDData.Equiv.hodgeRiemann_iff`, `GradedPDData.Equiv.hardLefschetz_iff`: the
  Hodge–Riemann relations and the hard Lefschetz property are invariant under `Equiv`.
* `map_congr_tensorGrading`, `tensorDeg_congr`: tensor products of graded isomorphisms respect
  the tensor product gradings and degrees.
-/

@[expose] public section

namespace MathlibExt.RingTheory.PoincareDuality

open TensorProduct

universe u

section Congr

variable {R₁ R₂ R₁' R₂' : Type*} [CommRing R₁] [Algebra ℝ R₁] [CommRing R₂] [Algebra ℝ R₂]
  [CommRing R₁'] [Algebra ℝ R₁'] [CommRing R₂'] [Algebra ℝ R₂']
  {A₁ : ℕ → Submodule ℝ R₁} {A₂ : ℕ → Submodule ℝ R₂} {A₁' : ℕ → Submodule ℝ R₁'}
  {A₂' : ℕ → Submodule ℝ R₂'}

/-- If `e₁ : R₁ ≃ R₁'` maps each `A₁ q` onto `A₁' q` and `e₂ : R₂ ≃ R₂'` maps each `A₂ q` onto
`A₂' q`, then `e₁ ⊗ e₂` maps the degree `k` piece of `tensorGrading A₁ A₂` onto the degree `k`
piece of `tensorGrading A₁' A₂'`. -/
theorem map_congr_tensorGrading (e₁ : R₁ ≃ₐ[ℝ] R₁') (e₂ : R₂ ≃ₐ[ℝ] R₂')
    (h₁ : ∀ q, (A₁ q).map e₁.toLinearMap = A₁' q) (h₂ : ∀ q, (A₂ q).map e₂.toLinearMap = A₂' q)
    (k : ℕ) :
    (tensorGrading A₁ A₂ k).map (Algebra.TensorProduct.congr e₁ e₂).toLinearMap =
      tensorGrading A₁' A₂' k := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, tensorGrading_le_iff]
    intro p q a b hpq ha hb
    rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, ← hpq]
    refine tmul_mem_tensorGrading ?_ ?_
    · rw [← h₁ p]
      exact Submodule.mem_map_of_mem ha
    · rw [← h₂ q]
      exact Submodule.mem_map_of_mem hb
  · rw [tensorGrading_le_iff]
    intro p q a b hpq ha hb
    rw [← h₁ p] at ha
    rw [← h₂ q] at hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact ⟨a' ⊗ₜ b', hpq ▸ tmul_mem_tensorGrading ha' hb', by simp⟩

/-- If `e₁ : R₁ ≃ R₁'` and `e₂ : R₂ ≃ R₂'` intertwine the degrees, `deg₁' ∘ e₁ = deg₁` and
`deg₂' ∘ e₂ = deg₂`, then `e₁ ⊗ e₂` intertwines the tensor product degrees. -/
theorem tensorDeg_congr {deg₁ : R₁ →ₗ[ℝ] ℝ} {deg₂ : R₂ →ₗ[ℝ] ℝ} {deg₁' : R₁' →ₗ[ℝ] ℝ}
    {deg₂' : R₂' →ₗ[ℝ] ℝ} (e₁ : R₁ ≃ₐ[ℝ] R₁') (e₂ : R₂ ≃ₐ[ℝ] R₂')
    (h₁ : ∀ x, deg₁' (e₁ x) = deg₁ x) (h₂ : ∀ x, deg₂' (e₂ x) = deg₂ x) (x : R₁ ⊗[ℝ] R₂) :
    tensorDeg deg₁' deg₂' (Algebra.TensorProduct.congr e₁ e₂ x) = tensorDeg deg₁ deg₂ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [h₁, h₂]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

end Congr

/-- **A bundled graded algebra.** A type `carrier` in universe `u` with a commutative ring
structure and an `ℝ`-algebra structure, together with a family of subspaces `grading q`,
`q : ℕ`, a natural number `dim` and a linear functional `deg : carrier → ℝ`. No condition is
imposed; `GradedPDData.IsPD` says that the data form a Poincaré duality algebra. -/
structure GradedPDData : Type (u + 1) where
  /-- The underlying ring. -/
  carrier : Type u
  /-- The commutative ring structure of the carrier. -/
  [commRing : CommRing carrier]
  /-- The `ℝ`-algebra structure of the carrier. -/
  [algebra : Algebra ℝ carrier]
  /-- The graded pieces. -/
  grading : ℕ → Submodule ℝ carrier
  /-- The dimension. -/
  dim : ℕ
  /-- The degree map. -/
  deg : carrier →ₗ[ℝ] ℝ

attribute [instance] GradedPDData.commRing GradedPDData.algebra

namespace GradedPDData

/-- `A` is a Poincaré duality algebra of dimension `A.dim` for the grading `A.grading` and the
degree map `A.deg`. -/
def IsPD (A : GradedPDData.{u}) : Prop :=
  IsPoincareDualityAlgebra A.grading A.dim A.deg

/-- **Tensor product of bundled graded algebras.** The carrier is `A.carrier ⊗[ℝ] B.carrier`,
graded by `tensorGrading A.grading B.grading`, with degree `tensorDeg A.deg B.deg` and dimension
`A.dim + B.dim`. -/
noncomputable abbrev tensor (A B : GradedPDData.{u}) : GradedPDData.{u} where
  carrier := A.carrier ⊗[ℝ] B.carrier
  grading := tensorGrading A.grading B.grading
  dim := A.dim + B.dim
  deg := tensorDeg A.deg B.deg

/-- The tensor product of two Poincaré duality algebras is a Poincaré duality algebra. -/
theorem IsPD.tensor {A B : GradedPDData.{u}} (hA : A.IsPD) (hB : B.IsPD) : (A.tensor B).IsPD :=
  IsPoincareDualityAlgebra.tensorProduct hA hB

/-- The grading of `ULift ℝ` concentrated in degree `0`: everything in degree `0`, nothing in
nonzero degrees. -/
def unitGradingULift (k : ℕ) : Submodule ℝ (ULift.{u} ℝ) := if k = 0 then ⊤ else ⊥

/-- **The unit bundled graded algebra.** The carrier is `ULift ℝ`, concentrated in degree `0`
(`unitGradingULift`), of dimension `0`, with degree the identification `ULift ℝ ≃ ℝ`. -/
noncomputable abbrev unit : GradedPDData.{u} where
  carrier := ULift.{u} ℝ
  grading := unitGradingULift
  dim := 0
  deg := (ULift.algEquiv : ULift.{u} ℝ ≃ₐ[ℝ] ℝ).toLinearMap

/-- The identification `ℝ ≃ ULift ℝ` maps `unitGrading` onto `unitGradingULift`. -/
theorem map_unitGrading (k : ℕ) :
    (unitGrading k).map (ULift.algEquiv : ULift.{u} ℝ ≃ₐ[ℝ] ℝ).symm.toLinearMap =
      unitGradingULift.{u} k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [unitGrading_zero, unitGradingULift, ite_true, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (ULift.algEquiv : ULift.{u} ℝ ≃ₐ[ℝ] ℝ).symm.surjective
  · simp [unitGrading_of_ne_zero hk, unitGradingULift, hk]

/-- The unit bundled graded algebra is a Poincaré duality algebra of dimension `0`. -/
theorem isPD_unit : (unit.{u}).IsPD :=
  isPoincareDualityAlgebra_unitGrading.of_algEquiv (ULift.algEquiv : ULift.{u} ℝ ≃ₐ[ℝ] ℝ).symm
    map_unitGrading fun _ => rfl

/-- **Isomorphism of bundled graded algebras.** An `ℝ`-algebra isomorphism of the carriers that
maps each graded piece of `A` onto the corresponding graded piece of `B` and intertwines the
degree maps, between algebras of the same dimension. -/
structure Equiv (A B : GradedPDData.{u}) where
  /-- The underlying algebra isomorphism. -/
  toAlgEquiv : A.carrier ≃ₐ[ℝ] B.carrier
  /-- The isomorphism maps `A.grading q` onto `B.grading q`. -/
  map_grading : ∀ q, (A.grading q).map toAlgEquiv.toLinearMap = B.grading q
  /-- The isomorphism intertwines the degree maps. -/
  deg_apply : ∀ x, B.deg (toAlgEquiv x) = A.deg x
  /-- The dimensions agree. -/
  dim_eq : A.dim = B.dim

namespace Equiv

variable {A B C D : GradedPDData.{u}}

instance : CoeFun (Equiv A B) (fun _ => A.carrier → B.carrier) :=
  ⟨fun e => e.toAlgEquiv⟩

/-- The coercion of an `Equiv` to a function is that of its algebra isomorphism. -/
@[simp]
theorem coe_toAlgEquiv (e : Equiv A B) (x : A.carrier) : e.toAlgEquiv x = e x :=
  rfl

/-- `x ∈ A.grading q` if and only if `e x ∈ B.grading q`. -/
theorem apply_mem_iff (e : Equiv A B) {q : ℕ} {x : A.carrier} :
    e x ∈ B.grading q ↔ x ∈ A.grading q := by
  rw [← e.map_grading q, ← AlgEquiv.toLinearEquiv_toLinearMap, Submodule.mem_map_equiv]
  change e.toAlgEquiv.symm (e.toAlgEquiv x) ∈ A.grading q ↔ _
  rw [AlgEquiv.symm_apply_apply]

/-- The identity isomorphism. -/
def refl (A : GradedPDData.{u}) : Equiv A A where
  toAlgEquiv := AlgEquiv.refl
  map_grading q := by
    ext x
    simp
  deg_apply _ := rfl
  dim_eq := rfl

/-- The inverse of an isomorphism of bundled graded algebras. -/
def symm (e : Equiv A B) : Equiv B A where
  toAlgEquiv := e.toAlgEquiv.symm
  map_grading q := by
    rw [← e.map_grading q, ← Submodule.map_comp]
    convert Submodule.map_id (A.grading q)
    exact LinearMap.ext fun x => e.toAlgEquiv.symm_apply_apply x
  deg_apply x := by
    rw [← e.deg_apply, AlgEquiv.apply_symm_apply]
  dim_eq := e.dim_eq.symm

/-- The composition of isomorphisms of bundled graded algebras. -/
def trans (e : Equiv A B) (e' : Equiv B C) : Equiv A C where
  toAlgEquiv := e.toAlgEquiv.trans e'.toAlgEquiv
  map_grading q := by
    rw [AlgEquiv.trans_toLinearMap, Submodule.map_comp, e.map_grading, e'.map_grading]
  deg_apply x := by
    rw [AlgEquiv.trans_apply, e'.deg_apply, e.deg_apply]
  dim_eq := e.dim_eq.trans e'.dim_eq

/-- The value of a composition. -/
@[simp]
theorem trans_apply (e : Equiv A B) (e' : Equiv B C) (x : A.carrier) :
    e.trans e' x = e' (e x) :=
  rfl

/-- The value of the inverse on a value. -/
@[simp]
theorem symm_apply_apply (e : Equiv A B) (x : A.carrier) : e.symm (e x) = x :=
  e.toAlgEquiv.symm_apply_apply x

/-- The value on a value of the inverse. -/
@[simp]
theorem apply_symm_apply (e : Equiv A B) (x : B.carrier) : e (e.symm x) = x :=
  e.toAlgEquiv.apply_symm_apply x

/-- The tensor product of two isomorphisms of bundled graded algebras. -/
noncomputable def tensorCongr (e₁ : Equiv A C) (e₂ : Equiv B D) :
    Equiv (A.tensor B) (C.tensor D) where
  toAlgEquiv := Algebra.TensorProduct.congr e₁.toAlgEquiv e₂.toAlgEquiv
  map_grading := map_congr_tensorGrading _ _ e₁.map_grading e₂.map_grading
  deg_apply := tensorDeg_congr _ _ e₁.deg_apply e₂.deg_apply
  dim_eq := by
    change A.dim + B.dim = C.dim + D.dim
    rw [e₁.dim_eq, e₂.dim_eq]

/-- The value of a tensor product of isomorphisms on a pure tensor. -/
@[simp]
theorem tensorCongr_tmul (e₁ : Equiv A C) (e₂ : Equiv B D) (a : A.carrier) (b : B.carrier) :
    tensorCongr e₁ e₂ (a ⊗ₜ[ℝ] b : A.carrier ⊗[ℝ] B.carrier) =
      (e₁ a ⊗ₜ[ℝ] e₂ b : C.carrier ⊗[ℝ] D.carrier) :=
  rfl

/-- The associativity isomorphism `(A ⊗ B) ⊗ C ≃ A ⊗ (B ⊗ C)`. -/
noncomputable def tensorAssoc (A B C : GradedPDData.{u}) :
    Equiv ((A.tensor B).tensor C) (A.tensor (B.tensor C)) where
  toAlgEquiv := Algebra.TensorProduct.assoc ℝ ℝ ℝ A.carrier B.carrier C.carrier
  map_grading := map_assoc_tensorGrading
  deg_apply := tensorDeg_assoc
  dim_eq := Nat.add_assoc _ _ _

/-- The associativity isomorphism on pure tensors. -/
@[simp]
theorem tensorAssoc_tmul (A B C : GradedPDData.{u}) (a : A.carrier) (b : B.carrier)
    (c : C.carrier) :
    tensorAssoc A B C ((a ⊗ₜ[ℝ] b) ⊗ₜ[ℝ] c : (A.carrier ⊗[ℝ] B.carrier) ⊗[ℝ] C.carrier) =
      (a ⊗ₜ[ℝ] (b ⊗ₜ[ℝ] c) : A.carrier ⊗[ℝ] (B.carrier ⊗[ℝ] C.carrier)) :=
  rfl

/-- The commutativity isomorphism `A ⊗ B ≃ B ⊗ A`. -/
noncomputable def tensorComm (A B : GradedPDData.{u}) : Equiv (A.tensor B) (B.tensor A) where
  toAlgEquiv := Algebra.TensorProduct.comm ℝ A.carrier B.carrier
  map_grading := map_comm_tensorGrading
  deg_apply := tensorDeg_comm
  dim_eq := Nat.add_comm _ _

/-- The commutativity isomorphism on pure tensors. -/
@[simp]
theorem tensorComm_tmul (A B : GradedPDData.{u}) (a : A.carrier) (b : B.carrier) :
    tensorComm A B (a ⊗ₜ[ℝ] b : A.carrier ⊗[ℝ] B.carrier) =
      (b ⊗ₜ[ℝ] a : B.carrier ⊗[ℝ] A.carrier) :=
  rfl

/-- The isomorphism `ULift ℝ ≃ ℝ` as an isomorphism of the unit with `ℝ` graded by
`unitGrading`, used to build `tensorUnit`. -/
private theorem map_ulift_unitGrading (k : ℕ) :
    (unitGradingULift.{u} k).map (ULift.algEquiv : ULift.{u} ℝ ≃ₐ[ℝ] ℝ).toLinearMap =
      unitGrading k := by
  rw [← map_unitGrading, ← Submodule.map_comp, ← AlgEquiv.trans_toLinearMap,
    AlgEquiv.symm_trans_self]
  ext x
  simp

/-- The unit isomorphism `A ⊗ 𝟙 ≃ A`, sending `a ⊗ t` to `t • a`. -/
noncomputable def tensorUnit (A : GradedPDData.{u}) : Equiv (A.tensor unit) A where
  toAlgEquiv := (Algebra.TensorProduct.congr AlgEquiv.refl ULift.algEquiv).trans
    (Algebra.TensorProduct.rid ℝ ℝ A.carrier)
  map_grading q := by
    rw [AlgEquiv.trans_toLinearMap, Submodule.map_comp]
    change ((tensorGrading A.grading unitGradingULift q).map _).map _ = _
    rw [map_congr_tensorGrading (A₁' := A.grading) (A₂' := unitGrading) _ _
      (fun q => by ext x; simp) map_ulift_unitGrading, map_rid_tensorGrading]
  deg_apply x := by
    rw [AlgEquiv.trans_apply, tensorDeg_rid]
    exact tensorDeg_congr (deg₁' := A.deg) (deg₂' := LinearMap.id) _ _ (fun _ => rfl)
      (fun _ => rfl) x
  dim_eq := Nat.add_zero _

/-- The unit isomorphism on pure tensors: `a ⊗ t ↦ t • a`. -/
@[simp]
theorem tensorUnit_tmul (A : GradedPDData.{u}) (a : A.carrier) (t : ULift.{u} ℝ) :
    tensorUnit A (a ⊗ₜ[ℝ] t : A.carrier ⊗[ℝ] ULift.{u} ℝ) = t.down • a :=
  rfl

/-- Poincaré duality is invariant under isomorphisms of bundled graded algebras. -/
theorem isPD_iff (e : Equiv A B) : A.IsPD ↔ B.IsPD := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := IsPoincareDualityAlgebra.of_algEquiv h e.toAlgEquiv e.map_grading e.deg_apply
    rwa [e.dim_eq] at this
  · have := IsPoincareDualityAlgebra.of_algEquiv h e.symm.toAlgEquiv e.symm.map_grading
      e.symm.deg_apply
    rwa [e.symm.dim_eq] at this

/-- The Hodge–Riemann relations are invariant under isomorphisms of bundled graded algebras:
`HR(ℓ)` holds for `A` if and only if `HR(e ℓ)` holds for `B`. -/
theorem hodgeRiemann_iff (e : Equiv A B) (ℓ : A.carrier) :
    HodgeRiemann A.grading A.dim A.deg ℓ ↔ HodgeRiemann B.grading B.dim B.deg (e ℓ) := by
  rw [← e.dim_eq]
  exact hodgeRiemann_iff_of_algEquiv e.toAlgEquiv e.map_grading e.deg_apply ℓ

/-- The hard Lefschetz property is invariant under isomorphisms of bundled graded algebras:
`HL(ℓ)` holds for `A` if and only if `HL(e ℓ)` holds for `B`. -/
theorem hardLefschetz_iff (e : Equiv A B) (ℓ : A.carrier) :
    HardLefschetz A.grading A.dim ℓ ↔ HardLefschetz B.grading B.dim (e ℓ) := by
  rw [← e.dim_eq]
  exact hardLefschetz_iff_of_algEquiv e.toAlgEquiv e.map_grading ℓ

end Equiv

end GradedPDData

end MathlibExt.RingTheory.PoincareDuality
