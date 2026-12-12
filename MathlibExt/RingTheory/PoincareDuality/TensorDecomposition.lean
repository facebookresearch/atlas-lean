/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.TensorProduct
public import MathlibExt.RingTheory.PoincareDuality.GradedSubspace
public import MathlibExt.RingTheory.PoincareDuality.LocalHodgeRiemann
public import MathlibExt.RingTheory.PoincareDuality.Quotient
public import Mathlib.Algebra.Algebra.Equiv

/-!
# Bundled graded algebras, tensor products and decompositions

To run inductions over finite families of Poincaré duality algebras, such as the tensor products
`A*(M₁) ⊗ ⋯ ⊗ A*(M_k)` of Chow rings of matroids in the proof of the Hodge–Riemann relations of
K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
(2018), Section 7, we bundle a commutative `ℝ`-algebra with a grading by subspaces, a dimension
and a degree map into one structure, `GradedPDData`, and we record how decompositions into graded
subspaces behave under tensoring with a second factor.

## Main definitions

* `GradedPDData`: a carrier type with `CommRing` and `Algebra ℝ` instances, a grading
  `ℕ → Submodule ℝ carrier`, a dimension `r` and a degree map `carrier →ₗ[ℝ] ℝ`;
  `GradedPDData.IsPD` says that it is a Poincaré duality algebra.
* `GradedPDData.tensor`: the tensor product, graded by `tensorGrading`, with degree `tensorDeg`
  and the sum of the dimensions; `GradedPDData.unit`: `ℝ` (lifted to the universe at hand),
  concentrated in degree `0`, of dimension `0`; `GradedPDData.quotient A y d`: the quotient by
  the annihilator of `y`, with the degree map induced by `y`, of dimension `A.dim - d`.
* `GradedPDData.Equiv`: an algebra isomorphism that maps each graded piece onto the corresponding
  graded piece, preserves the degree maps and the dimensions; `Equiv.refl`, `Equiv.symm`,
  `Equiv.trans`, `Equiv.tensorCongr`, `Equiv.tensorAssoc`, `Equiv.tensorComm`, `Equiv.tensorUnit`,
  `Equiv.quotientTmulOne`, `Equiv.quotientOfSurjective`.
* `GradedPDData.LocalHodgeRiemann A y ℓ`: the local Hodge–Riemann relation at `y`, phrased in `A`
  as in `IsPoincareDualityAlgebra.hardLefschetz_of_localHodgeRiemann`.

## Main results

* `GradedPDData.IsPD.tensor`, `GradedPDData.isPD_unit`, `GradedPDData.isPD_quotient`,
  `GradedPDData.Equiv.isPD_iff`.
* `GradedPDData.Equiv.hodgeRiemann_iff`, `GradedPDData.Equiv.hardLefschetz_iff`,
  `GradedPDData.Equiv.localHodgeRiemann_iff`: invariance under `Equiv`.
* `GradedPDData.localHodgeRiemann_of_hodgeRiemann_quotient`: `HR` of `A ⧸ ann y` gives the local
  Hodge–Riemann relation at `y`; `GradedPDData.IsPD.hardLefschetz_of_localHodgeRiemann`: AHK
  Proposition 7.15 for bundled algebras.
* `map_congr_tensorGrading`, `tensorDeg_congr`: tensor products of graded isomorphisms respect
  the tensor product gradings and degrees.
* Tensoring a decomposition with a second factor `B`: `iSup_tensorGrading`,
  `iSupIndep_tensorGrading` (graded families adding up to `A`, resp. independent, give families
  adding up to `A ⊗ B`, resp. independent), `tensorDeg_mul_eq_zero_of_orthogonal`,
  `lefschetz_mul_mem_tensorGrading`, `hodgeRiemann_tensorGrading_of_decomposition` (AHK
  Lemma 7.11 after tensoring), and `satisfiesHodgeRiemann_tensorGrading_map_iff` (a model
  `e : S₀ → R` of a summand as in `satisfiesHodgeRiemann_map_iff` gives the model `e ⊗ id` of the
  tensored summand).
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
abbrev IsPD (A : GradedPDData.{u}) : Prop :=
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

/-- The unit isomorphism $A \otimes \mathbf{1} \cong A$ (`Equiv (A.tensor unit) A`) for a
bundled graded algebra `A` (`GradedPDData`), where $\mathbf{1}$ is the unit bundled graded
algebra `unit`: it sends $a \otimes t$ to $t \cdot a$, for $a$ in the carrier of `A` and $t$
in the carrier `ULift ℝ` of `unit`. -/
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

/-- **The local Hodge–Riemann relation at `y`**, phrased in `A` without quotients, as in
`IsPoincareDualityAlgebra.hardLefschetz_of_localHodgeRiemann`. For a bundled graded algebra
`A` (`GradedPDData`) of dimension $n$ (`A.dim`) with graded pieces $A^q$ (`A.grading q`) and
degree map $\operatorname{deg}$ (`A.deg`), and elements $y, \ell$ of its carrier: for every $q$
with $2q + 1 \le n$ and every $a \in A^q$ with $y a \ne 0$ and $\ell^{n - 2q} y a = 0$, we have
$(-1)^q \operatorname{deg}(y a \cdot \ell^{n - 1 - 2q} a) > 0$. -/
def LocalHodgeRiemann (A : GradedPDData.{u}) (y ℓ : A.carrier) : Prop :=
  ∀ q, 2 * q + 1 ≤ A.dim → ∀ a ∈ A.grading q, y * a ≠ 0 → ℓ ^ (A.dim - 2 * q) * (y * a) = 0 →
    0 < (-1 : ℝ) ^ q * A.deg (y * a * (ℓ ^ (A.dim - 1 - 2 * q) * a))

namespace Equiv

variable {A B : GradedPDData.{u}}

private theorem localHodgeRiemann_of_equiv (e : Equiv A B) {y ℓ : A.carrier}
    (h : LocalHodgeRiemann A y ℓ) : LocalHodgeRiemann B (e y) (e ℓ) := by
  intro q hq b hb hyb hprim
  rw [← e.dim_eq] at hq hprim ⊢
  have hb' : e.symm b ∈ A.grading q := by
    rw [← e.apply_mem_iff, apply_symm_apply]
    exact hb
  have hb'' : b = e (e.symm b) := (apply_symm_apply e b).symm
  rw [hb''] at hyb hprim ⊢
  simp only [← map_mul, ← map_pow] at hyb hprim ⊢
  rw [e.deg_apply]
  refine h q hq _ hb' (fun h0 => hyb ?_) ?_
  · rw [h0, map_zero]
  · exact e.toAlgEquiv.injective (hprim.trans (map_zero _).symm)

/-- The local Hodge–Riemann relation is invariant under isomorphisms of bundled graded algebras:
it holds for `A` at `y` and `ℓ` if and only if it holds for `B` at `e y` and `e ℓ`. -/
theorem localHodgeRiemann_iff (e : Equiv A B) (y ℓ : A.carrier) :
    LocalHodgeRiemann A y ℓ ↔ LocalHodgeRiemann B (e y) (e ℓ) := by
  refine ⟨localHodgeRiemann_of_equiv e, fun h => ?_⟩
  have := localHodgeRiemann_of_equiv e.symm h
  rwa [symm_apply_apply, symm_apply_apply] at this

end Equiv

/-- **The quotient by an annihilator, bundled.** For `y` in `A` and `d : ℕ`, the quotient
`A ⧸ ann y` graded by the images of the graded pieces of `A`, of dimension `A.dim - d`, with the
degree map `[a] ↦ deg (y a)` induced by `y`. For `y` of degree `d ≤ A.dim` and `A` a Poincaré
duality algebra, this is a Poincaré duality algebra (`isPD_quotient`). -/
noncomputable abbrev quotient (A : GradedPDData.{u}) (y : A.carrier) (d : ℕ) : GradedPDData.{u}
    where
  carrier := A.carrier ⧸ (Ideal.span {y}).annihilator
  grading := Ideal.quotientGrading A.grading (Ideal.span {y}).annihilator
  dim := A.dim - d
  deg := quotientDeg A.deg y

/-- **Local duality, bundled.** Let `A` be a bundled graded algebra (`GradedPDData`) that is a
Poincaré duality algebra (`A.IsPD`), let $n$ be its dimension `A.dim`, and let $y \in A^d$
(`A.grading d`) with $d \le n$. Then the quotient `A.quotient y d` of `A` by the annihilator
of $y$, graded by the images of the graded pieces of `A`, of dimension $n - d$ and with the
degree map induced by $y$, is a Poincaré duality algebra (`IsPD`).

Source: K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of
Math. 188 (2018), Proposition 7.2. -/
theorem isPD_quotient {A : GradedPDData.{u}} (hA : A.IsPD) {d : ℕ} (hd : d ≤ A.dim)
    {y : A.carrier} (hy : y ∈ A.grading d) : (A.quotient y d).IsPD :=
  IsPoincareDualityAlgebra.quotientAnnihilator hA hd hy

/-- The Hodge–Riemann relation `HR([ℓ])` of the quotient `A ⧸ ann y` of dimension `A.dim - 1`
with the degree map induced by `y` gives the local Hodge–Riemann relation of `A` at `y`. -/
theorem localHodgeRiemann_of_hodgeRiemann_quotient {A : GradedPDData.{u}} {y ℓ : A.carrier}
    (h : HodgeRiemann (A.quotient y 1).grading (A.quotient y 1).dim (A.quotient y 1).deg
      (Ideal.Quotient.mk _ ℓ)) :
    LocalHodgeRiemann A y ℓ := by
  intro q hq a ha hya hprim
  have h' := h q (by change 2 * q ≤ A.dim - 1; omega) (Ideal.Quotient.mk _ a)
    (Ideal.mk_mem_quotientGrading ha)
    (by rw [Ne, Ideal.Quotient.eq_zero_iff_mem, mem_annihilator_span_singleton_iff]; exact hya)
    (by
      change Ideal.Quotient.mk _ ℓ * (Ideal.Quotient.mk _ ℓ ^ (A.dim - 1 - 2 * q) *
        Ideal.Quotient.mk _ a) = 0
      rw [← map_pow, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
        mem_annihilator_span_singleton_iff, ← hprim,
        show A.dim - 2 * q = A.dim - 1 - 2 * q + 1 by omega, pow_succ]
      ring)
  change 0 < (-1 : ℝ) ^ q * quotientDeg A.deg y (Ideal.Quotient.mk _ a *
    (Ideal.Quotient.mk _ ℓ ^ (A.dim - 1 - 2 * q) * Ideal.Quotient.mk _ a)) at h'
  rwa [← map_pow, ← map_mul, ← map_mul, quotientDeg_mk, ← mul_assoc] at h'

namespace Equiv

/-- The isomorphism `(A ⊗ B) ⧸ ann (y ⊗ 1) ≃ (A ⧸ ann y) ⊗ B` of bundled graded algebras, for `y`
of degree `d ≤ A.dim`: it maps the images of the graded pieces onto the tensor product grading and
carries the degree map induced by `y ⊗ 1` to the tensor product of the degree map induced by `y`
and `B.deg`. -/
noncomputable def quotientTmulOne (A B : GradedPDData.{u}) (y : A.carrier) {d : ℕ}
    (hd : d ≤ A.dim) :
    Equiv ((A.tensor B).quotient (y ⊗ₜ[ℝ] (1 : B.carrier)) d) ((A.quotient y d).tensor B) where
  toAlgEquiv := quotientAnnihilatorTmulOneEquiv y
  map_grading := map_quotientAnnihilatorTmulOneEquiv y
  deg_apply := tensorDeg_quotientAnnihilatorTmulOneEquiv y
  dim_eq := by
    change A.dim + B.dim - d = A.dim - d + B.dim
    omega

/-- **The quotient by an annihilator through a star.** Let `A` and `S` be Poincaré duality
algebras with `A.dim = S.dim + 1`, `y ∈ A.grading 1`, `φ : A → S` a surjective algebra map
preserving the gradings, and `ψ : S → A` a linear map with `ψ (φ a) = y a` and
`A.deg ∘ ψ = S.deg`. Then `φ` induces an isomorphism of bundled graded algebras between
`A ⧸ ann y`, with the degree map induced by `y`, and `S`. -/
noncomputable def quotientOfSurjective {A S : GradedPDData.{u}} (hA : A.IsPD) (hS : S.IsPD)
    {y : A.carrier} (hy : y ∈ A.grading 1) (φ : A.carrier →ₐ[ℝ] S.carrier)
    (hφ : Function.Surjective φ) (hφA : ∀ q, ∀ a ∈ A.grading q, φ a ∈ S.grading q)
    (ψ : S.carrier →ₗ[ℝ] A.carrier) (hψφ : ∀ a, ψ (φ a) = y * a)
    (hdeg : ∀ t, A.deg (ψ t) = S.deg t) (hdim : A.dim = S.dim + 1) :
    Equiv (A.quotient y 1) S where
  toAlgEquiv := quotientAnnihilatorEquivOfSurjective φ hφ
    (ker_eq_annihilator_of_surjective hA hS hy φ hφ hφA ψ hψφ hdeg)
  map_grading := map_quotientAnnihilatorEquivOfSurjective hA.isInternal hS.isInternal φ hφ _ hφA
  deg_apply := degS_quotientAnnihilatorEquivOfSurjective φ hφ _ ψ hψφ hdeg
  dim_eq := by
    change A.dim - 1 = S.dim
    omega

/-- The isomorphism `quotientOfSurjective` sends the class of `a` to `φ a`. -/
theorem quotientOfSurjective_mk {A S : GradedPDData.{u}} (hA : A.IsPD) (hS : S.IsPD)
    {y : A.carrier} (hy : y ∈ A.grading 1) (φ : A.carrier →ₐ[ℝ] S.carrier)
    (hφ : Function.Surjective φ) (hφA : ∀ q, ∀ a ∈ A.grading q, φ a ∈ S.grading q)
    (ψ : S.carrier →ₗ[ℝ] A.carrier) (hψφ : ∀ a, ψ (φ a) = y * a)
    (hdeg : ∀ t, A.deg (ψ t) = S.deg t) (hdim : A.dim = S.dim + 1) (a : A.carrier) :
    quotientOfSurjective hA hS hy φ hφ hφA ψ hψφ hdeg hdim (Ideal.Quotient.mk _ a) = φ a :=
  quotientAnnihilatorEquivOfSurjective_mk φ hφ
    (ker_eq_annihilator_of_surjective hA hS hy φ hφ hφA ψ hψφ hdeg) a

/-- The isomorphism `quotientTmulOne` sends the class of `a ⊗ b` to `[a] ⊗ b`. -/
theorem quotientTmulOne_mk_tmul (A B : GradedPDData.{u}) (y : A.carrier) {d : ℕ}
    (hd : d ≤ A.dim) (a : A.carrier) (b : B.carrier) :
    quotientTmulOne A B y hd (Ideal.Quotient.mk _ (a ⊗ₜ[ℝ] b : A.carrier ⊗[ℝ] B.carrier)) =
      (Ideal.Quotient.mk _ a ⊗ₜ[ℝ] b :
        (A.carrier ⧸ (Ideal.span {y}).annihilator) ⊗[ℝ] B.carrier) :=
  quotientAnnihilatorTmulOneEquiv_mk_tmul y a b

end Equiv

/-- **Local Hodge–Riemann implies hard Lefschetz, for bundled graded algebras.** Let `A` be a
bundled graded algebra (`GradedPDData`) that is a Poincaré duality algebra (`A.IsPD`), with
graded pieces $A^q$ (`A.grading q`), and let $y = (y_e)_{e \in \iota}$ (`y`) be a family of
elements of its carrier indexed by a finite type `ι`, with $y_e \in A^1$ for every $e$, such
that for every $k$, $A^{k + 1}$ is contained in the real span of the products $y_e a$ with
$e \in \iota$ and $a \in A^k$. If $\ell = \sum_e c_e y_e$ with real coefficients $c_e > 0$, and
the local Hodge–Riemann relation at $y_e$ for $\ell$ (`LocalHodgeRiemann A (y e) ℓ`) holds
for every $e$, then `A` satisfies hard Lefschetz for $\ell$
(`HardLefschetz A.grading A.dim ℓ`).

Source: K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of
Math. 188 (2018), Proposition 7.15. -/
theorem IsPD.hardLefschetz_of_localHodgeRiemann {A : GradedPDData.{u}} (hA : A.IsPD)
    {ι : Type*} [Fintype ι] {y : ι → A.carrier} (hy : ∀ e, y e ∈ A.grading 1)
    (hgen : ∀ q, A.grading (q + 1) ≤
      Submodule.span ℝ {z | ∃ e, ∃ a ∈ A.grading q, z = y e * a})
    {c : ι → ℝ} (hc : ∀ e, 0 < c e) {ℓ : A.carrier} (hℓ : ℓ = ∑ e, c e • y e)
    (hloc : ∀ e, LocalHodgeRiemann A (y e) ℓ) : HardLefschetz A.grading A.dim ℓ :=
  IsPoincareDualityAlgebra.hardLefschetz_of_localHodgeRiemann hA hy hgen hc hℓ hloc

end GradedPDData

section Decomposition

/-! ### Tensoring a decomposition with a second factor -/

variable {R S : Type*} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
  {A : ℕ → Submodule ℝ R} {B : ℕ → Submodule ℝ S} {r s : ℕ} {deg : R →ₗ[ℝ] ℝ}
  {degB : S →ₗ[ℝ] ℝ}

/-- `tensorGrading` is monotone in the first family. -/
theorem tensorGrading_mono_left {V W : ℕ → Submodule ℝ R} (h : ∀ q, V q ≤ W q) (n : ℕ) :
    tensorGrading V B n ≤ tensorGrading W B n := by
  rw [tensorGrading_le_iff]
  intro p q a b hpq ha hb
  exact hpq ▸ tmul_mem_tensorGrading (h p ha) hb

/-- If the graded families `V k`, `k ∈ t`, add up to `A` in every degree, then the families
`tensorGrading (V k) B`, `k ∈ t`, add up to `tensorGrading A B` in every degree. -/
theorem iSup_tensorGrading {ι : Type*} (t : Finset ι) (V : ι → ℕ → Submodule ℝ R)
    (hsup : ∀ q, ⨆ k ∈ t, V k q = A q) (n : ℕ) :
    ⨆ k ∈ t, tensorGrading (V k) B n = tensorGrading A B n := by
  apply le_antisymm
  · refine iSup₂_le fun k hk => tensorGrading_mono_left (fun q => ?_) n
    rw [← hsup q]
    exact le_iSup₂_of_le k hk le_rfl
  · rw [tensorGrading_le_iff]
    intro p q a b hpq ha hb
    rw [← hsup p, Submodule.mem_iSup_finset_iff_exists_sum] at ha
    obtain ⟨μ, rfl⟩ := ha
    rw [TensorProduct.sum_tmul]
    exact Submodule.sum_mem _ fun k hk => Submodule.mem_iSup_of_mem k
      (Submodule.mem_iSup_of_mem hk (hpq ▸ tmul_mem_tensorGrading (μ k).2 hb))

/-- Over `ℝ`, if the subspaces `V k` of `R` are independent, then so are their images
`V k ⊗ S` in `R ⊗ S`. -/
theorem iSupIndep_range_map_subtype_id {ι : Type*} {V : ι → Submodule ℝ R} (h : iSupIndep V) :
    iSupIndep fun k =>
      LinearMap.range (TensorProduct.map (V k).subtype (LinearMap.id : S →ₗ[ℝ] S)) := by
  classical
  apply iSupIndep_of_dfinsupp_lsum_injective
  have hinj : ∀ k, Function.Injective
      (TensorProduct.map (V k).subtype (LinearMap.id : S →ₗ[ℝ] S)) := fun k =>
    TensorProduct.map_injective_of_flat_flat _ _ (V k).subtype_injective Function.injective_id
  let e : ∀ k, (V k ⊗[ℝ] S) ≃ₗ[ℝ]
      LinearMap.range (TensorProduct.map (V k).subtype (LinearMap.id : S →ₗ[ℝ] S)) := fun k =>
    LinearEquiv.ofInjective _ (hinj k)
  let Φ : (DirectSum ι fun k => V k) →ₗ[ℝ] R := DirectSum.toModule ℝ ι R fun k => (V k).subtype
  have hΦ : Function.Injective Φ := (iSupIndep_iff_dfinsupp_lsum_injective V).1 h
  let Ψ : (DirectSum ι fun k => V k ⊗[ℝ] S) →ₗ[ℝ] R ⊗[ℝ] S :=
    LinearMap.rTensor S Φ ∘ₗ (TensorProduct.directSumLeft ℝ ℝ (fun k => V k) S).symm.toLinearMap
  have hΨ : Function.Injective Ψ :=
    (Module.Flat.rTensor_preserves_injective_linearMap Φ hΦ).comp (LinearEquiv.injective _)
  have key : DFinsupp.lsum ℕ (fun k => (LinearMap.range
      (TensorProduct.map (V k).subtype (LinearMap.id : S →ₗ[ℝ] S))).subtype) =
      Ψ ∘ₗ (DFinsupp.mapRange.linearEquiv fun k => (e k).symm).toLinearMap := by
    refine DFinsupp.lhom_ext' fun k => LinearMap.ext fun u => ?_
    obtain ⟨w, hw⟩ := u.2
    have hu : u = e k w := Subtype.ext hw.symm
    subst hu
    simp only [LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply,
      DFinsupp.lsum_single, Submodule.coe_subtype, LinearEquiv.coe_coe,
      DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single, LinearEquiv.symm_apply_apply]
    change (TensorProduct.map (V k).subtype LinearMap.id) w =
      LinearMap.rTensor S Φ ((TensorProduct.directSumLeft ℝ ℝ (fun k => V k) S).symm
        (DirectSum.lof ℝ ι (fun k => V k ⊗[ℝ] S) k w))
    clear hw
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.directSumLeft_symm_lof_tmul, LinearMap.rTensor_tmul,
        DirectSum.toModule_lof, TensorProduct.map_tmul, LinearMap.id_apply]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  rw [key, LinearMap.coe_comp]
  exact hΨ.comp (LinearEquiv.injective _)

/-- **Independence survives tensoring.** Let `A` be a Poincaré duality algebra and `V k`, `k : ι`,
graded families with `V k q ⊆ A q`, independent in every degree. Then the families
`tensorGrading (V k) B` are independent in every degree. -/
theorem iSupIndep_tensorGrading (hA : IsPoincareDualityAlgebra A r deg) {ι : Type*}
    (V : ι → ℕ → Submodule ℝ R) (hVA : ∀ k q, V k q ≤ A q)
    (hind : ∀ q, iSupIndep fun k => V k q) (n : ℕ) :
    iSupIndep fun k => tensorGrading (V k) B n := by
  set P : ℕ → R ⊗[ℝ] S →ₗ[ℝ] R ⊗[ℝ] S := fun p => TensorProduct.map (hA.proj p) LinearMap.id
    with hP
  set U : ℕ → ι → Submodule ℝ (R ⊗[ℝ] S) := fun p k =>
    LinearMap.range (TensorProduct.map (V k p).subtype (LinearMap.id : S →ₗ[ℝ] S)) with hU
  have hmap : ∀ p k, (tensorGrading (V k) B n).map (P p) ≤ U p k := by
    intro p k
    rw [Submodule.map_le_iff_le_comap, tensorGrading_le_iff]
    intro i j a b hij ha hb
    rw [Submodule.mem_comap, hP]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hA.proj_of_mem (hVA k i ha)]
    split_ifs with h
    · subst h
      exact ⟨⟨a, ha⟩ ⊗ₜ b, rfl⟩
    · rw [zero_tmul]
      exact zero_mem _
  have hsum : ∀ z, ∑ p ∈ Finset.range (r + 1), P p z = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [hP, TensorProduct.map_tmul, LinearMap.id_apply, ← TensorProduct.sum_tmul,
        hA.sum_proj]
    | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  intro k
  rw [disjoint_iff, eq_bot_iff]
  rintro z ⟨hz₁, hz₂⟩
  rw [Submodule.mem_bot, ← hsum z]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h₁ : P p z ∈ U p k := hmap p k ⟨z, hz₁, rfl⟩
  have h₂ : P p z ∈ ⨆ j, ⨆ (_ : j ≠ k), U p j := by
    have : (⨆ j, ⨆ (_ : j ≠ k), tensorGrading (V j) B n).map (P p) ≤
        ⨆ j, ⨆ (_ : j ≠ k), U p j := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun j => ?_
      rw [Submodule.map_iSup]
      exact iSup_mono fun _ => hmap p j
    exact this ⟨z, hz₂, rfl⟩
  exact (Submodule.disjoint_def.1 (iSupIndep_range_map_subtype_id (hind p) k)) _ h₁ h₂

/-- **Orthogonality survives tensoring.** Let `B` be a Poincaré duality algebra of dimension `s`.
If `deg (x y) = 0` for `x ∈ V p`, `y ∈ V' p'` with `p + p' = r`, then
`tensorDeg deg degB (x y) = 0` for `x` of degree `n` in `tensorGrading V B` and `y` of degree `n'`
in `tensorGrading V' B` with `n + n' = r + s`. -/
theorem tensorDeg_mul_eq_zero_of_orthogonal (hB : IsPoincareDualityAlgebra B s degB)
    {V V' : ℕ → Submodule ℝ R}
    (horth : ∀ p p', p + p' = r → ∀ x ∈ V p, ∀ y ∈ V' p', deg (x * y) = 0)
    {n n' : ℕ} (hnn' : n + n' = r + s) {x y : R ⊗[ℝ] S} (hx : x ∈ tensorGrading V B n)
    (hy : y ∈ tensorGrading V' B n') : tensorDeg deg degB (x * y) = 0 := by
  refine tensorGrading_induction (P := fun x => tensorDeg deg degB (x * y) = 0) (by simp)
    (fun x x' hx hx' => by rw [add_mul, map_add, hx, hx', add_zero])
    (fun t x hx => by rw [smul_mul_assoc, map_smul, hx, smul_zero]) ?_ hx
  intro i j a b hij ha hb
  refine tensorGrading_induction (P := fun y => tensorDeg deg degB (a ⊗ₜ[ℝ] b * y) = 0)
    (by simp) (fun y y' hy hy' => by rw [mul_add, map_add, hy, hy', add_zero])
    (fun t y hy => by rw [mul_smul_comm, map_smul, hy, smul_zero]) ?_ hy
  intro i' j' a' b' hij' ha' hb'
  rw [Algebra.TensorProduct.tmul_mul_tmul, tensorDeg_tmul]
  by_cases h : i + i' = r
  · rw [horth i i' h a ha a' ha', zero_mul]
  · rw [hB.deg_eq_zero (j + j') (by omega) _ (hB.mul_mem hb hb'), mul_zero]

/-- If `ℓ V q ⊆ V (q + 1)` for every `q` and `ℓ_B ∈ B 1`, where `B` is a Poincaré duality
algebra, then multiplication by `ℓ ⊗ 1 + 1 ⊗ ℓ_B` maps the degree `n` piece of
`tensorGrading V B` into the degree `n + 1` piece. -/
theorem lefschetz_mul_mem_tensorGrading (hB : IsPoincareDualityAlgebra B s degB)
    {V : ℕ → Submodule ℝ R} {ℓ : R} {ℓB : S} (hℓB : ℓB ∈ B 1)
    (hℓV : ∀ q, ∀ x ∈ V q, ℓ * x ∈ V (q + 1)) {n : ℕ} {x : R ⊗[ℝ] S}
    (hx : x ∈ tensorGrading V B n) :
    (ℓ ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB) * x ∈ tensorGrading V B (n + 1) := by
  refine tensorGrading_induction
    (P := fun x => (ℓ ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB) * x ∈ tensorGrading V B (n + 1))
    (by rw [mul_zero]; exact zero_mem _)
    (fun x x' hx hx' => by rw [mul_add]; exact add_mem hx hx')
    (fun t x hx => by rw [mul_smul_comm]; exact Submodule.smul_mem _ t hx) ?_ hx
  intro p q a b hpq ha hb
  rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    one_mul]
  refine add_mem ?_ ?_
  · have := tmul_mem_tensorGrading (hℓV p a ha) hb
    rwa [show p + 1 + q = n + 1 by omega] at this
  · have := tmul_mem_tensorGrading ha (hB.mul_mem hℓB hb)
    rwa [show p + (1 + q) = n + 1 by omega] at this

/-- **Hodge–Riemann relations from a decomposition, tensored with a second factor.** Let `R` and
`S` be Poincaré duality algebras of dimensions `r` and `s`, `ℓ ∈ A 1`, `ℓ_B ∈ B 1`, and let the
graded families `V k`, `k ∈ t`, add up to `A` in every degree, be pairwise orthogonal for the
degree (`deg (x y) = 0` for `x ∈ V k p`, `y ∈ V k' p'`, `p + p' = r`, `k ≠ k'`) and stable under
multiplication by `ℓ`. If every `tensorGrading (V k) B` satisfies `HR(ℓ ⊗ 1 + 1 ⊗ ℓ_B)` as a
graded family of subspaces of `R ⊗ S` in dimension `r + s`, then `R ⊗ S` satisfies
`HR(ℓ ⊗ 1 + 1 ⊗ ℓ_B)`. -/
theorem hodgeRiemann_tensorGrading_of_decomposition (hA : IsPoincareDualityAlgebra A r deg)
    (hB : IsPoincareDualityAlgebra B s degB) {ℓ : R} {ℓB : S} (hℓ : ℓ ∈ A 1) (hℓB : ℓB ∈ B 1)
    {ι : Type*} (t : Finset ι) (V : ι → ℕ → Submodule ℝ R)
    (hsup : ∀ q, ⨆ k ∈ t, V k q = A q)
    (horth : ∀ k ∈ t, ∀ k' ∈ t, k ≠ k' → ∀ p p', p + p' = r → ∀ x ∈ V k p, ∀ y ∈ V k' p',
      deg (x * y) = 0)
    (hℓV : ∀ k ∈ t, ∀ q, ∀ x ∈ V k q, ℓ * x ∈ V k (q + 1))
    (hHR : ∀ k ∈ t, SatisfiesHodgeRiemann (r + s) (tensorDeg deg degB)
      (ℓ ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB) (tensorGrading (V k) B)) :
    HodgeRiemann (tensorGrading A B) (r + s) (tensorDeg deg degB) (ℓ ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB) := by
  have hAB := hA.tensorProduct hB
  have hmem : ℓ ⊗ₜ[ℝ] (1 : S) + (1 : R) ⊗ₜ[ℝ] ℓB ∈ tensorGrading A B 1 :=
    add_mem (tmul_mem_tensorGrading (p := 1) (q := 0) hℓ hB.one_mem)
      (tmul_mem_tensorGrading (p := 0) (q := 1) hA.one_mem hℓB)
  have := hAB.finiteDimensional_algebra
  rw [← satisfiesHodgeRiemann_iff hAB hmem]
  have heq : tensorGrading A B = fun n => ⨆ k ∈ t, tensorGrading (V k) B n :=
    funext fun n => (iSup_tensorGrading t V hsup n).symm
  rw [heq]
  refine SatisfiesHodgeRiemann.biSup t hHR fun k hk k' hk' hkk' => ?_
  refine hodgeRiemannPairing_eq_zero_of_deg_mul_eq_zero
    (fun q x hx => lefschetz_mul_mem_tensorGrading hB hℓB (hℓV k hk) hx) ?_
  intro q hq x hx y hy
  exact tensorDeg_mul_eq_zero_of_orthogonal hB (horth k hk k' hk' hkk') (by omega) hx hy

variable {S₀ : Type*} [CommRing S₀] [Algebra ℝ S₀] {T : ℕ → Submodule ℝ S₀} {s₀ : ℕ}
  {deg₀ : S₀ →ₗ[ℝ] ℝ}

/-- `e ⊗ id` sends `a ⊗ b` to `e a ⊗ b`. -/
private theorem map_id_tmul (e : S₀ →ₗ[ℝ] R) (a : S₀) (b : S) :
    TensorProduct.map e (LinearMap.id : S →ₗ[ℝ] S) (a ⊗ₜ[ℝ] b) = e a ⊗ₜ[ℝ] b :=
  rfl

/-- **Transport of `HR` along `e ⊗ id`.** Let `S₀`, `R`, `S` be Poincaré duality algebras of
dimensions `s₀`, `r`, `s` with `r = s₀ + 2 c`, `ℓ₀ ∈ T 1`, `ℓ_B ∈ B 1`, and let `e : S₀ → R` be a
linear map as in `satisfiesHodgeRiemann_map_iff`: `e (ℓ₀ a) = ℓ e a`,
`deg (e a · e b) = σ deg₀ (a b)` for `a ∈ T p`, `b ∈ T q`, `p + q = s₀`, `(-1) ^ c σ = 1`, `e`
injective on every `T q`, `V (q + c) = e (T q)`, `V q = 0` for `q < c`, and moreover `V q ⊆ A q`.
Then `tensorGrading V B` satisfies `HR(ℓ ⊗ 1 + 1 ⊗ ℓ_B)` in dimension `r + s` if and only if
`S₀ ⊗ S` satisfies `HR(ℓ₀ ⊗ 1 + 1 ⊗ ℓ_B)` in dimension `s₀ + s`. -/
theorem satisfiesHodgeRiemann_tensorGrading_map_iff (hA : IsPoincareDualityAlgebra A r deg)
    (hB : IsPoincareDualityAlgebra B s degB) (hT : IsPoincareDualityAlgebra T s₀ deg₀)
    {ℓ : R} {ℓ₀ : S₀} {ℓB : S} (hℓ₀ : ℓ₀ ∈ T 1) (hℓB : ℓB ∈ B 1) {c : ℕ} (hr : r = s₀ + 2 * c)
    (σ : ℝ) (hσ : (-1 : ℝ) ^ c * σ = 1) (e : S₀ →ₗ[ℝ] R) (he : ∀ a, e (ℓ₀ * a) = ℓ * e a)
    (hdeg : ∀ p q, p + q = s₀ → ∀ a ∈ T p, ∀ b ∈ T q, deg (e a * e b) = σ * deg₀ (a * b))
    (hinj : ∀ q, Set.InjOn e (T q)) {V : ℕ → Submodule ℝ R}
    (hV : ∀ q, V (q + c) = (T q).map e) (hV0 : ∀ q < c, V q = ⊥) (hVA : ∀ q, V q ≤ A q) :
    SatisfiesHodgeRiemann (r + s) (tensorDeg deg degB) (ℓ ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB)
        (tensorGrading V B) ↔
      HodgeRiemann (tensorGrading T B) (s₀ + s) (tensorDeg deg₀ degB)
        (ℓ₀ ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB) := by
  set E : S₀ ⊗[ℝ] S →ₗ[ℝ] R ⊗[ℝ] S := TensorProduct.map e LinearMap.id with hE
  have hTB := hT.tensorProduct hB
  have hmem : ℓ₀ ⊗ₜ[ℝ] (1 : S) + (1 : S₀) ⊗ₜ[ℝ] ℓB ∈ tensorGrading T B 1 :=
    add_mem (tmul_mem_tensorGrading (p := 1) (q := 0) hℓ₀ hB.one_mem)
      (tmul_mem_tensorGrading (p := 0) (q := 1) hT.one_mem hℓB)
  refine satisfiesHodgeRiemann_map_iff hTB hmem (by omega) σ hσ E ?_ ?_ ?_ ?_ ?_
  · -- `E` intertwines the classes.
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, one_mul, map_add, hE, map_id_tmul, map_id_tmul, map_id_tmul, he, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        one_mul]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  · -- `E` multiplies the degree by `σ`.
    intro p q hpq x hx y hy
    refine tensorGrading_induction
      (P := fun x => tensorDeg deg degB (E x * E y) = σ * tensorDeg deg₀ degB (x * y))
      (by simp) (fun x x' hx hx' => by rw [map_add, add_mul, map_add, hx, hx', add_mul, map_add,
        mul_add])
      (fun t x hx => by rw [map_smul, smul_mul_assoc, map_smul, hx, smul_mul_assoc, map_smul,
        smul_eq_mul, smul_eq_mul, mul_left_comm]) ?_ hx
    intro i j a b hij ha hb
    refine tensorGrading_induction
      (P := fun y => tensorDeg deg degB (E (a ⊗ₜ[ℝ] b) * E y) =
        σ * tensorDeg deg₀ degB (a ⊗ₜ[ℝ] b * y))
      (by simp) (fun y y' hy hy' => by rw [map_add, mul_add, map_add, hy, hy', mul_add, map_add,
        mul_add])
      (fun t y hy => by rw [map_smul, mul_smul_comm, map_smul, hy, mul_smul_comm, map_smul,
        smul_eq_mul, smul_eq_mul, mul_left_comm]) ?_ hy
    intro i' j' a' b' hij' ha' hb'
    rw [hE, map_id_tmul, map_id_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, tensorDeg_tmul, tensorDeg_tmul]
    by_cases h : j + j' = s
    · rw [hdeg i i' (by omega) a ha a' ha']
      ring
    · rw [hB.deg_eq_zero (j + j') h _ (hB.mul_mem hb hb')]
      ring
  · -- `E` is injective on every graded piece.
    intro n x hx x' hx' hxx'
    rw [← sub_eq_zero]
    have hz : x - x' ∈ tensorGrading T B n := sub_mem hx hx'
    have hEz : E (x - x') = 0 := by rw [map_sub, hxx', sub_self]
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hz
    rw [← hμ] at hEz ⊢
    -- The image of a summand of type `(i, j)` lies in the span of `A (i + c) ⊗ S`.
    have hpiece₀ : ∀ (pq : ℕ × ℕ) (i : ℕ) (w : T pq.1 ⊗[ℝ] B pq.2),
        TensorProduct.map (hA.proj (i + c)) LinearMap.id
            (E (TensorProduct.map (T pq.1).subtype (B pq.2).subtype w)) =
          if pq.1 = i then E (TensorProduct.map (T pq.1).subtype (B pq.2).subtype w) else 0 := by
      intro pq i w
      induction w using TensorProduct.inductionOn with
      | tmul a b =>
        have hea : e a ∈ A (pq.1 + c) := hVA _ (by rw [hV]; exact Submodule.mem_map_of_mem a.2)
        simp only [TensorProduct.map_tmul, Submodule.coe_subtype, hE, LinearMap.id_apply,
          hA.proj_of_mem hea, add_left_inj]
        split_ifs <;> simp
      | add w w' hw hw' =>
        rw [map_add, map_add, map_add, hw, hw']
        split_ifs <;> simp
    have hpiece : ∀ (pq : ℕ × ℕ) (i : ℕ),
        TensorProduct.map (hA.proj (i + c)) LinearMap.id (E (μ pq)) =
          if pq.1 = i then E (μ pq) else 0 := by
      intro pq i
      obtain ⟨w, hw⟩ := (μ pq).2
      rw [← hw]
      exact hpiece₀ pq i w
    -- Each summand vanishes.
    have hzero : ∀ pq ∈ Finset.HasAntidiagonal.antidiagonal n, (μ pq : S₀ ⊗[ℝ] S) = 0 := by
      intro pq hpq
      have h1 := congrArg (TensorProduct.map (hA.proj (pq.1 + c)) LinearMap.id) hEz
      rw [map_sum, map_sum, map_zero, Finset.sum_eq_single pq] at h1
      · simp only [hpiece, ↓reduceIte] at h1
        obtain ⟨w, hw⟩ := (μ pq).2
        rw [← hw] at h1 ⊢
        have hinj' : Function.Injective (TensorProduct.map (e ∘ₗ (T pq.1).subtype)
            (B pq.2).subtype) := by
          refine TensorProduct.map_injective_of_flat_flat _ _ ?_ (B pq.2).subtype_injective
          intro a a' haa'
          exact Subtype.ext (hinj pq.1 a.2 a'.2 haa')
        have : E (TensorProduct.map (T pq.1).subtype (B pq.2).subtype w) =
            TensorProduct.map (e ∘ₗ (T pq.1).subtype) (B pq.2).subtype w := by
          rw [hE, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
        rw [this] at h1
        rw [hinj' (h1.trans (map_zero _).symm), map_zero]
      · intro pq' hpq' hne
        rw [hpiece, ite_eq_right_iff]
        intro h
        refine absurd ?_ hne
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq'
        ext <;> omega
      · intro h
        exact absurd hpq h
    exact Finset.sum_eq_zero hzero
  · -- The images of the graded pieces of `S₀ ⊗ S`.
    intro n
    apply le_antisymm
    · rw [tensorGrading_le_iff]
      intro p q a b hpq ha hb
      by_cases hp : p < c
      · rw [hV0 p hp, Submodule.mem_bot] at ha
        rw [ha, zero_tmul]
        exact zero_mem _
      · obtain ⟨i, rfl⟩ : ∃ i, p = i + c := ⟨p - c, by omega⟩
        rw [hV] at ha
        obtain ⟨a₀, ha₀, rfl⟩ := ha
        exact ⟨a₀ ⊗ₜ[ℝ] b, (show i + q = n by omega) ▸ tmul_mem_tensorGrading ha₀ hb, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, tensorGrading_le_iff]
      intro i j a b hij ha hb
      rw [Submodule.mem_comap, hE, map_id_tmul, show n + c = (i + c) + j by omega]
      refine tmul_mem_tensorGrading ?_ hb
      rw [hV]
      exact Submodule.mem_map_of_mem ha
  · -- Below degree `c` nothing is left.
    intro n hn
    rw [eq_bot_iff, tensorGrading_le_iff]
    intro p q a b hpq ha hb
    rw [hV0 p (by omega), Submodule.mem_bot] at ha
    rw [ha, zero_tmul]
    exact zero_mem _

end Decomposition

end MathlibExt.RingTheory.PoincareDuality
