/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.SemisimplifiedReduction
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The semisimplified reduction of an integral representation, with its kernel

For a commutative local ring `O` and `ρ : G →* GL n O`, the semisimplification of the reduction of
`ρ`, taken on the quotient of `G` by the kernel of the reduction and pulled back, is a matrix
representation `φ : G →* GL n k` that is semisimple, has the reduced characteristic polynomials,
and is trivial wherever the reduction of `ρ` is
(`Matrix.GeneralLinearGroup.exists_semisimple_reduction_ker_le`). Its kernel is open when `ρ` is
continuous and the maximal ideal of `O` is open
(`Matrix.GeneralLinearGroup.isOpen_ker_of_continuous`).
-/

@[expose] public section

open Module

universe u v

/-- Pulling a representation back along a surjective homomorphism keeps its
subrepresentations. -/
def Representation.subrepCompOrderIso {k G Q W : Type*} [Field k] [Monoid G] [Monoid Q]
    [AddCommGroup W] [Module k W] (ψ : Representation k Q W) {f : G →* Q}
    (hf : Function.Surjective f) : Subrepresentation (ψ.comp f) ≃o Subrepresentation ψ where
  toFun S := ⟨S.toSubmodule, fun q v hv => by
    obtain ⟨g, rfl⟩ := hf q
    exact S.apply_mem_toSubmodule g hv⟩
  invFun S := ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (f g) hv⟩
  left_inv S := rfl
  right_inv S := rfl
  map_rel_iff' := Iff.rfl

/-- Subrepresentations correspond under a linear equivalence intertwining two
representations. -/
def Representation.subrepOrderIsoOfEquiv {k G W V : Type*} [Field k] [Monoid G]
    [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V] {ψ : Representation k G W}
    {ψ' : Representation k G V} (e : W ≃ₗ[k] V) (he : ∀ g w, ψ' g (e w) = e (ψ g w)) :
    Subrepresentation ψ ≃o Subrepresentation ψ' where
  toFun S := ⟨S.toSubmodule.map (e : W →ₗ[k] V), fun g v hv => by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨ψ g w, S.apply_mem_toSubmodule g hw, (he g w).symm⟩⟩
  invFun S := ⟨S.toSubmodule.map (e.symm : V →ₗ[k] W), fun g w hw => by
    obtain ⟨v, hv, rfl⟩ := hw
    refine ⟨ψ' g v, S.apply_mem_toSubmodule g hv, ?_⟩
    apply e.injective
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [← he, LinearEquiv.apply_symm_apply]⟩
  left_inv S := Subrepresentation.ext (by
    change Submodule.map _ (Submodule.map _ _) = _
    rw [← Submodule.map_comp]
    simp)
  right_inv S := Subrepresentation.ext (by
    change Submodule.map _ (Submodule.map _ _) = _
    rw [← Submodule.map_comp]
    simp)
  map_rel_iff' {S T} := by
    change S.toSubmodule.map (e : W →ₗ[k] V) ≤ T.toSubmodule.map (e : W →ₗ[k] V) ↔
      S.toSubmodule ≤ T.toSubmodule
    exact Submodule.map_le_map_iff_of_injective e.injective _ _

namespace Matrix.GeneralLinearGroup

open IsLocalRing

/-- The linear representation on `n → k` of a homomorphism `G →* GL n k`. -/
noncomputable def toRep {k : Type*} [Field k] {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] (φ : G →* GL n k) : Representation k G (n → k) :=
  (Matrix.toLinAlgEquiv' : Matrix n n k ≃ₐ[k] _).toMonoidHom.comp ((Units.coeHom _).comp φ)

theorem charpoly_toRep {k : Type*} [Field k] {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] (φ : G →* GL n k) (g : G) :
    (toRep φ g).charpoly = (φ g : Matrix n n k).charpoly := by
  change (Matrix.toLin' (φ g : Matrix n n k)).charpoly = _
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun _ n), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

-- **The semisimplified reduction, trivial where the reduction is.** For a commutative local ring
-- `O` and `ρ : G →* GL n O`, there is a semisimple `φ : G →* GL n k` over the residue field `k`
-- with `det (T - φ g)` the reduction of `det (T - ρ g)`, and `φ σ = 1` whenever `ρ σ ≡ 1`: the
-- semisimplification of the reduction of `ρ` on `G` modulo the kernel of that reduction.
theorem exists_semisimple_reduction_ker_le {O : Type u} [CommRing O] [IsLocalRing O]
    {G : Type*} [Group G] {n : Type v} [Fintype n] [DecidableEq n] (ρ : G →* GL n O) :
    ∃ φ : G →* GL n (ResidueField O), (toRep φ).IsSemisimpleRepresentation ∧
      (∀ g, (toRep φ g).charpoly = ((ρ g : Matrix n n O).charpoly).map (residue O)) ∧
      ∀ σ, (ρ σ : Matrix n n O).map (residue O) = 1 → φ σ = 1 := by
  classical
  let K := (residueRep ρ).ker
  let ρ' : Representation (ResidueField O) (G ⧸ K) (n → ResidueField O) :=
    QuotientGroup.lift K (residueRep ρ) le_rfl
  obtain ⟨W, _, _, _, ψ, hψ, hd, hc⟩ :=
    MetaMathlibExt.Semisimplification.exists_semisimple_charpoly_eq ρ'
  let b : Basis n (ResidueField O) W :=
    (Module.finBasisOfFinrankEq _ W (hd.trans (Module.finrank_fintype_fun_eq_card _))).reindex
      (Fintype.equivFin n).symm
  let ψG : Representation (ResidueField O) G W := ψ.comp (QuotientGroup.mk' K)
  let φ : G →* GL n (ResidueField O) :=
    (Units.map (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom).comp ψG.toHomUnits
  have hφ : ∀ g, (φ g : Matrix n n (ResidueField O)) = LinearMap.toMatrix b b (ψG g) := fun _ =>
    rfl
  have hint : ∀ g w, toRep φ g (b.equivFun w) = b.equivFun (ψG g w) := by
    intro g w
    change (φ g : Matrix n n (ResidueField O)) *ᵥ b.repr w = b.repr (ψG g w)
    rw [hφ, LinearMap.toMatrix_mulVec_repr]
  refine ⟨φ, ?_, fun g => ?_, fun σ hσ => ?_⟩
  · change ComplementedLattice _
    rw [← (Representation.subrepOrderIsoOfEquiv b.equivFun hint).complementedLattice_iff,
      (Representation.subrepCompOrderIso ψ
        (QuotientGroup.mk'_surjective K)).complementedLattice_iff]
    exact hψ
  · rw [charpoly_toRep, hφ, LinearMap.charpoly_toMatrix]
    change (ψ (QuotientGroup.mk g)).charpoly = _
    rw [hc, ← charpoly_residueRep]
    rfl
  · have hK : σ ∈ K := by
      change residueRep ρ σ = 1
      change Matrix.toLin' ((ρ σ : Matrix n n O).map (residue O)) = 1
      rw [hσ, Matrix.toLin'_one]
      rfl
    have h1 : ψG σ = 1 := by
      change ψ (QuotientGroup.mk σ) = 1
      rw [(QuotientGroup.eq_one_iff σ).mpr hK, map_one]
    apply Units.ext
    rw [hφ, h1]
    change LinearMap.toMatrix b b LinearMap.id = 1
    rw [LinearMap.toMatrix_id]

-- The `σ` whose image under `ρ` reduces to `1` form an open set when `ρ` is continuous and the
-- maximal ideal of `O` is open.
theorem isOpen_setOf_map_residue_eq_one {O : Type u} [CommRing O] [IsLocalRing O]
    [TopologicalSpace O] [IsTopologicalRing O]
    (hm : IsOpen (maximalIdeal O : Set O)) {G : Type*} [Group G] [TopologicalSpace G]
    {n : Type v} [Fintype n] [DecidableEq n] (ρ : G →* GL n O)
    (hρ : Continuous fun σ => (ρ σ : Matrix n n O)) :
    IsOpen {σ | (ρ σ : Matrix n n O).map (residue O) = 1} := by
  have hfib : ∀ c : ResidueField O, IsOpen {x : O | residue O x = c} := by
    intro c
    obtain ⟨x₀, rfl⟩ := residue_surjective c
    have : {x : O | residue O x = residue O x₀} = (fun x => x - x₀) ⁻¹' (maximalIdeal O) := by
      ext x
      change residue O x = residue O x₀ ↔ x - x₀ ∈ maximalIdeal O
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    rw [this]
    exact hm.preimage (continuous_sub_right x₀)
  have : {σ | (ρ σ : Matrix n n O).map (residue O) = 1} =
      ⋂ i, ⋂ j, (fun σ => (ρ σ : Matrix n n O) i j) ⁻¹'
        {x | residue O x = (1 : Matrix n n _) i j} := by
    ext σ
    simp [← Matrix.ext_iff]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (hfib _).preimage ((continuous_apply j).comp ((continuous_apply i).comp hρ))

-- The semisimplified reduction of a continuous representation has an open kernel when the maximal
-- ideal of `O` is open: it contains the open set of `σ` with `ρ σ ≡ 1`.
theorem isOpen_ker_of_continuous {O : Type u} [CommRing O] [IsLocalRing O] [TopologicalSpace O]
    [IsTopologicalRing O] (hm : IsOpen (maximalIdeal O : Set O)) {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {n : Type v} [Fintype n] [DecidableEq n]
    (ρ : G →* GL n O) (hρ : Continuous fun σ => (ρ σ : Matrix n n O))
    {φ : G →* GL n (ResidueField O)}
    (hφ : ∀ σ, (ρ σ : Matrix n n O).map (residue O) = 1 → φ σ = 1) :
    IsOpen (φ.ker : Set G) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    ((isOpen_setOf_map_residue_eq_one hm ρ hρ).mem_nhds ?_) fun σ hσ => hφ σ hσ)
  simp

end Matrix.GeneralLinearGroup
