/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.RingTheory.SuperAlgebra.GradedTensorCongruence
import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.StdBasis

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.GradedTensorCongruence

open GradedTensorProduct

private abbrev V := Fin 2 → ℚ
private abbrev V' := ULift.{1} V
private abbrev E := ExteriorAlgebra ℚ V
private abbrev E' := ExteriorAlgebra ℚ V'
private abbrev b := Pi.basisFun ℚ (Fin 2)
private abbrev raise : V ≃ₗ[ℚ] V' := ULift.moduleEquiv.symm
private abbrev b' := b.map raise

private def perm : V ≃ₗ[ℚ] V where
  toFun v i := v (Equiv.swap 0 1 i)
  invFun v i := v (Equiv.swap 0 1 i)
  left_inv v := funext fun i ↦ congrArg v (Equiv.swap_apply_self 0 1 i)
  right_inv v := funext fun i ↦ congrArg v (Equiv.swap_apply_self 0 1 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev liftPerm : V ≃ₗ[ℚ] V' := perm.trans raise

private def exteriorPerm : E ≃ₐ[ℚ] E' := by
  refine AlgEquiv.ofAlgHom (ExteriorAlgebra.map liftPerm.toLinearMap)
    (ExteriorAlgebra.map liftPerm.symm.toLinearMap) ?_ ?_
  · rw [ExteriorAlgebra.map_comp_map]
    have h : liftPerm.toLinearMap.comp liftPerm.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ liftPerm.apply_symm_apply v
    rw [h, ExteriorAlgebra.map_id]
  · rw [ExteriorAlgebra.map_comp_map]
    have h : liftPerm.symm.toLinearMap.comp liftPerm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ liftPerm.symm_apply_apply v
    rw [h, ExteriorAlgebra.map_id]

private theorem exteriorPerm_ι (v : V) :
    exteriorPerm (ExteriorAlgebra.ι ℚ v) = ExteriorAlgebra.ι ℚ (liftPerm v) :=
  ExteriorAlgebra.map_apply_ι _ _

private theorem exteriorPerm_symm_ι (v : V') :
    exteriorPerm.symm (ExteriorAlgebra.ι ℚ v) = ExteriorAlgebra.ι ℚ (liftPerm.symm v) :=
  ExteriorAlgebra.map_apply_ι _ _

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
private abbrev p : E →ₐ[ℚ] E := CliffordAlgebra.involute
private abbrev p' : E' →ₐ[ℚ] E' := CliffordAlgebra.involute
private abbrev A := p.parityPiece
private abbrev A' := p'.parityPiece
private abbrev P := ℚ × ℚ
private abbrev B := GradedAlgebra.trivialGrading ℚ P

private theorem exteriorPerm_commutes (a : E) : exteriorPerm (p a) = p' (exteriorPerm a) := by
  have h : exteriorPerm.toAlgHom.comp p = p'.comp exteriorPerm.toAlgHom := by
    apply ExteriorAlgebra.hom_ext
    refine LinearMap.ext fun v ↦ ?_
    change exteriorPerm (p (ExteriorAlgebra.ι ℚ v)) =
      p' (exteriorPerm (ExteriorAlgebra.ι ℚ v))
    have hp (x : V) : p (ExteriorAlgebra.ι ℚ x) = -ExteriorAlgebra.ι ℚ x :=
      CliffordAlgebra.involute_ι x
    have hp' (x : V') : p' (ExteriorAlgebra.ι ℚ x) = -ExteriorAlgebra.ι ℚ x :=
      CliffordAlgebra.involute_ι x
    simp only [hp, hp', exteriorPerm_ι, map_neg]
  exact DFunLike.congr_fun h a

private theorem hA {i : ZMod 2} {x : E} (hx : x ∈ A i) : exteriorPerm x ∈ A' i :=
  AlgHom.map_mem_parityPiece p p' exteriorPerm.toAlgHom exteriorPerm_commutes hx

private def evenSwap : P ≃ₐ[ℚ] P where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem hB {i : ZMod 2} {x : P} (hx : x ∈ B i) : evenSwap x ∈ B i := by
  rcases ZMod.eq_zero_or_one i with rfl | rfl
  · simp [B, GradedAlgebra.trivialGrading]
  · have hz : x = 0 := by simpa [B, GradedAlgebra.trivialGrading] using hx
    rw [hz, map_zero]
    exact (B 1).zero_mem

private abbrev equiv :=
  parityCongr (𝒜 := A) (𝒜' := A') (ℬ := B) (ℬ' := B) exteriorPerm evenSwap @hA @hB

private theorem basis_singleton {W : Type*} [AddCommGroup W] [Module ℚ W]
    (d : Module.Basis (Fin 2) ℚ W) (i : Fin 2) :
    d.ExteriorAlgebra {i} = ExteriorAlgebra.ι ℚ (d i) := by
  have hcard : ({i} : Finset (Fin 2)).card = 1 := Finset.card_singleton i
  have hi : ({i} : Finset (Fin 2)).orderEmbOfFin hcard 0 = i :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {i} hcard 0)
  rw [ExteriorAlgebra.basis_apply_ofCard d hcard]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, hi]

private theorem perm0 : perm (b 0) = b 1 := by
  ext i
  fin_cases i <;> simp [perm, Pi.basisFun_apply, Equiv.swap_apply_def]

private theorem perm1 : perm (b 1) = b 0 := by
  ext i
  fin_cases i <;> simp [perm, Pi.basisFun_apply, Equiv.swap_apply_def]

private theorem forwardGenerator :
    exteriorPerm (b.ExteriorAlgebra {0}) = b'.ExteriorAlgebra {1} := by
  rw [basis_singleton b 0, basis_singleton b' 1, exteriorPerm_ι]
  change ExteriorAlgebra.ι ℚ (raise (perm (b 0))) = ExteriorAlgebra.ι ℚ (raise (b 1))
  rw [perm0]

private theorem inverseGenerator :
    exteriorPerm.symm (b'.ExteriorAlgebra {0}) = b.ExteriorAlgebra {1} := by
  rw [basis_singleton b' 0, basis_singleton b 1, exteriorPerm_symm_ι]
  have h : liftPerm.symm (b' 0) = b 1 := by
    apply liftPerm.injective
    rw [liftPerm.apply_symm_apply]
    change raise (b 0) = raise (perm (b 1))
    rw [perm1]
  rw [h]

private theorem forwardValue : equiv (b.ExteriorAlgebra {0} ᵍ⊗ₜ[ℚ] ((2, 3) : P)) =
    b'.ExteriorAlgebra {1} ᵍ⊗ₜ[ℚ] ((3, 2) : P) := by
  change parityMap (congrForward exteriorPerm @hA)
    (congrForward (𝒜 := B) (𝒜' := B) evenSwap @hB)
    (b.ExteriorAlgebra {0} ᵍ⊗ₜ[ℚ] ((2, 3) : P)) = _
  rw [parityMap_tmul]
  change (exteriorPerm (b.ExteriorAlgebra {0}) ᵍ⊗ₜ[ℚ] ((3, 2) : P) : A' ᵍ⊗[ℚ] B) = _
  rw [forwardGenerator]

private theorem inverseValue : equiv.symm (b'.ExteriorAlgebra {0} ᵍ⊗ₜ[ℚ] ((5, 7) : P)) =
    b.ExteriorAlgebra {1} ᵍ⊗ₜ[ℚ] ((7, 5) : P) := by
  change parityMap (congrBackward exteriorPerm @hA)
    (congrBackward (𝒜 := B) (𝒜' := B) evenSwap @hB)
    (b'.ExteriorAlgebra {0} ᵍ⊗ₜ[ℚ] ((5, 7) : P)) = _
  rw [parityMap_tmul]
  change (exteriorPerm.symm (b'.ExteriorAlgebra {0}) ᵍ⊗ₜ[ℚ] ((7, 5) : P) : A ᵍ⊗[ℚ] B) = _
  rw [inverseGenerator]

private def readCoord {W : Type*} [AddCommGroup W] [Module ℚ W]
    (d : Module.Basis (Fin 2) ℚ W) (G : ZMod 2 → Submodule ℚ (ExteriorAlgebra ℚ W))
    [GradedAlgebra G] (i : Fin 2) (c : P →ₗ[ℚ] ℚ) : (G ᵍ⊗[ℚ] B) →ₗ[ℚ] ℚ :=
  d.ExteriorAlgebra.coord {i} ∘ₗ (TensorProduct.rid ℚ (ExteriorAlgebra ℚ W)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id c ∘ₗ (of ℚ G B).symm.toLinearMap

private theorem readPure {W : Type*} [AddCommGroup W] [Module ℚ W]
    (d : Module.Basis (Fin 2) ℚ W) (G : ZMod 2 → Submodule ℚ (ExteriorAlgebra ℚ W))
    [GradedAlgebra G] (i j : Fin 2) (c : P →ₗ[ℚ] ℚ) (q : P) :
    readCoord d G i c (d.ExteriorAlgebra {j} ᵍ⊗ₜ[ℚ] q) = if j = i then c q else 0 := by
  change d.ExteriorAlgebra.coord {i} ((TensorProduct.rid ℚ (ExteriorAlgebra ℚ W))
    (TensorProduct.map LinearMap.id c (d.ExteriorAlgebra {j} ⊗ₜ[ℚ] q))) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul, map_smul]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Finset.singleton_inj]
  split <;> simp_all

-- The forward path moves the support and reads both distinct even coordinates.
example :
    let out := equiv (b.ExteriorAlgebra {0} ᵍ⊗ₜ[ℚ] ((2, 3) : P))
    (readCoord b' A' 1 (LinearMap.fst ℚ ℚ ℚ) out,
      readCoord b' A' 1 (LinearMap.snd ℚ ℚ ℚ) out,
      readCoord b' A' 0 (LinearMap.fst ℚ ℚ ℚ) out) = (3, 2, 0) := by
  dsimp only
  rw [forwardValue, readPure, readPure, readPure]
  rfl

-- An independent inverse input starts at singleton zero on the universe-raised carrier.
example :
    let out := equiv.symm (b'.ExteriorAlgebra {0} ᵍ⊗ₜ[ℚ] ((5, 7) : P))
    (readCoord b A 1 (LinearMap.fst ℚ ℚ ℚ) out,
      readCoord b A 1 (LinearMap.snd ℚ ℚ ℚ) out,
      readCoord b A 0 (LinearMap.fst ℚ ℚ ℚ) out) = (7, 5, 0) := by
  dsimp only
  rw [inverseValue, readPure, readPure, readPure]
  rfl

example : equiv (b.ExteriorAlgebra {0} ᵍ⊗ₜ[ℚ] ((2, 3) : P)) =
    exteriorPerm (b.ExteriorAlgebra {0}) ᵍ⊗ₜ[ℚ] evenSwap (2, 3) :=
  parityCongr_tmul exteriorPerm evenSwap (@hA) (@hB) _ _

example : equiv.symm (b'.ExteriorAlgebra {0} ᵍ⊗ₜ[ℚ] ((5, 7) : P)) =
    exteriorPerm.symm (b'.ExteriorAlgebra {0}) ᵍ⊗ₜ[ℚ] evenSwap.symm (5, 7) :=
  parityCongr_symm_tmul exteriorPerm evenSwap (@hA) (@hB) _ _

example : equiv (b.ExteriorAlgebra {0} ᵍ⊗ₜ[ℚ] ((2, 3) : P)) ∈ grading A' B 1 := by
  apply (parityCongr_mem_iff exteriorPerm evenSwap (@hA) (@hB)).2
  have hOdd : b.ExteriorAlgebra {0} ∈ A 1 := (AlgHom.mem_parityPiece_one p _).2 (by
    simpa using ExteriorAlgebra.involute_basis b ({0} : Finset (Fin 2)))
  have hEven : ((2, 3) : P) ∈ B 0 := by simp [B, GradedAlgebra.trivialGrading]
  simpa only [add_zero] using tmul_mem_grading A B hOdd hEven

end MathlibExtTest.GradedTensorCongruence
