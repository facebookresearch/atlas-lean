/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyProducts
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Homogeneous cochains under an additive adjunction

An additive adjunction transposes a homogeneous cochain from the mapped
source complex to a coefficient complex. Transposition preserves the Hom
differential, and hence gives an additive equivalence of cocycles. It
respects homogeneous source and coefficient products through the original
functor maps. No homology preservation of either functor is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CochainComplex

universe u₁ u₂ v₁ v₂

namespace CochainComplex.HomComplex

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  (adj : F ⊣ G) {K K' : CochainComplex C ℤ} {L L' : CochainComplex D ℤ}

/-- Transpose each component of a homogeneous cochain through the adjunction. -/
def Cochain.adjointEquiv (n : ℤ) :
    Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n ≃+
      Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun a := Cochain.mk (fun i j hij => adj.homEquiv (K.X i) (L.X j) (a.v i j hij))
  invFun a := Cochain.mk (fun i j hij => (adj.homEquiv (K.X i) (L.X j)).symm (a.v i j hij))
  left_inv a := by
    ext i j hij
    simp only [Cochain.mk_v, Equiv.symm_apply_apply]
  right_inv a := by
    ext i j hij
    simp only [Cochain.mk_v, Equiv.apply_symm_apply]
  map_add' a b := by
    ext i j hij
    simp only [Cochain.mk_v, Cochain.add_v, Adjunction.homAddEquiv_add]

/-- Transposition retains the adjunction's original component map. -/
@[simp]
theorem Cochain.adjointEquiv_v (n : ℤ)
    (a : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n)
    (i j : ℤ) (hij : i + n = j) :
    (Cochain.adjointEquiv adj n a).v i j hij =
      adj.homEquiv (K.X i) (L.X j) (a.v i j hij) := rfl

private theorem homEquiv_units_smul {X : C} {Y : D} (u : ℤˣ) (f : F.obj X ⟶ Y) :
    adj.homEquiv X Y (u • f) = u • adj.homEquiv X Y f := by
  simp only [← Adjunction.homAddEquiv_apply, Units.smul_def, map_zsmul]

/-- Additive transposition commutes with the signed Hom differential. -/
theorem Cochain.adjointEquiv_δ (n m : ℤ)
    (a : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    Cochain.adjointEquiv adj m (δ n m a) = δ n m (Cochain.adjointEquiv adj n a) := by
  by_cases hnm : n + 1 = m
  · ext i j hij
    rw [Cochain.adjointEquiv_v,
      Cochain.δ_v n m hnm a i j hij (j - 1) (i + 1) rfl rfl,
      Cochain.δ_v n m hnm (Cochain.adjointEquiv adj n a) i j hij
        (j - 1) (i + 1) rfl rfl]
    change adj.homEquiv (K.X i) (L.X j)
        (a.v i (j - 1) (by omega) ≫ L.d (j - 1) j +
          m.negOnePow • F.map (K.d i (i + 1)) ≫ a.v (i + 1) j (by omega)) =
      adj.homEquiv (K.X i) (L.X (j - 1)) (a.v i (j - 1) (by omega)) ≫
        G.map (L.d (j - 1) j) +
      m.negOnePow • K.d i (i + 1) ≫
        adj.homEquiv (K.X (i + 1)) (L.X j) (a.v (i + 1) j (by omega))
    rw [Adjunction.homAddEquiv_add, homEquiv_units_smul,
      adj.homEquiv_naturality_right, adj.homEquiv_naturality_left]
  · rw [Cochain.δ_shape n m hnm, map_zero, Cochain.δ_shape n m hnm]

/-- A homogeneous coefficient product transposes to its image under the right adjoint. -/
theorem Cochain.adjointEquiv_comp_right {p q r : ℤ}
    (a : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L p)
    (b : Cochain L L' q) (h : p + q = r) :
    Cochain.adjointEquiv adj r (a.comp b h) =
      (Cochain.adjointEquiv adj p a).comp (b.map G) h := by
  ext i j hij
  rw [Cochain.adjointEquiv_v,
    Cochain.comp_v a b h i (i + p) j rfl (by omega),
    Cochain.comp_v (Cochain.adjointEquiv adj p a) (b.map G) h
      i (i + p) j rfl (by omega)]
  change adj.homEquiv (K.X i) (L'.X j)
      (a.v i (i + p) rfl ≫ b.v (i + p) j (by omega)) =
    adj.homEquiv (K.X i) (L.X (i + p)) (a.v i (i + p) rfl) ≫
      G.map (b.v (i + p) j (by omega))
  exact adj.homEquiv_naturality_right _ _

/-- A homogeneous source product transposes through the original left-adjoint map. -/
theorem Cochain.adjointEquiv_comp_left {p q r : ℤ}
    (a : Cochain K' K p)
    (b : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L q) (h : p + q = r) :
    Cochain.adjointEquiv adj r ((a.map F).comp b h) =
      a.comp (Cochain.adjointEquiv adj q b) h := by
  ext i j hij
  rw [Cochain.adjointEquiv_v,
    Cochain.comp_v (a.map F) b h i (i + p) j rfl (by omega),
    Cochain.comp_v a (Cochain.adjointEquiv adj q b) h i (i + p) j rfl (by omega)]
  change adj.homEquiv (K'.X i) (L.X j)
      (F.map (a.v i (i + p) rfl) ≫ b.v (i + p) j (by omega)) =
    a.v i (i + p) rfl ≫
      adj.homEquiv (K.X (i + p)) (L.X j) (b.v (i + p) j (by omega))
  exact adj.homEquiv_naturality_left _ _

/-- Transpose a closed homogeneous cochain without an exactness assumption on the functors. -/
def Cocycle.adjointEquiv (n : ℤ) :
    Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L n ≃+
      Cocycle K ((G.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun a := Cocycle.mk (Cochain.adjointEquiv adj n a.1) (n + 1) rfl (by
    rw [← Cochain.adjointEquiv_δ, Cocycle.δ_eq_zero, map_zero])
  invFun a := Cocycle.mk ((Cochain.adjointEquiv adj n).symm a.1) (n + 1) rfl (by
    apply (Cochain.adjointEquiv adj (n + 1)).injective
    rw [Cochain.adjointEquiv_δ, AddEquiv.apply_symm_apply, Cocycle.δ_eq_zero, map_zero])
  left_inv a := by
    apply Subtype.ext
    exact AddEquiv.symm_apply_apply _ _
  right_inv a := by
    apply Subtype.ext
    exact AddEquiv.apply_symm_apply _ _
  map_add' a b := by
    apply Subtype.ext
    exact map_add (Cochain.adjointEquiv adj n) a.1 b.1

/-- The right-product transposition law holds on closed homogeneous representatives. -/
theorem Cocycle.adjointEquiv_comp_right {p q r : ℤ}
    (a : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L p)
    (b : Cocycle L L' q) (h : p + q = r) :
    Cocycle.adjointEquiv adj r (a.comp b h) =
      (Cocycle.adjointEquiv adj p a).comp (b.map G) h := by
  apply Subtype.ext
  exact Cochain.adjointEquiv_comp_right adj a.1 b.1 h

/-- The left-product transposition law holds on closed homogeneous representatives. -/
theorem Cocycle.adjointEquiv_comp_left {p q r : ℤ}
    (a : Cocycle K' K p)
    (b : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L q) (h : p + q = r) :
    Cocycle.adjointEquiv adj r ((a.map F).comp b h) =
      a.comp (Cocycle.adjointEquiv adj q b) h := by
  apply Subtype.ext
  exact Cochain.adjointEquiv_comp_left adj a.1 b.1 h

private theorem adjointEquiv_symm_δ (n m : ℤ)
    (a : Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj L) n) :
    (Cochain.adjointEquiv adj m).symm (δ n m a) =
      δ n m ((Cochain.adjointEquiv adj n).symm a) := by
  apply (Cochain.adjointEquiv adj m).injective
  rw [AddEquiv.apply_symm_apply, Cochain.adjointEquiv_δ, AddEquiv.apply_symm_apply]

private def cocycleAdjointClass (n : ℤ) :
    Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L n →+
      CohomologyClass K ((G.mapHomologicalComplex (.up ℤ)).obj L) n :=
  CohomologyClass.mkAddMonoidHom.comp (Cocycle.adjointEquiv adj n).toAddMonoidHom

private def cocycleAdjointClassSymm (n : ℤ) :
    Cocycle K ((G.mapHomologicalComplex (.up ℤ)).obj L) n →+
      CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K) L n :=
  CohomologyClass.mkAddMonoidHom.comp (Cocycle.adjointEquiv adj n).symm.toAddMonoidHom

private theorem adjointClass_boundaries (n : ℤ) :
    coboundaries ((F.mapHomologicalComplex (.up ℤ)).obj K) L n ≤
      (cocycleAdjointClass adj n).ker := by
  rintro ⟨x, hx⟩ ⟨m, hm, z, rfl⟩
  change CohomologyClass.mk (Cocycle.adjointEquiv adj n ⟨δ m n z, hx⟩) = 0
  rw [CohomologyClass.mk_eq_zero_iff]
  refine ⟨m, hm, Cochain.adjointEquiv adj m z, ?_⟩
  exact (Cochain.adjointEquiv_δ adj m n z).symm

private theorem adjointClassSymm_boundaries (n : ℤ) :
    coboundaries K ((G.mapHomologicalComplex (.up ℤ)).obj L) n ≤
      (cocycleAdjointClassSymm adj n).ker := by
  rintro ⟨x, hx⟩ ⟨m, hm, z, rfl⟩
  change CohomologyClass.mk ((Cocycle.adjointEquiv adj n).symm ⟨δ m n z, hx⟩) = 0
  rw [CohomologyClass.mk_eq_zero_iff]
  refine ⟨m, hm, (Cochain.adjointEquiv adj m).symm z, ?_⟩
  exact (adjointEquiv_symm_δ adj m n z).symm

/-- The additive adjunction identifies homogeneous cohomology classes without global exactness. -/
def CohomologyClass.adjointEquiv (n : ℤ) :
    CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K) L n ≃+
      CohomologyClass K ((G.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun := CohomologyClass.descAddMonoidHom (cocycleAdjointClass adj n)
    (adjointClass_boundaries adj n)
  invFun := CohomologyClass.descAddMonoidHom (cocycleAdjointClassSymm adj n)
    (adjointClassSymm_boundaries adj n)
  left_inv a := by
    obtain ⟨a, rfl⟩ := CohomologyClass.mk_surjective a
    change CohomologyClass.mk ((Cocycle.adjointEquiv adj n).symm
      (Cocycle.adjointEquiv adj n a)) = CohomologyClass.mk a
    rw [AddEquiv.symm_apply_apply]
  right_inv a := by
    obtain ⟨a, rfl⟩ := CohomologyClass.mk_surjective a
    change CohomologyClass.mk (Cocycle.adjointEquiv adj n
      ((Cocycle.adjointEquiv adj n).symm a)) = CohomologyClass.mk a
    rw [AddEquiv.apply_symm_apply]
  map_add' a b := map_add
    (CohomologyClass.descAddMonoidHom (cocycleAdjointClass adj n)
      (adjointClass_boundaries adj n)) a b

/-- The cohomology comparison uses the transposed closed representative. -/
@[simp]
theorem CohomologyClass.adjointEquiv_mk (n : ℤ)
    (a : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    CohomologyClass.adjointEquiv adj n (CohomologyClass.mk a) =
      CohomologyClass.mk (Cocycle.adjointEquiv adj n a) := rfl

/-- Positive coefficient products retain their transposed representatives in cohomology. -/
theorem CohomologyClass.adjointEquiv_comp_right {p q r : ℤ}
    (a : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L p)
    (b : Cocycle L L' q) (h : p + q = r) :
    CohomologyClass.adjointEquiv adj r
        ((CohomologyClass.mk a).comp (CohomologyClass.mk b) h) =
      (CohomologyClass.adjointEquiv adj p (CohomologyClass.mk a)).comp
        (CohomologyClass.mk (b.map G)) h := by
  simp only [CohomologyClass.comp_mk, CohomologyClass.adjointEquiv_mk,
    Cocycle.adjointEquiv_comp_right]

/-- Positive source products retain their transposed representatives in cohomology. -/
theorem CohomologyClass.adjointEquiv_comp_left {p q r : ℤ}
    (a : Cocycle K' K p)
    (b : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L q) (h : p + q = r) :
    CohomologyClass.adjointEquiv adj r
        ((CohomologyClass.mk (a.map F)).comp (CohomologyClass.mk b) h) =
      (CohomologyClass.mk a).comp
        (CohomologyClass.adjointEquiv adj q (CohomologyClass.mk b)) h := by
  simp only [CohomologyClass.comp_mk, CohomologyClass.adjointEquiv_mk,
    Cocycle.adjointEquiv_comp_left]

end CochainComplex.HomComplex
