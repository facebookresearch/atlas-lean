/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Concrete cycle classes in the native module homology

For a short complex of R-modules, the native homology is canonically isomorphic
to the kernel of its outgoing map modulo the image of its incoming map into that
kernel. The cycle-class map uses this existing isomorphism and the actual quotient
map. Its kernel consists exactly of boundaries.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R] (S : ShortComplex (ModuleCat.{v} R))

/-- The linear map from the concrete kernel of the outgoing differential to native
homology, using the existing kernel/image quotient comparison. -/
def moduleCycleClassMap : LinearMap.ker S.g.hom →ₗ[R] S.homology :=
  S.moduleCatHomologyIso.inv.hom.comp (LinearMap.range S.moduleCatToCycles).mkQ

/-- The native homology class of a concrete cycle x. -/
def moduleCycleClass (x : S.X₂) (hx : S.g.hom x = 0) : S.homology :=
  moduleCycleClassMap S ⟨x, hx⟩

/-- The concrete cycle-class map agrees with the native cycles-to-homology projection. -/
theorem moduleCycleClass_eq_homologyπ (x : S.X₂) (hx : S.g.hom x = 0) :
    moduleCycleClass S x hx =
      S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom ⟨x, hx⟩) := by
  have h := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_π ⟨x, hx⟩
  exact h.symm

/-- A concrete cycle has zero native homology class exactly when it belongs to the
range of the incoming differential. No additional exactness hypothesis is used. -/
theorem moduleCycleClass_eq_zero_iff (x : S.X₂) (hx : S.g.hom x = 0) :
    moduleCycleClass S x hx = 0 ↔ x ∈ LinearMap.range S.f.hom := by
  have hi := (ModuleCat.mono_iff_injective S.moduleCatHomologyIso.inv).mp inferInstance
  have hq : moduleCycleClass S x hx = 0 ↔
      (LinearMap.range S.moduleCatToCycles).mkQ ⟨x, hx⟩ = 0 := by
    constructor
    · intro h
      apply hi
      exact h.trans (map_zero S.moduleCatHomologyIso.inv.hom).symm
    · intro h
      change S.moduleCatHomologyIso.inv.hom
        ((LinearMap.range S.moduleCatToCycles).mkQ ⟨x, hx⟩) = 0
      rw [h, map_zero]
  rw [hq]
  change ⟨x, hx⟩ ∈ LinearMap.ker (LinearMap.range S.moduleCatToCycles).mkQ ↔
    x ∈ LinearMap.range S.f.hom
  rw [Submodule.ker_mkQ]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

/-- An incoming boundary represents zero in the native homology. -/
theorem moduleCycleClass_boundary (y : S.X₁) :
    moduleCycleClass S (S.f.hom y) (S.moduleCat_zero_apply y) = 0 :=
  (moduleCycleClass_eq_zero_iff S _ _).mpr ⟨y, rfl⟩

/-- Cycle classes respect addition with the induced cycle proof. -/
theorem moduleCycleClass_add (x y : S.X₂) (hx : S.g.hom x = 0) (hy : S.g.hom y = 0) :
    moduleCycleClass S (x + y) (by rw [map_add, hx, hy, add_zero]) =
      moduleCycleClass S x hx + moduleCycleClass S y hy := by
  exact (moduleCycleClassMap S).map_add ⟨x, hx⟩ ⟨y, hy⟩

/-- Cycle classes respect subtraction with the induced cycle proof. -/
theorem moduleCycleClass_sub (x y : S.X₂) (hx : S.g.hom x = 0) (hy : S.g.hom y = 0) :
    moduleCycleClass S (x - y) (by rw [map_sub, hx, hy, sub_self]) =
      moduleCycleClass S x hx - moduleCycleClass S y hy := by
  exact (moduleCycleClassMap S).map_sub ⟨x, hx⟩ ⟨y, hy⟩

/-- Two concrete cycles have the same native homology class exactly when their
difference is a boundary. -/
theorem moduleCycleClass_eq_iff (x y : S.X₂) (hx : S.g.hom x = 0) (hy : S.g.hom y = 0) :
    moduleCycleClass S x hx = moduleCycleClass S y hy ↔
      x - y ∈ LinearMap.range S.f.hom := by
  rw [← sub_eq_zero, ← moduleCycleClass_sub, moduleCycleClass_eq_zero_iff]

/-- Cycle classes respect the coefficient-ring action. -/
theorem moduleCycleClass_smul (r : R) (x : S.X₂) (hx : S.g.hom x = 0) :
    moduleCycleClass S (r • x) (by rw [map_smul, hx, smul_zero]) =
      r • moduleCycleClass S x hx :=
  (moduleCycleClassMap S).map_smul r ⟨x, hx⟩

/-- Native homology maps carry a concrete cycle class to the class of its image.
The target cycle proof may be any proof of the equation supplied by the outgoing square. -/
theorem moduleCycleClass_naturality {T : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ T)
    (x : S.X₂) (hx : S.g.hom x = 0) (hy : T.g.hom (φ.τ₂.hom x) = 0) :
    (homologyMap φ).hom (moduleCycleClass S x hx) =
      moduleCycleClass T (φ.τ₂.hom x) hy := by
  let zS : LinearMap.ker S.g.hom := ⟨x, hx⟩
  let zT : LinearMap.ker T.g.hom := ⟨φ.τ₂.hom x, hy⟩
  have hiS := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles zS
  have hiT := ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_iCycles zT
  change S.iCycles.hom (S.moduleCatCyclesIso.inv.hom zS) = x at hiS
  change T.iCycles.hom (T.moduleCatCyclesIso.inv.hom zT) = φ.τ₂.hom x at hiT
  have hm : (cyclesMap φ).hom (S.moduleCatCyclesIso.inv.hom zS) =
      T.moduleCatCyclesIso.inv.hom zT := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have h := ConcreteCategory.congr_hom (cyclesMap_i φ)
      (S.moduleCatCyclesIso.inv.hom zS)
    change T.iCycles.hom ((cyclesMap φ).hom (S.moduleCatCyclesIso.inv.hom zS)) =
      φ.τ₂.hom (S.iCycles.hom (S.moduleCatCyclesIso.inv.hom zS)) at h
    rw [hiT, h, hiS]
  rw [moduleCycleClass_eq_homologyπ, moduleCycleClass_eq_homologyπ]
  have hn := ConcreteCategory.congr_hom (homologyπ_naturality φ)
    (S.moduleCatCyclesIso.inv.hom zS)
  change (homologyMap φ).hom
      (S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom zS)) =
    T.homologyπ.hom ((cyclesMap φ).hom (S.moduleCatCyclesIso.inv.hom zS)) at hn
  exact hn.trans (congrArg T.homologyπ.hom hm)

end CategoryTheory.ShortComplex

namespace ModuleCat

variable {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{v} R) c)

/-- A concrete cycle class in a homological complex, with the incoming and outgoing
neighbours specified explicitly. The existing short-complex comparison supplies its
identification with native homology. -/
def cycleClassAt (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (x : K.X j) (hx : (K.d j k).hom x = 0) : K.homology j :=
  (K.homologyIsoSc' i j k hi hk).inv.hom
    (ShortComplex.moduleCycleClass (K.sc' i j k) x hx)

/-- A concrete cycle class is zero exactly when the cycle is in the range of the
specified incoming differential. The neighbour equations are mathematical shape
witnesses, rather than assumptions about a homology isomorphism. -/
theorem cycleClassAt_eq_zero_iff (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (x : K.X j) (hx : (K.d j k).hom x = 0) :
    cycleClassAt K i j k hi hk x hx = 0 ↔ x ∈ LinearMap.range (K.d i j).hom := by
  subst i
  subst k
  simp only [cycleClassAt, HomologicalComplex.homologyIsoSc'_eq_refl,
    Iso.refl_inv, ModuleCat.hom_id, LinearMap.id_apply]
  exact ShortComplex.moduleCycleClass_eq_zero_iff (K.sc j) x hx

/-- A chain map takes a concrete cycle class to the class of its degreewise image.
Both classes use the same explicit incoming and outgoing neighbours. -/
theorem cycleClassAt_naturality {L : HomologicalComplex (ModuleCat.{v} R) c}
    (φ : K ⟶ L) (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (x : K.X j) (hx : (K.d j k).hom x = 0)
    (hy : (L.d j k).hom ((φ.f j).hom x) = 0) :
    (HomologicalComplex.homologyMap φ j).hom (cycleClassAt K i j k hi hk x hx) =
      cycleClassAt L i j k hi hk ((φ.f j).hom x) hy := by
  subst i
  subst k
  simp only [cycleClassAt, HomologicalComplex.homologyIsoSc'_eq_refl,
    Iso.refl_inv, ModuleCat.hom_id, LinearMap.id_apply]
  exact ShortComplex.moduleCycleClass_naturality (K.sc j)
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) c j).map φ) x hx hy

end ModuleCat
