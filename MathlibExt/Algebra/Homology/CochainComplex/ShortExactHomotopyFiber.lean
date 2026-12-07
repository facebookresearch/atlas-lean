/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Tactic

/-!
# The kernel model of a native cochain homotopy fibre

For a short exact sequence, the first complex maps to the shifted cone of
the second map. The construction uses the native cone rotation and the
native short-exact cone comparison. The first projection is the original
inclusion and the second projection is zero. Its quasi-isomorphism is earned
from the same short exact sequence, and strict sequence maps preserve it.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex

universe u v

namespace CochainComplex.ShortExactHomotopyFiber

variable {C : Type u} [Category.{v} C] [Abelian C]
local notation "CC" => CochainComplex C ℤ
local notation "Sh" => CochainComplex.shiftFunctor C (-1)

/-- The native shifted cone of an actual second map. -/
def fibre {K L : CC} (g : K ⟶ L) : CC :=
  Sh.obj (mappingCone g)

private theorem coneMap_first {F G F' G' : CC}
    (f : F ⟶ G) (g : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G')
    (h : f ≫ b = a ≫ g) (i j : ℤ) (hij : i + 1 = j) :
    (mappingCone.map f g a b h).f i ≫ (mappingCone.fst g).1.v i j hij =
      (mappingCone.fst f).1.v i j hij ≫ a.f j := by
  simp [mappingCone.map, mappingCone.desc_f _ _ _ _ i j hij, Category.assoc,
    Cochain.comp_v]

private theorem coneMap_second {F G F' G' : CC}
    (f : F ⟶ G) (g : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G')
    (h : f ≫ b = a ≫ g) (i : ℤ) :
    (mappingCone.map f g a b h).f i ≫ (mappingCone.snd g).v i i (add_zero i) =
      (mappingCone.snd f).v i i (add_zero i) ≫ b.f i := by
  simp [mappingCone.map, mappingCone.desc_f _ _ _ _ i (i + 1) rfl,
    Category.assoc, Cochain.comp_v]

/-- A native cone map is a quasi-isomorphism when its two original maps are.
The native distinguished-triangle comparison supplies the cone component. -/
private theorem coneMap_quasiIso {F G F' G' : CC}
    (f : F ⟶ G) (g : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G')
    (h : f ≫ b = a ≫ g) [QuasiIso a] [QuasiIso b] :
    QuasiIso (mappingCone.map f g a b h) := by
  letI := HasDerivedCategory.standard C
  let Q := DerivedCategory.Q (C := C)
  let φ := Q.mapTriangle.map (mappingCone.triangleMap f g a b h)
  have hF : Q.mapTriangle.obj (mappingCone.triangle f) ∈ distTriang (DerivedCategory C) :=
    (DerivedCategory.mem_distTriang_iff _).2 ⟨F, G, f, ⟨Iso.refl _⟩⟩
  have hG : Q.mapTriangle.obj (mappingCone.triangle g) ∈ distTriang (DerivedCategory C) :=
    (DerivedCategory.mem_distTriang_iff _).2 ⟨F', G', g, ⟨Iso.refl _⟩⟩
  have h₁ : IsIso φ.hom₁ := by
    change IsIso (Q.map a)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso a).2 inferInstance
  have h₂ : IsIso φ.hom₂ := by
    change IsIso (Q.map b)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso b).2 inferInstance
  have h₃ : IsIso φ.hom₃ := isIso₃_of_isIso₁₂ φ hF hG h₁ h₂
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _).1 h₃

variable (S : ShortComplex CC)

/-- The actual cone map induced by the native short-exact descent. -/
def descentConeMap : mappingCone (mappingCone.inr S.f) ⟶ mappingCone S.g :=
  mappingCone.map (mappingCone.inr S.f) S.g (𝟙 S.X₂)
    (mappingCone.descShortComplex S)
    (by rw [mappingCone.inr_descShortComplex, Category.id_comp])

/-- Native rotation followed by descent, with its sign chosen so that the
first projection is the original inclusion. -/
def suspendedComparison : S.X₁⟦(1 : ℤ)⟧ ⟶ mappingCone S.g :=
  -(mappingCone.rotateHomotopyEquiv S.f).hom ≫ descentConeMap S

/-- The first complex maps to the actual homotopy fibre of the second map. -/
def comparison : S.X₁ ⟶ fibre S.g :=
  (CategoryTheory.shiftFunctorCompIsoId CC (1 : ℤ) (-1) (by omega)).inv.app S.X₁ ≫
    Sh.map (suspendedComparison S)

/-- The native first projection of the homotopy fibre. -/
def first (n : ℤ) : (fibre S.g).X n ⟶ S.X₂.X n :=
  (mappingCone.fst S.g).1.v (n - 1) n (by omega)

/-- The native second projection retains the preceding degree. -/
def second (n : ℤ) : (fibre S.g).X n ⟶ S.X₃.X (n - 1) :=
  (mappingCone.snd S.g).v (n - 1) (n - 1) (add_zero _)

private theorem suspendedComparison_first (n : ℤ) :
    (suspendedComparison S).f n ≫ (mappingCone.fst S.g).1.v n (n + 1) rfl =
      S.f.f (n + 1) := by
  simp only [suspendedComparison, HomologicalComplex.comp_f,
    HomologicalComplex.neg_f, Category.assoc]
  rw [coneMap_first]
  simp only [descentConeMap, HomologicalComplex.id_f, Category.comp_id,
    mappingCone.rotateHomotopyEquiv, mappingCone.lift_f_fst_v,
    Cocycle.coe_neg, Cocycle.leftShift_coe, Cocycle.ofHom_coe, Cochain.neg_v,
    Preadditive.neg_comp, neg_neg]
  simp [Cochain.leftShift_v]

private theorem suspendedComparison_second (n : ℤ) :
    (suspendedComparison S).f n ≫
      (mappingCone.snd S.g).v n n (add_zero _) = 0 := by
  simp only [suspendedComparison, HomologicalComplex.comp_f,
    HomologicalComplex.neg_f, Category.assoc]
  rw [coneMap_second]
  simp only [descentConeMap, mappingCone.rotateHomotopyEquiv,
    mappingCone.lift_f_snd_v, Cochain.neg_v, Preadditive.neg_comp]
  simp [Cochain.leftShift_v, mappingCone.inl_v_descShortComplex_f]

/-- The actual comparison retains the original inclusion in every degree. -/
@[reassoc (attr := simp)]
theorem comparison_first (n : ℤ) :
    (comparison S).f n ≫ first S n = S.f.f n := by
  simp only [comparison, HomologicalComplex.comp_f, first,
    CochainComplex.shiftFunctor_map_f', Category.assoc]
  have h := suspendedComparison_first S (n - 1)
  simpa [CategoryTheory.shiftFunctorCompIsoId, Iso.trans_inv,
    CochainComplex.shiftFunctorAdd'_hom_app_f', CochainComplex.shiftFunctorZero_inv_app_f,
    HomologicalComplex.XIsoOfEq_rfl] using h

/-- The same actual comparison has zero second coordinate. -/
@[reassoc (attr := simp)]
theorem comparison_second (n : ℤ) :
    (comparison S).f n ≫ second S n = 0 := by
  simp only [comparison, HomologicalComplex.comp_f, second,
    CochainComplex.shiftFunctor_map_f', Category.assoc]
  rw [suspendedComparison_second, comp_zero]

/-- The comparison is a quasi-isomorphism from the actual short exact input. -/
theorem comparison_quasiIso (hS : S.ShortExact) : QuasiIso (comparison S) := by
  letI := HasDerivedCategory.standard C
  letI : QuasiIso (mappingCone.descShortComplex S) :=
    mappingCone.quasiIso_descShortComplex hS
  letI : QuasiIso (descentConeMap S) := coneMap_quasiIso _ _ _ _ _
  let e := mappingCone.rotateHomotopyEquiv S.f
  letI : QuasiIso (-e.hom) := by
    apply (DerivedCategory.isIso_Q_map_iff_quasiIso _).1
    rw [Functor.map_neg]
    letI : IsIso ((DerivedCategory.Q (C := C)).map e.hom) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso e.hom).2 inferInstance
    infer_instance
  letI : QuasiIso (suspendedComparison S) := inferInstance
  change QuasiIso (_ ≫ Sh.map (suspendedComparison S))
  infer_instance

variable {S} {T : ShortComplex CC} (φ : S ⟶ T)

/-- The actual fibre map of a strict short-complex morphism. -/
def map : fibre S.g ⟶ fibre T.g :=
  Sh.map (mappingCone.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm)

/-- The actual fibre map preserves the first original sequence component. -/
@[reassoc]
theorem map_first (n : ℤ) :
    (map φ).f n ≫ first T n = first S n ≫ φ.τ₂.f n := by
  simp only [map, first, CochainComplex.shiftFunctor_map_f']
  exact coneMap_first _ _ _ _ _ (n - 1) n (by omega)

/-- Its second component is the third sequence map in the preceding degree. -/
@[reassoc]
theorem map_second (n : ℤ) :
    (map φ).f n ≫ second T n = second S n ≫ φ.τ₃.f (n - 1) := by
  simp only [map, second, CochainComplex.shiftFunctor_map_f']
  exact coneMap_second _ _ _ _ _ (n - 1)

/-- Strict sequence maps preserve the actual comparison in the first leg. -/
@[reassoc]
theorem comparison_naturality :
    comparison S ≫ map φ = φ.τ₁ ≫ comparison T := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (mappingCone.ext_to_iff T.g (n - 1) n (by omega) _ _).2
  constructor
  · change (comparison S).f n ≫ (map φ).f n ≫ first T n =
      φ.τ₁.f n ≫ (comparison T).f n ≫ first T n
    rw [Category.assoc, map_first, ← Category.assoc, comparison_first,
      Category.assoc, comparison_first]
    exact congrArg (fun g => g.f n) φ.comm₁₂.symm
  · change (comparison S).f n ≫ (map φ).f n ≫ second T n =
      φ.τ₁.f n ≫ (comparison T).f n ≫ second T n
    rw [Category.assoc, map_second, ← Category.assoc, comparison_second,
      zero_comp, Category.assoc, comparison_second, comp_zero]

end CochainComplex.ShortExactHomotopyFiber
