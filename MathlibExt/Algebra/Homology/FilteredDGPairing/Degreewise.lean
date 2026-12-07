/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public meta import Lean.Elab.Tactic.Omega

/-!
# Integer differential-graded pairings and tensor cochain maps

A degreewise pairing of cochain complexes is a family
`Kⁿ ⊗ Lᵐ ⟶ Mⁿ⁺ᵐ` satisfying the cochain Leibniz law. The right differential
has coefficient `(-1)ⁿ`, including negative degrees. If the tensor complex
exists, its supplied diagonal coproducts assemble this family into a
cochain map. Restriction to each tensor summand recovers the given pairing.

This assembly and restriction are inverse. They commute with compatible
maps of the three complexes and introduce no additional coproduct or
exactness assumption.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace HomologicalComplex.DGCochainPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- The Leibniz equation has coefficient one on the left differential
and the integral sign `(-1)ⁿ` on the right differential. -/
structure Degreewise (K L M : CochainComplex C ℤ) where
  pair : ∀ n m : ℤ, K.X n ⊗ L.X m ⟶ M.X (n + m)
  leibniz : ∀ n m : ℤ,
    pair n m ≫ M.d (n + m) (n + m + 1) =
      (K.d n (n + 1) ⊗ₘ 𝟙 (L.X m)) ≫ pair (n + 1) m ≫
        (M.XIsoOfEq (show (n + 1) + m = n + m + 1 by omega)).hom +
      (n.negOnePow : ℤ) •
        ((𝟙 (K.X n) ⊗ₘ L.d m (m + 1)) ≫ pair n (m + 1) ≫
          (M.XIsoOfEq (show n + (m + 1) = n + m + 1 by omega)).hom)

namespace Degreewise

variable {K L M : CochainComplex C ℤ} (P : Degreewise K L M)

/-- Equality of the degreewise maps determines the DG pairing; its law is a proposition. -/
@[ext]
theorem ext {P Q : Degreewise K L M}
    (h : ∀ n m, P.pair n m = Q.pair n m) : P = Q := by
  cases P with
  | mk pair hP =>
    cases Q with
    | mk pair' hQ =>
      have hp : pair = pair' := funext fun n => funext fun m => h n m
      cases hp
      rfl

/-- Transport the given degreewise pairing to a specified sum degree. -/
def pairAt (n m k : ℤ) (h : n + m = k) : K.X n ⊗ L.X m ⟶ M.X k :=
  P.pair n m ≫ (M.XIsoOfEq h).hom

@[simp]
theorem pairAt_sum (n m : ℤ) : P.pairAt n m (n + m) rfl = P.pair n m := by
  simp only [pairAt, HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom,
    Category.comp_id]

/-- Degree transport preserves the literal two differential terms and their sign. -/
theorem pairAt_leibniz (n m k : ℤ) (h : n + m = k) :
    P.pairAt n m k h ≫ M.d k (k + 1) =
      (K.d n (n + 1) ⊗ₘ 𝟙 (L.X m)) ≫
        P.pairAt (n + 1) m (k + 1) (by omega) +
      (n.negOnePow : ℤ) •
        ((𝟙 (K.X n) ⊗ₘ L.d m (m + 1)) ≫
          P.pairAt n (m + 1) (k + 1) (by omega)) := by
  subst k
  simpa only [pairAt, HomologicalComplex.XIsoOfEq, eqToIso_refl,
    Iso.refl_hom, Category.comp_id, Category.assoc] using P.leibniz n m

section TensorAssembly

variable [K.HasTensor L]

/-- The native tensor differential on a diagonal summand has its cochain Koszul sign. -/
theorem tensorSummand_d (n m k : ℤ) (h : n + m = k) :
    HomologicalComplex.ιTensorObj K L n m k h ≫
        (HomologicalComplex.tensorObj K L).d k (k + 1) =
      (K.d n (n + 1) ⊗ₘ 𝟙 (L.X m)) ≫
        HomologicalComplex.ιTensorObj K L (n + 1) m (k + 1) (by omega) +
      (n.negOnePow : ℤ) •
        ((𝟙 (K.X n) ⊗ₘ L.d m (m + 1)) ≫
          HomologicalComplex.ιTensorObj K L n (m + 1) (k + 1) (by omega)) := by
  dsimp only [HomologicalComplex.ιTensorObj, HomologicalComplex.tensorObj]
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
  rw [HomologicalComplex.mapBifunctor.d₁_eq K L (curriedTensor C) (ComplexShape.up ℤ)
    (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) m (k + 1) (by
      change (n + 1) + m = k + 1
      omega)]
  rw [HomologicalComplex.mapBifunctor.d₂_eq K L (curriedTensor C) (ComplexShape.up ℤ)
    n (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl) (k + 1) (by
      change n + (m + 1) = k + 1
      omega)]
  have hε₁ : TotalComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (n, m) = 1 := rfl
  have hε₂ : TotalComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (n, m) = n.negOnePow := rfl
  simp only [ComplexShape.ε₁, ComplexShape.ε₂, hε₁, hε₂, Units.val_one,
    one_smul, Units.smul_def, curriedTensor_map_app, curriedTensor_obj_map,
    tensorHom_id, id_tensorHom]

/-- Assemble one output component using the supplied tensor diagonal coproduct. -/
def component (k : ℤ) : (HomologicalComplex.tensorObj K L).X k ⟶ M.X k :=
  HomologicalComplex.mapBifunctorDesc
    (fun n m h => P.pairAt n m k (by exact h))

@[reassoc (attr := simp)]
theorem ι_component (n m k : ℤ) (h : n + m = k) :
    HomologicalComplex.ιTensorObj K L n m k h ≫ P.component k =
      P.pairAt n m k h :=
  HomologicalComplex.ι_mapBifunctorDesc _ n m h

/-- The original DG pairing gives a cochain map by its differential law. -/
def toTensorMap : HomologicalComplex.tensorObj K L ⟶ M where
  f := P.component
  comm' k k' hkk' := by
    change k + 1 = k' at hkk'
    subst k'
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro n m h
    have hL : HomologicalComplex.ιTensorObj K L n m k h ≫
        (P.component k ≫ M.d k (k + 1)) =
        P.pairAt n m k h ≫ M.d k (k + 1) := by
      rw [← Category.assoc, P.ι_component]
    have hR : HomologicalComplex.ιTensorObj K L n m k h ≫
        ((HomologicalComplex.tensorObj K L).d k (k + 1) ≫ P.component (k + 1)) =
        (K.d n (n + 1) ⊗ₘ 𝟙 (L.X m)) ≫
          P.pairAt (n + 1) m (k + 1) (by omega) +
        (n.negOnePow : ℤ) •
          ((𝟙 (K.X n) ⊗ₘ L.d m (m + 1)) ≫
            P.pairAt n (m + 1) (k + 1) (by omega)) := by
      rw [← Category.assoc,
        Degreewise.tensorSummand_d (K := K) (L := L) n m k h,
        Preadditive.add_comp, Preadditive.zsmul_comp]
      simp only [Category.assoc, P.ι_component]
    exact hL.trans ((P.pairAt_leibniz n m k h).trans hR.symm)

@[reassoc (attr := simp)]
theorem ι_toTensorMap_f (n m k : ℤ) (h : n + m = k) :
    HomologicalComplex.ιTensorObj K L n m k h ≫ P.toTensorMap.f k =
      P.pairAt n m k h :=
  P.ι_component n m k h

/-- Restriction to the native tensor summand recovers the original degreewise map. -/
@[reassoc]
theorem toTensorMap_pair (n m : ℤ) :
    HomologicalComplex.ιTensorObj K L n m (n + m) rfl ≫ P.toTensorMap.f (n + m) =
      P.pair n m := by
  rw [P.ι_toTensorMap_f, P.pairAt_sum]

end TensorAssembly
end Degreewise

section Restriction

variable {K L M : CochainComplex C ℤ} [K.HasTensor L]

/-- A specified output-degree transport retains the same tensor-summand map. -/
@[reassoc]
theorem ι_tensorMap_f_transport
    (μ : HomologicalComplex.tensorObj K L ⟶ M)
    (n m k : ℤ) (h : n + m = k) :
    HomologicalComplex.ιTensorObj K L n m k h ≫ μ.f k =
      (HomologicalComplex.ιTensorObj K L n m (n + m) rfl ≫ μ.f (n + m)) ≫
        (M.XIsoOfEq h).hom := by
  subst k
  simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom,
    Category.comp_id]

/-- A cochain map restricts to a degreewise DG pairing, with the sign derived from its tensor differential. -/
def ofTensorMap (μ : HomologicalComplex.tensorObj K L ⟶ M) : Degreewise K L M where
  pair n m := HomologicalComplex.ιTensorObj K L n m (n + m) rfl ≫ μ.f (n + m)
  leibniz n m := by
    rw [Category.assoc, μ.comm (n + m) (n + m + 1), ← Category.assoc,
      Degreewise.tensorSummand_d (K := K) (L := L) n m (n + m) rfl,
      Preadditive.add_comp, Preadditive.zsmul_comp]
    simp only [Category.assoc, ι_tensorMap_f_transport]

end Restriction

section TensorMorphisms

variable {K L M K' L' M' : CochainComplex C ℤ}
  [K.HasTensor L] [K'.HasTensor L']

/-- The tensor map on one diagonal summand is the tensor of the two component maps. -/
@[reassoc (attr := simp)]
theorem ι_tensorHom_f (f : K ⟶ K') (g : L ⟶ L')
    (n m k : ℤ) (hnm : n + m = k) :
    HomologicalComplex.ιTensorObj K L n m k hnm ≫
        (HomologicalComplex.tensorHom f g).f k =
      (f.f n ⊗ₘ g.f m) ≫ HomologicalComplex.ιTensorObj K' L' n m k hnm := by
  simpa only [HomologicalComplex.ιTensorObj, HomologicalComplex.tensorHom,
    curriedTensor_map_app, curriedTensor_obj_map, tensorHom_def, Category.assoc] using
      HomologicalComplex.ι_mapBifunctorMap f g (curriedTensor C)
        (ComplexShape.up ℤ) n m k hnm

/-- The tensor cochain maps compose through the same diagonal coproduct inclusions. -/
theorem tensorHom_comp {K'' L'' : CochainComplex C ℤ} [K''.HasTensor L'']
    (f : K ⟶ K') (g : L ⟶ L') (f' : K' ⟶ K'') (g' : L' ⟶ L'') :
    HomologicalComplex.tensorHom (f ≫ f') (g ≫ g') =
      HomologicalComplex.tensorHom f g ≫ HomologicalComplex.tensorHom f' g' := by
  apply HomologicalComplex.hom_ext
  intro k
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro n m hnm
  simp only [HomologicalComplex.comp_f, ι_tensorHom_f, ι_tensorHom_f_assoc]
  rw [tensorHom_comp_tensorHom_assoc]

/-- Assembly followed by restriction recovers every original degreewise map. -/
@[simp]
theorem ofTensorMap_toTensorMap (P : Degreewise K L M) :
    ofTensorMap P.toTensorMap = P := by
  apply Degreewise.ext
  intro n m
  exact P.toTensorMap_pair n m

/-- Restriction followed by assembly recovers the supplied tensor cochain map. -/
@[simp]
theorem toTensorMap_ofTensorMap (μ : HomologicalComplex.tensorObj K L ⟶ M) :
    (ofTensorMap μ).toTensorMap = μ := by
  apply HomologicalComplex.hom_ext
  intro k
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro n m hnm
  rw [(ofTensorMap μ).ι_toTensorMap_f]
  exact (ι_tensorMap_f_transport μ n m k hnm).symm

/-- DG pairings and maps out of the tensor cochain complex have the same data. -/
def tensorMapEquiv : Degreewise K L M ≃ (HomologicalComplex.tensorObj K L ⟶ M) where
  toFun := Degreewise.toTensorMap
  invFun := ofTensorMap
  left_inv := ofTensorMap_toTensorMap
  right_inv := toTensorMap_ofTensorMap

end TensorMorphisms

namespace Degreewise

variable {K L M K' L' M' : CochainComplex C ℤ}
  (P : Degreewise K L M) (Q : Degreewise K' L' M')

/-- Compatibility is imposed on the original coefficient maps, before any page descent. -/
def Compatible (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M') : Prop :=
  ∀ n m, (f.f n ⊗ₘ g.f m) ≫ Q.pair n m = P.pair n m ≫ h.f (n + m)

variable {P Q}

/-- The same coefficient square holds at any specified sum degree. -/
@[reassoc]
theorem Compatible.pairAt {f : K ⟶ K'} {g : L ⟶ L'} {h : M ⟶ M'}
    (hP : P.Compatible Q f g h) (n m k : ℤ) (hnm : n + m = k) :
    (f.f n ⊗ₘ g.f m) ≫ Q.pairAt n m k hnm =
      P.pairAt n m k hnm ≫ h.f k := by
  subst k
  simpa only [pairAt_sum] using hP n m

section TensorMaps

variable [K.HasTensor L] [K'.HasTensor L']

/-- Degreewise coefficient compatibility gives the literal tensor-cochain-map square. -/
theorem Compatible.tensorMap {f : K ⟶ K'} {g : L ⟶ L'} {h : M ⟶ M'}
    (hP : P.Compatible Q f g h) :
    HomologicalComplex.tensorHom f g ≫ Q.toTensorMap = P.toTensorMap ≫ h := by
  apply HomologicalComplex.hom_ext
  intro k
  dsimp only [HomologicalComplex.comp_f]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro n m hnm
  rw [← Category.assoc, ι_tensorHom_f, Category.assoc,
    Q.ι_toTensorMap_f, P.ι_toTensorMap_f_assoc]
  exact hP.pairAt n m k hnm

/-- The cochain square also implies the original degreewise coefficient square. -/
theorem compatible_of_tensorMap {f : K ⟶ K'} {g : L ⟶ L'} {h : M ⟶ M'}
    (hP : HomologicalComplex.tensorHom f g ≫ Q.toTensorMap = P.toTensorMap ≫ h) :
    P.Compatible Q f g h := by
  intro n m
  have hc := HomologicalComplex.congr_hom hP (n + m)
  have hs := congrArg (fun t =>
    HomologicalComplex.ιTensorObj K L n m (n + m) rfl ≫ t) hc
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ← Category.assoc, ι_tensorHom_f, Category.assoc, Q.ι_toTensorMap_f,
    P.ι_toTensorMap_f_assoc, pairAt_sum, pairAt_sum] at hs
  exact hs

/-- No extra compatibility certificate is introduced by passing to tensor cochain maps. -/
theorem compatible_iff_tensorMap (P : Degreewise K L M) (Q : Degreewise K' L' M')
    (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M') :
    P.Compatible Q f g h ↔
      HomologicalComplex.tensorHom f g ≫ Q.toTensorMap = P.toTensorMap ≫ h :=
  ⟨fun hP => hP.tensorMap, fun hP => compatible_of_tensorMap hP⟩

end TensorMaps

/-- Identity coefficient maps preserve the original pairing. -/
theorem compatible_id (P : Degreewise K L M) : P.Compatible P (𝟙 K) (𝟙 L) (𝟙 M) := by
  intro n m
  simp only [HomologicalComplex.id_f, tensorHom_id, id_whiskerRight,
    Category.id_comp, Category.comp_id]

/-- Successive coefficient squares compose before tensor or homology descent. -/
theorem Compatible.comp {K'' L'' M'' : CochainComplex C ℤ}
    {S : Degreewise K'' L'' M''}
    {f : K ⟶ K'} {g : L ⟶ L'} {h : M ⟶ M'}
    {f' : K' ⟶ K''} {g' : L' ⟶ L''} {h' : M' ⟶ M''}
    (hPQ : P.Compatible Q f g h) (hQS : Q.Compatible S f' g' h') :
    P.Compatible S (f ≫ f') (g ≫ g') (h ≫ h') := by
  intro n m
  dsimp only [HomologicalComplex.comp_f]
  rw [← tensorHom_comp_tensorHom, Category.assoc, hQS n m,
    ← Category.assoc, hPQ n m, Category.assoc]

end Degreewise
end HomologicalComplex.DGCochainPairing
