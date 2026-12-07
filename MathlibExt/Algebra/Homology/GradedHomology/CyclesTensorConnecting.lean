/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.GradedHomology.FlatKunnethZeroDifferential
public import MathlibExt.Algebra.Homology.GradedHomology.CyclesBoundarySequence
public import MathlibExt.Algebra.Homology.TensorDifferentialDownNat
public import MathlibExt.CategoryTheory.GradedObject.NatTensorShift

/-!
# Tensor cycle classes and the native boundary connecting map

Tensoring the canonical cycles-complex sequence by a flat-term complex
gives its actual native homology connecting map. The cycle representative
rule, the original tensor differential, and the existing tensorator
quotient equation identify this map with the tensor of the original
boundary connecting map, after the actual nonnegative degree shift.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v

namespace HomologicalComplex.GradedHomology.FlatKunneth

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ
local notation "H" => GradedHomology.homologyFunctor (V := MC)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

variable (K L : Ch)

/-- The actual tensor of the canonical cycles-complex sequence. -/
def cyclesTensorSequence : ShortComplex Ch := (cyclesComplexSequence K).map (tensorRight L)

/-- Flat second-factor terms earn short exactness of the actual tensor sequence. -/
theorem cyclesTensorSequence_shortExact (hL : ∀ n : ℕ, Module.Flat R (L.X n)) :
    (cyclesTensorSequence K L).ShortExact :=
  tensorRight_map_shortExact_of_flat_terms (cyclesComplexSequence K)
    (cyclesComplexSequence_shortExact K) L hL

private theorem tensor_cycle_component_map {P Q : Ch} (f : P ⟶ Q) {A : MC}
    (p q n : ℕ) (h : p + q = n) (a : A ⟶ P.X p) :
    (a ⊗ₘ L.iCycles q) ≫ ιTensorObj P L p q n h ≫ (f ⊗ₘ 𝟙 L).f n =
      ((a ≫ f.f p) ⊗ₘ L.iCycles q) ≫ ιTensorObj Q L p q n h := by
  have hi := HomologicalComplex.ι_mapBifunctorMap f (𝟙 L) (curriedTensor MC)
    (ComplexShape.down ℕ) p q n h
  simp only [HomologicalComplex.id_f] at hi
  change ιTensorObj P L p q n h ≫ (f ⊗ₘ 𝟙 L).f n =
    f.f p ▷ L.X q ≫ Q.X p ◁ 𝟙 (L.X q) ≫ ιTensorObj Q L p q n h at hi
  simp only [id_whiskerLeft, Category.id_comp] at hi
  simp only [Category.assoc]
  rw [hi, ← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom]
  simp only [Category.comp_id]

private theorem tensor_cycle_component_d (p q n : ℕ) (h : p + q = n) :
    (𝟙 (K.X (p + 1)) ⊗ₘ L.iCycles q) ≫
        ιTensorObj K L (p + 1) q (n + 1) (by omega) ≫ (K ⊗ L).d (n + 1) n =
      (K.d (p + 1) p ⊗ₘ L.iCycles q) ≫ ιTensorObj K L p q n h := by
  simp only [Category.assoc]
  rw [ιTensorObj_comp_d_down_nat K L (p + 1) q n (by omega),
    Preadditive.comp_add]
  simp only [dif_neg (Nat.succ_ne_zero p), Nat.add_sub_cancel_right]
  have hfirst : (𝟙 (K.X (p + 1)) ⊗ₘ L.iCycles q) ≫
      ((K.d (p + 1) p ⊗ₘ 𝟙 (L.X q)) ≫ ιTensorObj K L p q n h) =
        (K.d (p + 1) p ⊗ₘ L.iCycles q) ≫ ιTensorObj K L p q n h := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [hfirst]
  by_cases hq : q = 0
  · simp only [dif_pos hq, comp_zero, add_zero]
  · simp only [dif_neg hq]
    have hz : (𝟙 (K.X (p + 1)) ⊗ₘ L.iCycles q) ≫
        ((-1 : ℤ) ^ (p + 1)) •
          ((𝟙 (K.X (p + 1)) ⊗ₘ L.d q (q - 1)) ≫
            ιTensorObj K L (p + 1) (q - 1) n (by omega)) = 0 := by
      rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        ← Category.assoc, tensorHom_comp_tensorHom,
        L.iCycles_d, Category.id_comp]
      simp only [tensorHom_def, zero_whiskerLeft, comp_zero, smul_zero]
    rw [hz, add_zero]

private def incomingTermCycle (p : ℕ) : K.X (p + 1) ⟶
    (outgoingImageZeroComplex K).cycles (p + 1) :=
  (outgoingImageZeroComplex K).liftCycles (Abelian.factorThruImage (K.d (p + 1) p))
    p rfl (by exact comp_zero)

private def incomingCycleCycle (p : ℕ) : K.X (p + 1) ⟶ (cyclesZeroComplex K).cycles p :=
  (cyclesZeroComplex K).liftCycles (K.toCycles (p + 1) p)
    ((ComplexShape.down ℕ).next p) rfl (by exact comp_zero)

private theorem zeroDifferential_tensor_class (G : Ch) (hG : ZeroDifferential G)
    {A : MC} (p q n : ℕ) (h : p + q = n) (x : A ⟶ G.X p) :
    ((x ≫ (G.zeroDifferentialHomologyIso p hG).inv) ⊗ₘ L.homologyπ q) ≫
        GradedObject.Monoidal.ιTensorObj (H.obj G) (H.obj L) p q n h ≫
          GradedHomology.tensorator G L n =
      (G.liftCycles x ((ComplexShape.down ℕ).next p) rfl (by rw [hG]; exact comp_zero) ⊗ₘ
        𝟙 (L.cycles q)) ≫ GradedHomology.cyclesPair G L p q n h ≫ (G ⊗ L).homologyπ n := by
  let c := G.liftCycles x ((ComplexShape.down ℕ).next p) rfl
    (by rw [hG]; exact comp_zero)
  have hp : c ≫ G.homologyπ p = x ≫ (G.zeroDifferentialHomologyIso p hG).inv :=
    ZeroDifferential.liftCycles_homologyIso_inv hG rfl x _
  have ht : (c ⊗ₘ 𝟙 (L.cycles q)) ≫ (G.homologyπ p ⊗ₘ L.homologyπ q) =
      ((c ≫ G.homologyπ p) ⊗ₘ L.homologyπ q) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  rw [← hp, ← ht]
  simp only [Category.assoc]
  rw [GradedHomology.quotient_tensorator]

private theorem cyclesTensor_δ_cycleClass (hL : ∀ n : ℕ, Module.Flat R (L.X n))
    (p q n : ℕ) (h : p + q = n) :
    (incomingTermCycle K p ⊗ₘ 𝟙 (L.cycles q)) ≫
        GradedHomology.cyclesPair (outgoingImageZeroComplex K) L (p + 1) q (n + 1)
          (by omega) ≫ (outgoingImageZeroComplex K ⊗ L).homologyπ (n + 1) ≫
            (cyclesTensorSequence_shortExact K L hL).δ (n + 1) n rfl =
      (incomingCycleCycle K p ⊗ₘ 𝟙 (L.cycles q)) ≫
        GradedHomology.cyclesPair (cyclesZeroComplex K) L p q n h ≫
          (cyclesZeroComplex K ⊗ L).homologyπ n := by
  let O := outgoingImageZeroComplex K
  let Z := cyclesZeroComplex K
  let c₃ := (incomingTermCycle K p ⊗ₘ 𝟙 (L.cycles q)) ≫
    GradedHomology.cyclesPair O L (p + 1) q (n + 1) (by omega)
  let c₁ := (incomingCycleCycle K p ⊗ₘ 𝟙 (L.cycles q)) ≫
    GradedHomology.cyclesPair Z L p q n h
  let x₃ := c₃ ≫ (O ⊗ L).iCycles (n + 1)
  let x₁ := c₁ ≫ (Z ⊗ L).iCycles n
  let x₂ := (𝟙 (K.X (p + 1)) ⊗ₘ L.iCycles q) ≫
    ιTensorObj K L (p + 1) q (n + 1) (by omega)
  have hcO : incomingTermCycle K p ≫ O.iCycles (p + 1) =
      Abelian.factorThruImage (K.d (p + 1) p) := by
    rw [incomingTermCycle, HomologicalComplex.liftCycles_i]
  have hcZ : incomingCycleCycle K p ≫ Z.iCycles p = K.toCycles (p + 1) p := by
    rw [incomingCycleCycle, HomologicalComplex.liftCycles_i]
  have hx₃ : x₃ ≫ (O ⊗ L).d (n + 1) n = 0 := by
    dsimp only [x₃]
    rw [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  have hcomp₃ : x₃ = (Abelian.factorThruImage (K.d (p + 1) p) ⊗ₘ L.iCycles q) ≫
      ιTensorObj O L (p + 1) q (n + 1) (by omega) := by
    dsimp only [x₃, c₃]
    rw [Category.assoc, GradedHomology.cyclesPair_i,
      ← Category.assoc, tensorHom_comp_tensorHom, hcO, Category.id_comp]
  have hcomp₁ : x₁ = (K.toCycles (p + 1) p ⊗ₘ L.iCycles q) ≫
      ιTensorObj Z L p q n h := by
    dsimp only [x₁, c₁]
    rw [Category.assoc, GradedHomology.cyclesPair_i,
      ← Category.assoc, tensorHom_comp_tensorHom, hcZ, Category.id_comp]
  have hx₂ : x₂ ≫ (cyclesTensorSequence K L).g.f (n + 1) = x₃ := by
    rw [hcomp₃]
    change (𝟙 (K.X (p + 1)) ⊗ₘ L.iCycles q) ≫
        ιTensorObj K L (p + 1) q (n + 1) (by omega) ≫
          ((cyclesComplexSequence K).g ⊗ₘ 𝟙 L).f (n + 1) = _
    rw [tensor_cycle_component_map L, Category.id_comp]
  have hx₁ : x₁ ≫ (cyclesTensorSequence K L).f.f n = x₂ ≫ (K ⊗ L).d (n + 1) n := by
    rw [hcomp₁]
    change (K.toCycles (p + 1) p ⊗ₘ L.iCycles q) ≫ ιTensorObj Z L p q n h ≫
        ((cyclesComplexSequence K).f ⊗ₘ 𝟙 L).f n = _
    rw [tensor_cycle_component_map L, HomologicalComplex.toCycles_i]
    dsimp only [x₂]
    rw [tensor_cycle_component_d K L p q n h]
  have hx₁cycle : x₁ ≫ (Z ⊗ L).d n ((ComplexShape.down ℕ).next n) = 0 := by
    dsimp only [x₁]
    rw [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  have h₃lift : (O ⊗ L).liftCycles x₃ n rfl hx₃ = c₃ := by
    apply (cancel_mono ((O ⊗ L).iCycles (n + 1))).mp
    rw [HomologicalComplex.liftCycles_i]
    rfl
  have h₁lift : (Z ⊗ L).liftCycles x₁ ((ComplexShape.down ℕ).next n) rfl hx₁cycle = c₁ := by
    apply (cancel_mono ((Z ⊗ L).iCycles n)).mp
    rw [HomologicalComplex.liftCycles_i]
    rfl
  have hδ := (cyclesTensorSequence_shortExact K L hL).δ_eq (n + 1) n rfl x₃ hx₃
    x₂ hx₂ x₁ hx₁ ((ComplexShape.down ℕ).next n) rfl
  rw [h₃lift, h₁lift] at hδ
  simpa only [c₃, c₁, Category.assoc] using hδ

/-- The actual tensor-sequence connecting map commutes with the existing tensorator and degree shift. -/
theorem tensorator_cyclesTensor_δ (hL : ∀ n : ℕ, Module.Flat R (L.X n)) (n : ℕ) :
    GradedObject.tensorNatSucc (H.obj (outgoingImageZeroComplex K)) (H.obj L) n ≫
        GradedHomology.tensorator (outgoingImageZeroComplex K) L (n + 1) ≫
          (cyclesTensorSequence_shortExact K L hL).δ (n + 1) n rfl =
      ((cyclesBoundaryGradedSequence K).f ⊗ₘ 𝟙 (H.obj L)) n ≫
        GradedHomology.tensorator (cyclesZeroComplex K) L n := by
  apply GradedObject.Monoidal.tensorObj_ext
  intro p q h
  simp only [GradedObject.tensorNatSucc, Category.assoc,
    GradedObject.Monoidal.ι_tensorObjDesc_assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
    Pi.id_apply]
  let O := outgoingImageZeroComplex K
  let Z := cyclesZeroComplex K
  let eO := O.zeroDifferentialHomologyIso (p + 1) (fun _ _ => rfl)
  let eZ := Z.zeroDifferentialHomologyIso p (fun _ _ => rfl)
  let a := Abelian.factorThruImage (K.d (p + 1) p)
  have haδ : a ≫ eO.inv ≫ (cyclesComplexSequence_shortExact K).δ (p + 1) p rfl =
      K.toCycles (p + 1) p ≫ eZ.inv := by
    apply (cancel_mono eZ.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [cyclesComplexSequence_δ_homologyIso K p, factorThruImage_boundaryCyclesMap]
  let t := ((a ≫ eO.inv) ⊗ₘ L.homologyπ q)
  letI : Epi (a ≫ eO.inv) := inferInstance
  letI : Epi t := GradedHomology.tensor_epi _ _
  apply (cancel_epi t).mp
  change t ≫ GradedObject.Monoidal.ιTensorObj (H.obj O) (H.obj L)
      (p + 1) q (n + 1) (by omega) ≫ GradedHomology.tensorator O L (n + 1) ≫
        (cyclesTensorSequence_shortExact K L hL).δ (n + 1) n rfl =
    t ≫ ((cyclesComplexSequence_shortExact K).δ (p + 1) p rfl ⊗ₘ 𝟙 (L.homology q)) ≫
      GradedObject.Monoidal.ιTensorObj (H.obj Z) (H.obj L) p q n h ≫
        GradedHomology.tensorator Z L n
  have htδ : t ≫ ((cyclesComplexSequence_shortExact K).δ (p + 1) p rfl ⊗ₘ
      𝟙 (L.homology q)) = ((K.toCycles (p + 1) p ≫ eZ.inv) ⊗ₘ L.homologyπ q) := by
    dsimp only [t]
    rw [tensorHom_comp_tensorHom, Category.comp_id]
    simp only [Category.assoc]
    rw [haδ]
  have hrhs : t ≫ ((cyclesComplexSequence_shortExact K).δ (p + 1) p rfl ⊗ₘ
        𝟙 (L.homology q)) ≫
        GradedObject.Monoidal.ιTensorObj (H.obj Z) (H.obj L) p q n h ≫
          GradedHomology.tensorator Z L n =
      (incomingCycleCycle K p ⊗ₘ 𝟙 (L.cycles q)) ≫
        GradedHomology.cyclesPair Z L p q n h ≫ (Z ⊗ L).homologyπ n := by
    have h' := congrArg (fun f => f ≫
      GradedObject.Monoidal.ιTensorObj (H.obj Z) (H.obj L) p q n h ≫
        GradedHomology.tensorator Z L n) htδ
    simp only [Category.assoc] at h'
    rw [h']
    exact zeroDifferential_tensor_class L Z (fun _ _ => rfl) p q n h
      (K.toCycles (p + 1) p)
  calc
    _ = (incomingTermCycle K p ⊗ₘ 𝟙 (L.cycles q)) ≫
        GradedHomology.cyclesPair O L (p + 1) q (n + 1) (by omega) ≫
          (O ⊗ L).homologyπ (n + 1) ≫
            (cyclesTensorSequence_shortExact K L hL).δ (n + 1) n rfl :=
      zeroDifferential_tensor_class_assoc L O (fun _ _ => rfl) (p + 1) q (n + 1)
        (by omega) a _
    _ = (incomingCycleCycle K p ⊗ₘ 𝟙 (L.cycles q)) ≫
        GradedHomology.cyclesPair Z L p q n h ≫ (Z ⊗ L).homologyπ n :=
      cyclesTensor_δ_cycleClass K L hL p q n h
    _ = _ := hrhs.symm

end HomologicalComplex.GradedHomology.FlatKunneth
