/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexPairing.Raw

/-!
# Tensor products on interval quotient components

The raw interval products descend through the two quotient cokernels to maps
on cochain components. Tensor preservation of these cokernels gives the projection
formula, naturality and the signed Leibniz law.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]


private lemma tensorChainMap_leibniz
    {K L M : CochainComplex C ℤ} [K.HasTensor L]
    (P : HomologicalComplex.tensorObj K L ⟶ M)
    (n m k : ℤ) (hnm : n + m = k) :
    (HomologicalComplex.ιTensorObj K L n m k hnm ≫ P.f k) ≫ M.d k (k + 1) =
      (K.d n (n + 1) ⊗ₘ 𝟙 (L.X m)) ≫
          (HomologicalComplex.ιTensorObj K L (n + 1) m (k + 1) (by omega) ≫ P.f (k + 1)) +
        (n.negOnePow : ℤ) •
          ((𝟙 (K.X n) ⊗ₘ L.d m (m + 1)) ≫
            (HomologicalComplex.ιTensorObj K L n (m + 1) (k + 1) (by omega) ≫ P.f (k + 1))) := by
  have hd : HomologicalComplex.ιTensorObj K L n m k hnm ≫
      (HomologicalComplex.tensorObj K L).d k (k + 1) =
    (K.d n (n + 1) ⊗ₘ 𝟙 (L.X m)) ≫
        HomologicalComplex.ιTensorObj K L (n + 1) m (k + 1) (by omega) +
      (n.negOnePow : ℤ) •
        ((𝟙 (K.X n) ⊗ₘ L.d m (m + 1)) ≫
          HomologicalComplex.ιTensorObj K L n (m + 1) (k + 1) (by omega)) := by
    dsimp only [HomologicalComplex.ιTensorObj, HomologicalComplex.tensorObj]
    rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁,
      HomologicalComplex.mapBifunctor.ι_D₂]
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
  calc
    _ = HomologicalComplex.ιTensorObj K L n m k hnm ≫ (P.f k ≫ M.d k (k + 1)) :=
      Category.assoc _ _ _
    _ = HomologicalComplex.ιTensorObj K L n m k hnm ≫
        ((HomologicalComplex.tensorObj K L).d k (k + 1) ≫ P.f (k + 1)) :=
      congrArg (fun q => HomologicalComplex.ιTensorObj K L n m k hnm ≫ q)
        (P.comm k (k + 1))
    _ = (HomologicalComplex.ιTensorObj K L n m k hnm ≫
        (HomologicalComplex.tensorObj K L).d k (k + 1)) ≫ P.f (k + 1) :=
      (Category.assoc _ _ _).symm
    _ = _ := by
      rw [hd]
      simp only [Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc]

variable (F G H : EInt ⥤ CochainComplex C ℤ)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]


variable [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]

/-- The multiplication on the degree objects of two interval quotient complexes.
It is constructed from the actual total-complex multiplication by the two cokernel
universal properties; no interval product or boundary rule is an input. -/
def intervalComponentProduct
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (intervalComplex F a b hab).X n ⊗ (intervalComplex G c d hcd).X m ⟶
      (intervalComplex H s t hst).X k :=
  (CokernelCofork.isColimitTensor (intervalComponentIsColimit F a b hab n)
    (intervalComponentIsColimit G c d hcd m)).desc
      (CokernelCofork.ofπ
        (rawIntervalComponent F G H hMonoH μ hμ b d s t hst hupper n m k hnm)
        (rawIntervalComponent_relation F G H hMonoH μ hμ a b c d s t
          hab hcd hst hleft hright hupper n m k hnm))

/-- The constructed quotient-degree product recovers the raw product on representatives. -/
@[reassoc]
theorem intervalComponentProduct_π
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    ((intervalComplexπ F a b hab).f n ⊗ₘ (intervalComplexπ G c d hcd).f m) ≫
        intervalComponentProduct F G H hMonoH μ hμ a b c d s t
          hab hcd hst hleft hright hupper n m k hnm =
      rawIntervalComponent F G H hMonoH μ hμ b d s t hst hupper n m k hnm :=
  (CokernelCofork.isColimitTensor (intervalComponentIsColimit F a b hab n)
    (intervalComponentIsColimit G c d hcd m)).fac
      (CokernelCofork.ofπ
        (rawIntervalComponent F G H hMonoH μ hμ b d s t hst hupper n m k hnm)
        (rawIntervalComponent_relation F G H hMonoH μ hμ a b c d s t
          hab hcd hst hleft hright hupper n m k hnm)) WalkingParallelPair.one

/-- Tensoring the two representative projections is epic, as a consequence of the two
component cokernel presentations and tensor preservation of coequalizers. -/
theorem intervalComponent_π_tensor_epi
    (a b c d : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (n m : ℤ) :
    Epi ((intervalComplexπ F a b hab).f n ⊗ₘ (intervalComplexπ G c d hcd).f m) :=
  CokernelCofork.epi_tensor_π
    (intervalComponentCofork F a b hab n) (intervalComponentIsColimit F a b hab n)
    (intervalComponentCofork G c d hcd m) (intervalComponentIsColimit G c d hcd m)

/-- The quotient-degree products satisfy the cochain Leibniz rule. The rule is derived from
the genuine tensor-chain multiplication after precomposing with the epic representative
projections; it is not an assumption on the interval products. -/
theorem intervalComponentProduct_leibniz
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    intervalComponentProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm ≫
      (intervalComplex H s t hst).d k (k + 1) =
    ((intervalComplex F a b hab).d n (n + 1) ⊗ₘ
        𝟙 ((intervalComplex G c d hcd).X m)) ≫
      intervalComponentProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper (n + 1) m (k + 1) (by omega) +
    (n.negOnePow : ℤ) •
      ((𝟙 ((intervalComplex F a b hab).X n) ⊗ₘ
          (intervalComplex G c d hcd).d m (m + 1)) ≫
        intervalComponentProduct F G H hMonoH μ hμ a b c d s t
          hab hcd hst hleft hright hupper n (m + 1) (k + 1) (by omega)) := by
  let K := intervalComplex F a b hab
  let L := intervalComplex G c d hcd
  let M := intervalComplex H s t hst
  let πK := intervalComplexπ F a b hab
  let πL := intervalComplexπ G c d hcd
  let p (i j l : ℤ) (hij : i + j = l) :=
    intervalComponentProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper i j l hij
  let r (i j l : ℤ) (hij : i + j = l) :=
    rawIntervalComponent F G H hMonoH μ hμ b d s t hst hupper i j l hij
  have hp (i j l : ℤ) (hij : i + j = l) :
      (πK.f i ⊗ₘ πL.f j) ≫ p i j l hij = r i j l hij :=
    intervalComponentProduct_π F G H hMonoH μ hμ
      a b c d s t hab hcd hst hleft hright hupper i j l hij
  have hLeft : (πK.f n ⊗ₘ πL.f m) ≫ (K.d n (n + 1) ⊗ₘ 𝟙 (L.X m)) =
      ((F.obj (b : EInt)).d n (n + 1) ⊗ₘ 𝟙 ((G.obj (d : EInt)).X m)) ≫
        (πK.f (n + 1) ⊗ₘ πL.f m) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← πK.comm n (n + 1), Category.comp_id, Category.id_comp]
  have hRight : (πK.f n ⊗ₘ πL.f m) ≫ (𝟙 (K.X n) ⊗ₘ L.d m (m + 1)) =
      (𝟙 ((F.obj (b : EInt)).X n) ⊗ₘ (G.obj (d : EInt)).d m (m + 1)) ≫
        (πK.f n ⊗ₘ πL.f (m + 1)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← πL.comm m (m + 1), Category.id_comp, Category.comp_id]
  have h0 : (πK.f n ⊗ₘ πL.f m) ≫ (p n m k hnm ≫ M.d k (k + 1)) =
      r n m k hnm ≫ M.d k (k + 1) :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun q => q ≫ M.d k (k + 1)) (hp n m k hnm))
  have h1 : (πK.f n ⊗ₘ πL.f m) ≫
      ((K.d n (n + 1) ⊗ₘ 𝟙 (L.X m)) ≫ p (n + 1) m (k + 1) (by omega)) =
    ((F.obj (b : EInt)).d n (n + 1) ⊗ₘ 𝟙 ((G.obj (d : EInt)).X m)) ≫
      r (n + 1) m (k + 1) (by omega) := by
    rw [← Category.assoc, hLeft, Category.assoc]
    exact congrArg
      (fun q => ((F.obj (b : EInt)).d n (n + 1) ⊗ₘ
        𝟙 ((G.obj (d : EInt)).X m)) ≫ q) (hp (n + 1) m (k + 1) (by omega))
  have h2 : (πK.f n ⊗ₘ πL.f m) ≫
      ((𝟙 (K.X n) ⊗ₘ L.d m (m + 1)) ≫ p n (m + 1) (k + 1) (by omega)) =
    (𝟙 ((F.obj (b : EInt)).X n) ⊗ₘ (G.obj (d : EInt)).d m (m + 1)) ≫
      r n (m + 1) (k + 1) (by omega) := by
    rw [← Category.assoc, hRight, Category.assoc]
    exact congrArg
      (fun q => (𝟙 ((F.obj (b : EInt)).X n) ⊗ₘ
        (G.obj (d : EInt)).d m (m + 1)) ≫ q) (hp n (m + 1) (k + 1) (by omega))
  let _ : Epi (πK.f n ⊗ₘ πL.f m) :=
    intervalComponent_π_tensor_epi (F := F) (G := G) a b c d hab hcd n m
  apply (cancel_epi (πK.f n ⊗ₘ πL.f m)).1
  change (πK.f n ⊗ₘ πL.f m) ≫ (p n m k hnm ≫ M.d k (k + 1)) =
    (πK.f n ⊗ₘ πL.f m) ≫
      ((K.d n (n + 1) ⊗ₘ 𝟙 (L.X m)) ≫ p (n + 1) m (k + 1) (by omega) +
        (n.negOnePow : ℤ) •
          ((𝟙 (K.X n) ⊗ₘ L.d m (m + 1)) ≫ p n (m + 1) (k + 1) (by omega)))
  rw [Preadditive.comp_add, Preadditive.comp_zsmul, h0, h1, h2]
  exact tensorChainMap_leibniz
    (rawIntervalMultiply F G H hMonoH μ hμ b d s t hst hupper) n m k hnm

/-- The quotient-degree products are natural in all six interval endpoints. The proof uses
the epic representative projections, the raw chain multiplication square and canonical
quotient maps. -/
theorem intervalComponentProduct_naturality
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t a' b' c' d' s' t' : ℤ)
    (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hab' : a' ≤ b') (hcd' : c' ≤ d') (hst' : s' ≤ t')
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (hleft' : a' + d' ≤ s') (hright' : b' + c' ≤ s') (hupper' : b' + d' ≤ t')
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d')
    (hs : s ≤ s') (ht : t ≤ t') (n m k : ℤ) (hnm : n + m = k) :
    ((intervalComplexMap F a b a' b' hab hab' ha hb).f n ⊗ₘ
        (intervalComplexMap G c d c' d' hcd hcd' hc hd).f m) ≫
      intervalComponentProduct F G H hMonoH μ hμ a' b' c' d' s' t'
        hab' hcd' hst' hleft' hright' hupper' n m k hnm =
    intervalComponentProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm ≫
        (intervalComplexMap H s t s' t' hst hst' hs ht).f k := by
  let πF := intervalComplexπ F a b hab
  let πG := intervalComplexπ G c d hcd
  let πF' := intervalComplexπ F a' b' hab'
  let πG' := intervalComplexπ G c' d' hcd'
  let qF := intervalComplexMap F a b a' b' hab hab' ha hb
  let qG := intervalComplexMap G c d c' d' hcd hcd' hc hd
  let qH := intervalComplexMap H s t s' t' hst hst' hs ht
  let f := F.map (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb))
  let g := G.map (homOfLE (show (d : EInt) ≤ (d' : EInt) by simpa using hd))
  let p := intervalComponentProduct F G H hMonoH μ hμ a b c d s t
    hab hcd hst hleft hright hupper n m k hnm
  let p' := intervalComponentProduct F G H hMonoH μ hμ a' b' c' d' s' t'
    hab' hcd' hst' hleft' hright' hupper' n m k hnm
  let r := rawIntervalComponent F G H hMonoH μ hμ b d s t hst hupper n m k hnm
  let r' := rawIntervalComponent F G H hMonoH μ hμ b' d' s' t' hst' hupper' n m k hnm
  have hFπ : πF.f n ≫ qF.f n = f.f n ≫ πF'.f n := by
    simpa only [HomologicalComplex.comp_f] using
      HomologicalComplex.congr_hom (intervalComplexπ_map F a b a' b' hab hab' ha hb) n
  have hGπ : πG.f m ≫ qG.f m = g.f m ≫ πG'.f m := by
    simpa only [HomologicalComplex.comp_f] using
      HomologicalComplex.congr_hom (intervalComplexπ_map G c d c' d' hcd hcd' hc hd) m
  have hTensor : (πF.f n ⊗ₘ πG.f m) ≫ (qF.f n ⊗ₘ qG.f m) =
      (f.f n ⊗ₘ g.f m) ≫ (πF'.f n ⊗ₘ πG'.f m) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hFπ, hGπ]
  have hp : (πF.f n ⊗ₘ πG.f m) ≫ p = r :=
    intervalComponentProduct_π F G H hMonoH μ hμ
      a b c d s t hab hcd hst hleft hright hupper n m k hnm
  have hp' : (πF'.f n ⊗ₘ πG'.f m) ≫ p' = r' :=
    intervalComponentProduct_π F G H hMonoH μ hμ
      a' b' c' d' s' t' hab' hcd' hst' hleft' hright' hupper' n m k hnm
  let _ : Epi (πF.f n ⊗ₘ πG.f m) :=
    intervalComponent_π_tensor_epi (F := F) (G := G) a b c d hab hcd n m
  apply (cancel_epi (πF.f n ⊗ₘ πG.f m)).1
  change (πF.f n ⊗ₘ πG.f m) ≫ ((qF.f n ⊗ₘ qG.f m) ≫ p') =
    (πF.f n ⊗ₘ πG.f m) ≫ (p ≫ qH.f k)
  calc
    _ = ((πF.f n ⊗ₘ πG.f m) ≫ (qF.f n ⊗ₘ qG.f m)) ≫ p' :=
      (Category.assoc _ _ _).symm
    _ = ((f.f n ⊗ₘ g.f m) ≫ (πF'.f n ⊗ₘ πG'.f m)) ≫ p' :=
      congrArg (fun q => q ≫ p') hTensor
    _ = (f.f n ⊗ₘ g.f m) ≫ ((πF'.f n ⊗ₘ πG'.f m) ≫ p') := Category.assoc _ _ _
    _ = (f.f n ⊗ₘ g.f m) ≫ r' := congrArg (fun q => (f.f n ⊗ₘ g.f m) ≫ q) hp'
    _ = r ≫ qH.f k :=
      rawIntervalComponent_naturality F G H hMonoH μ hμ
        b d s t b' d' s' t' hst hst' hupper hupper' hb hd hs ht n m k hnm
    _ = ((πF.f n ⊗ₘ πG.f m) ≫ p) ≫ qH.f k := congrArg (fun q => q ≫ qH.f k) hp.symm
    _ = _ := Category.assoc _ _ _

end CategoryTheory.Abelian.SpectralObject
