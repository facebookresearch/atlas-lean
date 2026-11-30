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

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexPairing
public import MathlibExt.Algebra.Homology.SpectralSequencePairingCoherence
public import MathlibExt.Algebra.Homology.SpectralSequencePairingAssociativityNaturality
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers

/-!
# Associativity of the spectral pairing of a filtered multiplication

A multiplication on the top cochain complex that preserves its monomorphic filtration
induces the interval pairing constructed in `FilteredComplexPairing`. If this actual
chain multiplication is associative with respect to the native complex associator, the
induced interval products are associative, and so are all of their spectral-page products.

The proofs first restrict the genuine chain identity to finite filtration pieces, descend
through the interval cokernels, and then descend through cycles and homology. Neither an
interval associativity law nor a page associativity law is an input. Tensor coproduct
preservation is local to the top triple tensor needed for the native complex associator;
the quotient and homology steps use the same tensor coequalizer hypotheses as the pairing
factory. Category and morphism universes remain independent.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasZeroObject C] [(curriedTensor C).Additive]
  [∀ A : C, ((curriedTensor C).obj A).Additive]

@[reassoc]
private lemma tensor_inclusion_map
    {K L K' L' : CochainComplex C ℤ} [HasTensor K L] [HasTensor K' L']
    (f : K ⟶ K') (g : L ⟶ L') (n m k : ℤ) (hnm : n + m = k) :
    ιTensorObj K L n m k hnm ≫ (tensorHom f g).f k =
      (f.f n ⊗ₘ g.f m) ≫ ιTensorObj K' L' n m k hnm := by
  simpa only [tensorHom, ιTensorObj, curriedTensor, tensorHom_def, Category.assoc] using
    ι_mapBifunctorMap f g (curriedTensor C) (ComplexShape.up ℤ) n m k hnm

/-- An associative tensor-chain multiplication is associative on its actual degree summands.
The degree indices are arbitrary integers. Only the tensor products and local coproduct
preservation used by the native associator are required. -/
theorem tensorMultiplication_component_associativity
    (K : CochainComplex C ℤ) [HasTensor K K]
    [HasTensor (tensorObj K K) K] [HasTensor K (tensorObj K K)]
    [HasGoodTensor₁₂ K K K] [HasGoodTensor₂₃ K K K]
    (μ : tensorObj K K ⟶ K)
    (hassoc : tensorHom μ (𝟙 K) ≫ μ =
      (associator K K K).hom ≫ tensorHom (𝟙 K) μ ≫ μ)
    (n m k : ℤ) :
    ((ιTensorObj K K n m (n + m) rfl ≫ μ.f (n + m)) ⊗ₘ 𝟙 (K.X k)) ≫
        ιTensorObj K K (n + m) k (n + (m + k)) (add_assoc n m k) ≫
          μ.f (n + (m + k)) =
      (α_ (K.X n) (K.X m) (K.X k)).hom ≫
        (𝟙 (K.X n) ⊗ₘ (ιTensorObj K K m k (m + k) rfl ≫ μ.f (m + k))) ≫
          ιTensorObj K K n (m + k) (n + (m + k)) rfl ≫
            μ.f (n + (m + k)) := by
  let l := n + (m + k)
  let e₁₂ := ιTensorObj K K n m (n + m) rfl
  let e₂₃ := ιTensorObj K K m k (m + k) rfl
  let eL := (e₁₂ ⊗ₘ 𝟙 (K.X k)) ≫
    ιTensorObj (tensorObj K K) K (n + m) k l (add_assoc n m k)
  let eR := (𝟙 (K.X n) ⊗ₘ e₂₃) ≫
    ιTensorObj K (tensorObj K K) n (m + k) l rfl
  have hα : eL ≫ (associator K K K).hom.f l =
      (α_ (K.X n) (K.X m) (K.X k)).hom ≫ eR := by
    have h := ι_mapBifunctorAssociatorX_hom
      (curriedAssociatorNatIso C) K K K (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) n m k l
      (show n + m + k = l from add_assoc n m k)
    rw [mapBifunctor₁₂.ι_eq (curriedTensor C) (curriedTensor C) K K K
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) n m k (n + m) l rfl
      (add_assoc n m k)] at h
    rw [mapBifunctor₂₃.ι_eq (curriedTensor C) (curriedTensor C) K K K
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      n m k (m + k) l rfl rfl] at h
    simpa only [eL, eR, e₁₂, e₂₃, curriedTensor, curriedAssociatorNatIso, NatIso.ofComponents,
      associator, mapBifunctorAssociator, Hom.isoOfComponents,
      tensorHom_id, id_tensorHom, Category.assoc] using h
  have hL : eL ≫ (tensorHom μ (𝟙 K)).f l =
      ((e₁₂ ≫ μ.f (n + m)) ⊗ₘ 𝟙 (K.X k)) ≫
        ιTensorObj K K (n + m) k l (add_assoc n m k) := by
    dsimp only [eL]
    rw [Category.assoc, tensor_inclusion_map]
    simp only [id_f, tensorHom_id, comp_whiskerRight, ← Category.assoc]
  have hR : eR ≫ (tensorHom (𝟙 K) μ).f l =
      (𝟙 (K.X n) ⊗ₘ (e₂₃ ≫ μ.f (m + k))) ≫
        ιTensorObj K K n (m + k) l rfl := by
    dsimp only [eR]
    rw [Category.assoc, tensor_inclusion_map]
    simp only [id_f, id_tensorHom, whiskerLeft_comp, ← Category.assoc]
  have h := congr_hom hassoc l
  simp only [comp_f, Category.assoc] at h
  have h' := congrArg
    (fun q : (tensorObj (tensorObj K K) K).X l ⟶ K.X l => eL ≫ q) h
  calc
    _ = eL ≫ (tensorHom μ (𝟙 K)).f l ≫ μ.f l := by
      simpa only [Category.assoc, e₁₂, l] using
        congrArg (fun v => v ≫ μ.f l) hL.symm
    _ = eL ≫ (associator K K K).hom.f l ≫
        (tensorHom (𝟙 K) μ).f l ≫ μ.f l := by
      simpa only [Category.assoc] using h'
    _ = (eL ≫ (associator K K K).hom.f l) ≫
        (tensorHom (𝟙 K) μ).f l ≫ μ.f l := by simp only [Category.assoc]
    _ = ((α_ (K.X n) (K.X m) (K.X k)).hom ≫ eR) ≫
        (tensorHom (𝟙 K) μ).f l ≫ μ.f l :=
      congrArg (fun q => q ≫ (tensorHom (𝟙 K) μ).f l ≫ μ.f l) hα
    _ = (α_ (K.X n) (K.X m) (K.X k)).hom ≫
        (eR ≫ (tensorHom (𝟙 K) μ).f l) ≫ μ.f l := by simp only [Category.assoc]
    _ = (α_ (K.X n) (K.X m) (K.X k)).hom ≫
        ((𝟙 (K.X n) ⊗ₘ (e₂₃ ≫ μ.f (m + k))) ≫
          ιTensorObj K K n (m + k) l rfl) ≫ μ.f l :=
      congrArg (fun q => (α_ (K.X n) (K.X m) (K.X k)).hom ≫ q ≫ μ.f l) hR
    _ = _ := by simp only [Category.assoc]; rfl

end HomologicalComplex

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]

variable (F : EInt ⥤ CochainComplex C ℤ)
  [HomologicalComplex.HasTensor (F.obj ⊤) (F.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (F.obj (b : EInt))]
  (hMono : ∀ {a b : EInt} (f : a ⟶ b), Mono (F.map f))
  (μ : HomologicalComplex.tensorObj (F.obj ⊤) (F.obj ⊤) ⟶ F.obj ⊤)
  (hμ : MultiplicationPreservesFiltration F F F μ)

private lemma map_self_cut (a : ℤ) (ha : (a : EInt) ≤ (a : EInt)) :
    F.map (homOfLE ha) = 𝟙 (F.obj (a : EInt)) :=
  (F.congr_map (Subsingleton.elim _ _)).trans (F.map_id _)

private lemma upperComponent_top
    (a b t : ℤ) (hab : a + b ≤ t) (n m l : ℤ) (hnm : n + m = l) :
    (HomologicalComplex.ιTensorObj (F.obj (a : EInt)) (F.obj (b : EInt)) n m l hnm ≫
        (finiteMultiply F F F hMono μ hμ a b ≫
          F.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ (t : EInt)
            by simpa using hab))).f l) ≫
          (F.map (homOfLE (show (t : EInt) ≤ ⊤ from le_top))).f l =
      ((F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top))).f n ⊗ₘ
        (F.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))).f m) ≫
        HomologicalComplex.ιTensorObj (F.obj ⊤) (F.obj ⊤) n m l hnm ≫ μ.f l := by
  let u := F.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ (t : EInt)
    by simpa using hab))
  let jt := F.map (homOfLE (show (t : EInt) ≤ ⊤ from le_top))
  let jab := F.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))
  let ja := F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top))
  let jb := F.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))
  have hu : u ≫ jt = jab :=
    (F.map_comp _ _).symm.trans (F.congr_map (Subsingleton.elim _ _))
  have hm : (finiteMultiply F F F hMono μ hμ a b ≫ u) ≫ jt =
      HomologicalComplex.tensorHom ja jb ≫ μ := by
    rw [Category.assoc, hu]
    exact finiteMultiply_comp F F F hMono μ hμ a b
  have h := HomologicalComplex.congr_hom hm l
  simp only [HomologicalComplex.comp_f] at h
  have h' := congrArg
    (fun q : (HomologicalComplex.tensorObj
      (F.obj (a : EInt)) (F.obj (b : EInt))).X l ⟶ (F.obj ⊤).X l =>
        HomologicalComplex.ιTensorObj (F.obj (a : EInt)) (F.obj (b : EInt))
          n m l hnm ≫ q) h
  simpa only [Category.assoc, HomologicalComplex.comp_f,
    HomologicalComplex.tensor_inclusion_map_assoc] using h'

section Associativity

variable
  [HomologicalComplex.HasTensor
    (HomologicalComplex.tensorObj (F.obj ⊤) (F.obj ⊤)) (F.obj ⊤)]
  [HomologicalComplex.HasTensor (F.obj ⊤)
    (HomologicalComplex.tensorObj (F.obj ⊤) (F.obj ⊤))]
  [HomologicalComplex.HasGoodTensor₁₂ (F.obj ⊤) (F.obj ⊤) (F.obj ⊤)]
  [HomologicalComplex.HasGoodTensor₂₃ (F.obj ⊤) (F.obj ⊤) (F.obj ⊤)]
  (hassoc : HomologicalComplex.tensorHom μ (𝟙 (F.obj ⊤)) ≫ μ =
    (HomologicalComplex.associator (F.obj ⊤) (F.obj ⊤) (F.obj ⊤)).hom ≫
      HomologicalComplex.tensorHom (𝟙 (F.obj ⊤)) μ ≫ μ)

/-- The finite filtration products inherit associativity from the top chain multiplication.
The final cut `t` may be any upper bound for the sum of the three input cuts. Monicity of
the inclusion into the top complex reflects the genuine chain identity; no finite-cut
associativity equation is assumed. -/
include hassoc in
theorem finiteMultiply_components_associativity
    (a b c t : ℤ) (hcut : a + b + c ≤ t) (n m k : ℤ) :
    ((HomologicalComplex.ιTensorObj (F.obj (a : EInt)) (F.obj (b : EInt))
        n m (n + m) rfl ≫ (finiteMultiply F F F hMono μ hμ a b).f (n + m)) ⊗ₘ
          𝟙 ((F.obj (c : EInt)).X k)) ≫
      HomologicalComplex.ιTensorObj (F.obj ((a + b : ℤ) : EInt)) (F.obj (c : EInt))
        (n + m) k (n + (m + k)) (add_assoc n m k) ≫
      (finiteMultiply F F F hMono μ hμ (a + b) c ≫
        F.map (homOfLE (show (((a + b) + c : ℤ) : EInt) ≤ (t : EInt)
          by simpa using hcut))).f (n + (m + k)) =
    (α_ ((F.obj (a : EInt)).X n) ((F.obj (b : EInt)).X m)
      ((F.obj (c : EInt)).X k)).hom ≫
      (𝟙 ((F.obj (a : EInt)).X n) ⊗ₘ
        (HomologicalComplex.ιTensorObj (F.obj (b : EInt)) (F.obj (c : EInt))
          m k (m + k) rfl ≫ (finiteMultiply F F F hMono μ hμ b c).f (m + k))) ≫
      HomologicalComplex.ιTensorObj (F.obj (a : EInt)) (F.obj ((b + c : ℤ) : EInt))
        n (m + k) (n + (m + k)) rfl ≫
      (finiteMultiply F F F hMono μ hμ a (b + c) ≫
        F.map (homOfLE (show ((a + (b + c) : ℤ) : EInt) ≤ (t : EInt)
          by simpa [add_assoc] using hcut))).f (n + (m + k)) := by
  let K := F.obj ⊤
  let l := n + (m + k)
  let ja := (F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top))).f n
  let jb := (F.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))).f m
  let jc := (F.map (homOfLE (show (c : EInt) ≤ ⊤ from le_top))).f k
  let jab := (F.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))).f (n + m)
  let jbc := (F.map (homOfLE (show ((b + c : ℤ) : EInt) ≤ ⊤ from le_top))).f (m + k)
  let jt := (F.map (homOfLE (show (t : EInt) ≤ ⊤ from le_top))).f l
  let f := HomologicalComplex.ιTensorObj (F.obj (a : EInt)) (F.obj (b : EInt))
    n m (n + m) rfl ≫ (finiteMultiply F F F hMono μ hμ a b).f (n + m)
  let h := HomologicalComplex.ιTensorObj (F.obj (b : EInt)) (F.obj (c : EInt))
    m k (m + k) rfl ≫ (finiteMultiply F F F hMono μ hμ b c).f (m + k)
  let g := HomologicalComplex.ιTensorObj (F.obj ((a + b : ℤ) : EInt)) (F.obj (c : EInt))
    (n + m) k l (add_assoc n m k) ≫
    (finiteMultiply F F F hMono μ hμ (a + b) c ≫
      F.map (homOfLE (show (((a + b) + c : ℤ) : EInt) ≤ (t : EInt)
        by simpa using hcut))).f l
  let q := HomologicalComplex.ιTensorObj (F.obj (a : EInt)) (F.obj ((b + c : ℤ) : EInt))
    n (m + k) l rfl ≫
    (finiteMultiply F F F hMono μ hμ a (b + c) ≫
      F.map (homOfLE (show ((a + (b + c) : ℤ) : EInt) ≤ (t : EInt)
        by simpa [add_assoc] using hcut))).f l
  let f' := HomologicalComplex.ιTensorObj K K n m (n + m) rfl ≫ μ.f (n + m)
  let h' := HomologicalComplex.ιTensorObj K K m k (m + k) rfl ≫ μ.f (m + k)
  let g' := HomologicalComplex.ιTensorObj K K (n + m) k l (add_assoc n m k) ≫ μ.f l
  let q' := HomologicalComplex.ιTensorObj K K n (m + k) l rfl ≫ μ.f l
  let _ : Mono (F.map (homOfLE (show (t : EInt) ≤ ⊤ from le_top))) := hMono _
  let _ : Mono jt := inferInstance
  have hf : f ≫ jab = (ja ⊗ₘ jb) ≫ f' := by
    simpa only [map_self_cut, HomologicalComplex.comp_f, HomologicalComplex.id_f,
      Category.comp_id, Category.id_comp, Category.assoc] using
      upperComponent_top F hMono μ hμ a b (a + b) le_rfl n m (n + m) rfl
  have hh : h ≫ jbc = (jb ⊗ₘ jc) ≫ h' := by
    simpa only [map_self_cut, HomologicalComplex.comp_f, HomologicalComplex.id_f,
      Category.comp_id, Category.id_comp, Category.assoc] using
      upperComponent_top F hMono μ hμ b c (b + c) le_rfl m k (m + k) rfl
  have hg : g ≫ jt = (jab ⊗ₘ jc) ≫ g' :=
    upperComponent_top F hMono μ hμ (a + b) c t hcut
      (n + m) k l (add_assoc n m k)
  have hq : q ≫ jt = (ja ⊗ₘ jbc) ≫ q' :=
    upperComponent_top F hMono μ hμ a (b + c) t
      (by simpa only [add_assoc] using hcut) n (m + k) l rfl
  have hc : 𝟙 ((F.obj (t : EInt)).X l) ≫ jt = jt ≫ 𝟙 (K.X l) := by simp
  have htop := HomologicalComplex.tensorMultiplication_component_associativity K μ hassoc n m k
  simpa only [Category.comp_id] using pairing_associativity_of_mono
    (a := ja) (b := jb) (d₀ := jc) (x := jab) (y := jbc) (l := jt) (q := jt)
    (f := f) (g := g) (h := h) (k := q) (f' := f') (g' := g') (h' := h') (k' := q')
    (c := 𝟙 _) (c' := 𝟙 _) hf hg hh hq hc (by simpa only [Category.comp_id] using htop)

private instance tensorLeft_preservesEpi (A : C) :
    (tensorLeft A).PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels (tensorLeft A)

private instance tensorRight_preservesEpi (A : C) :
    (tensorRight A).PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels (tensorRight A)

variable (w : ℤ) (hw : 0 ≤ w)

private abbrev stripComplex (a : ℤ) : CochainComplex C ℤ :=
  intervalComplex F (a - w) a (by omega)

private abbrev upperProduct (a b t : ℤ) (hab : a + b ≤ t)
    (n m l : ℤ) (hnm : n + m = l) :
    (F.obj (a : EInt)).X n ⊗ (F.obj (b : EInt)).X m ⟶ (F.obj (t : EInt)).X l :=
  HomologicalComplex.ιTensorObj (F.obj (a : EInt)) (F.obj (b : EInt)) n m l hnm ≫
    (finiteMultiply F F F hMono μ hμ a b ≫
      F.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ (t : EInt)
        by simpa using hab))).f l

private abbrev stripComponent (a b t : ℤ) (hab : a + b ≤ t)
    (n m l : ℤ) (hnm : n + m = l) :
    (stripComplex F w hw a).X n ⊗ (stripComplex F w hw b).X m ⟶
      (stripComplex F w hw t).X l :=
  intervalComponentProduct F F F hMono μ hμ (a - w) a (b - w) b (t - w) t
    (by omega) (by omega) (by omega) (by omega) (by omega) hab n m l hnm

private abbrev stripCycles (a b t : ℤ) (hab : a + b ≤ t)
    (n m l : ℤ) (hnm : n + m = l) :
    (stripComplex F w hw a).cycles n ⊗ (stripComplex F w hw b).cycles m ⟶
      (stripComplex F w hw t).cycles l :=
  intervalCyclesProduct F F F hMono μ hμ (a - w) a (b - w) b (t - w) t
    (by omega) (by omega) (by omega) (by omega) (by omega) hab n m l hnm

private abbrev stripHomology (a b t : ℤ) (hab : a + b ≤ t)
    (n m l : ℤ) (hnm : n + m = l) :
    (stripComplex F w hw a).homology n ⊗ (stripComplex F w hw b).homology m ⟶
      (stripComplex F w hw t).homology l :=
  intervalHomologyProduct F F F hMono μ hμ (a - w) a (b - w) b (t - w) t
    (by omega) (by omega) (by omega) (by omega) (by omega) hab n m l hnm

private lemma stripComponent_π (a b t : ℤ) (hab : a + b ≤ t)
    (n m l : ℤ) (hnm : n + m = l) :
    ((intervalComplexπ F (a - w) a (by omega)).f n ⊗ₘ
        (intervalComplexπ F (b - w) b (by omega)).f m) ≫
      stripComponent F hMono μ hμ w hw a b t hab n m l hnm =
    upperProduct F hMono μ hμ a b t hab n m l hnm ≫
      (intervalComplexπ F (t - w) t (by omega)).f l := by
  simpa only [stripComponent, upperProduct, rawIntervalComponent, rawIntervalMultiply,
    HomologicalComplex.comp_f, Category.assoc] using
    intervalComponentProduct_π F F F hMono μ hμ (a - w) a (b - w) b (t - w) t
      (by omega) (by omega) (by omega) (by omega) (by omega) hab n m l hnm

private lemma stripCycles_i (a b t : ℤ) (hab : a + b ≤ t)
    (n m l : ℤ) (hnm : n + m = l) :
    stripCycles F hMono μ hμ w hw a b t hab n m l hnm ≫
        (stripComplex F w hw t).iCycles l =
      ((stripComplex F w hw a).iCycles n ⊗ₘ (stripComplex F w hw b).iCycles m) ≫
        stripComponent F hMono μ hμ w hw a b t hab n m l hnm :=
  intervalCyclesProduct_i F F F hMono μ hμ (a - w) a (b - w) b (t - w) t
    (by omega) (by omega) (by omega) (by omega) (by omega) hab n m l hnm

private lemma stripHomology_π (a b t : ℤ) (hab : a + b ≤ t)
    (n m l : ℤ) (hnm : n + m = l) :
    ((stripComplex F w hw a).homologyπ n ⊗ₘ
        (stripComplex F w hw b).homologyπ m) ≫
      stripHomology F hMono μ hμ w hw a b t hab n m l hnm =
    stripCycles F hMono μ hμ w hw a b t hab n m l hnm ≫
      (stripComplex F w hw t).homologyπ l :=
  intervalHomologyProduct_π F F F hMono μ hμ (a - w) a (b - w) b (t - w) t
    (by omega) (by omega) (by omega) (by omega) (by omega) hab n m l hnm

include hassoc in
private lemma upperProduct_associativity (a b c : ℤ) (n m k : ℤ) :
    (upperProduct F hMono μ hμ a b (a + b) le_rfl n m (n + m) rfl ⊗ₘ
        𝟙 ((F.obj (c : EInt)).X k)) ≫
      upperProduct F hMono μ hμ (a + b) c (a + (b + c))
        (by omega) (n + m) k (n + (m + k)) (add_assoc n m k) =
    (α_ ((F.obj (a : EInt)).X n) ((F.obj (b : EInt)).X m)
        ((F.obj (c : EInt)).X k)).hom ≫
      (𝟙 ((F.obj (a : EInt)).X n) ⊗ₘ
        upperProduct F hMono μ hμ b c (b + c) le_rfl m k (m + k) rfl) ≫
      upperProduct F hMono μ hμ a (b + c) (a + (b + c)) le_rfl
        n (m + k) (n + (m + k)) rfl := by
  simpa only [upperProduct, map_self_cut, HomologicalComplex.comp_f,
    HomologicalComplex.id_f, Category.comp_id] using
    finiteMultiply_components_associativity F hMono μ hμ hassoc
      a b c (a + (b + c)) (by omega) n m k

include hassoc in
private lemma stripComponent_associativity (a b c : ℤ) (n m k : ℤ) :
    (stripComponent F hMono μ hμ w hw a b (a + b) le_rfl
        n m (n + m) rfl ⊗ₘ 𝟙 ((stripComplex F w hw c).X k)) ≫
      stripComponent F hMono μ hμ w hw (a + b) c (a + (b + c))
        (by omega) (n + m) k (n + (m + k)) (add_assoc n m k) =
    (α_ ((stripComplex F w hw a).X n) ((stripComplex F w hw b).X m)
        ((stripComplex F w hw c).X k)).hom ≫
      (𝟙 ((stripComplex F w hw a).X n) ⊗ₘ
        stripComponent F hMono μ hμ w hw b c (b + c) le_rfl m k (m + k) rfl) ≫
      stripComponent F hMono μ hμ w hw a (b + c) (a + (b + c)) le_rfl
        n (m + k) (n + (m + k)) rfl := by
  let l := n + (m + k)
  let t := a + (b + c)
  let pa := (intervalComplexπ F (a - w) a (by omega)).f n
  let pb := (intervalComplexπ F (b - w) b (by omega)).f m
  let pc := (intervalComplexπ F (c - w) c (by omega)).f k
  let pab := (intervalComplexπ F (a + b - w) (a + b) (by omega)).f (n + m)
  let pbc := (intervalComplexπ F (b + c - w) (b + c) (by omega)).f (m + k)
  let pt := (intervalComplexπ F (t - w) t (by omega)).f l
  let _ : Epi (pa ⊗ₘ pb) :=
    intervalComponent_π_tensor_epi F F (a - w) a (b - w) b (by omega) (by omega) n m
  let _ : Epi pc := ⟨fun f g h => Cofork.IsColimit.hom_ext
    (intervalComponentIsColimit F (c - w) c (by omega) k) h⟩
  let _ : Epi ((pa ⊗ₘ pb) ⊗ₘ pc) := epi_tensorHom_of_preservesEpimorphisms
  have hc : 𝟙 ((F.obj (t : EInt)).X l) ≫ pt =
      pt ≫ 𝟙 ((stripComplex F w hw t).X l) := by simp
  simpa only [Category.comp_id] using pairing_associativity_of_epi
    (a := pa) (b := pb) (d₀ := pc) (x := pab) (y := pbc) (l := pt) (q := pt)
    (f := upperProduct F hMono μ hμ a b (a + b) le_rfl n m (n + m) rfl)
    (g := upperProduct F hMono μ hμ (a + b) c t (by omega)
      (n + m) k l (add_assoc n m k))
    (h := upperProduct F hMono μ hμ b c (b + c) le_rfl m k (m + k) rfl)
    (k := upperProduct F hMono μ hμ a (b + c) t le_rfl n (m + k) l rfl)
    (f' := stripComponent F hMono μ hμ w hw a b (a + b) le_rfl n m (n + m) rfl)
    (g' := stripComponent F hMono μ hμ w hw (a + b) c t (by omega)
      (n + m) k l (add_assoc n m k))
    (h' := stripComponent F hMono μ hμ w hw b c (b + c) le_rfl m k (m + k) rfl)
    (k' := stripComponent F hMono μ hμ w hw a (b + c) t le_rfl n (m + k) l rfl)
    (c := 𝟙 _) (c' := 𝟙 _)
    (stripComponent_π F hMono μ hμ w hw a b (a + b) le_rfl n m (n + m) rfl).symm
    (stripComponent_π F hMono μ hμ w hw (a + b) c t (by omega)
      (n + m) k l (add_assoc n m k)).symm
    (stripComponent_π F hMono μ hμ w hw b c (b + c) le_rfl m k (m + k) rfl).symm
    (stripComponent_π F hMono μ hμ w hw a (b + c) t le_rfl n (m + k) l rfl).symm
    hc (by simpa only [Category.comp_id] using
      upperProduct_associativity F hMono μ hμ hassoc a b c n m k)

include hassoc in
private lemma stripCycles_associativity (a b c : ℤ) (n m k : ℤ) :
    (stripCycles F hMono μ hμ w hw a b (a + b) le_rfl
        n m (n + m) rfl ⊗ₘ 𝟙 ((stripComplex F w hw c).cycles k)) ≫
      stripCycles F hMono μ hμ w hw (a + b) c (a + (b + c))
        (by omega) (n + m) k (n + (m + k)) (add_assoc n m k) =
    (α_ ((stripComplex F w hw a).cycles n) ((stripComplex F w hw b).cycles m)
        ((stripComplex F w hw c).cycles k)).hom ≫
      (𝟙 ((stripComplex F w hw a).cycles n) ⊗ₘ
        stripCycles F hMono μ hμ w hw b c (b + c) le_rfl m k (m + k) rfl) ≫
      stripCycles F hMono μ hμ w hw a (b + c) (a + (b + c)) le_rfl
        n (m + k) (n + (m + k)) rfl := by
  let l := n + (m + k)
  let t := a + (b + c)
  let pa := (stripComplex F w hw a).iCycles n
  let pb := (stripComplex F w hw b).iCycles m
  let pc := (stripComplex F w hw c).iCycles k
  let pab := (stripComplex F w hw (a + b)).iCycles (n + m)
  let pbc := (stripComplex F w hw (b + c)).iCycles (m + k)
  let pt := (stripComplex F w hw t).iCycles l
  have hc : 𝟙 ((stripComplex F w hw t).cycles l) ≫ pt =
      pt ≫ 𝟙 ((stripComplex F w hw t).X l) := by simp
  simpa only [Category.comp_id] using pairing_associativity_of_mono
    (a := pa) (b := pb) (d₀ := pc) (x := pab) (y := pbc) (l := pt) (q := pt)
    (f := stripCycles F hMono μ hμ w hw a b (a + b) le_rfl n m (n + m) rfl)
    (g := stripCycles F hMono μ hμ w hw (a + b) c t (by omega)
      (n + m) k l (add_assoc n m k))
    (h := stripCycles F hMono μ hμ w hw b c (b + c) le_rfl m k (m + k) rfl)
    (k := stripCycles F hMono μ hμ w hw a (b + c) t le_rfl n (m + k) l rfl)
    (f' := stripComponent F hMono μ hμ w hw a b (a + b) le_rfl n m (n + m) rfl)
    (g' := stripComponent F hMono μ hμ w hw (a + b) c t (by omega)
      (n + m) k l (add_assoc n m k))
    (h' := stripComponent F hMono μ hμ w hw b c (b + c) le_rfl m k (m + k) rfl)
    (k' := stripComponent F hMono μ hμ w hw a (b + c) t le_rfl n (m + k) l rfl)
    (c := 𝟙 _) (c' := 𝟙 _)
    (stripCycles_i F hMono μ hμ w hw a b (a + b) le_rfl n m (n + m) rfl)
    (stripCycles_i F hMono μ hμ w hw (a + b) c t (by omega)
      (n + m) k l (add_assoc n m k))
    (stripCycles_i F hMono μ hμ w hw b c (b + c) le_rfl m k (m + k) rfl)
    (stripCycles_i F hMono μ hμ w hw a (b + c) t le_rfl n (m + k) l rfl)
    hc (by simpa only [Category.comp_id] using
      stripComponent_associativity F hMono μ hμ hassoc w hw a b c n m k)

include hassoc in
private lemma stripHomology_associativity (a b c : ℤ) (n m k : ℤ) :
    (stripHomology F hMono μ hμ w hw a b (a + b) le_rfl
        n m (n + m) rfl ⊗ₘ 𝟙 ((stripComplex F w hw c).homology k)) ≫
      stripHomology F hMono μ hμ w hw (a + b) c (a + (b + c))
        (by omega) (n + m) k (n + (m + k)) (add_assoc n m k) =
    (α_ ((stripComplex F w hw a).homology n) ((stripComplex F w hw b).homology m)
        ((stripComplex F w hw c).homology k)).hom ≫
      (𝟙 ((stripComplex F w hw a).homology n) ⊗ₘ
        stripHomology F hMono μ hμ w hw b c (b + c) le_rfl m k (m + k) rfl) ≫
      stripHomology F hMono μ hμ w hw a (b + c) (a + (b + c)) le_rfl
        n (m + k) (n + (m + k)) rfl := by
  let l := n + (m + k)
  let t := a + (b + c)
  let pa := (stripComplex F w hw a).homologyπ n
  let pb := (stripComplex F w hw b).homologyπ m
  let pc := (stripComplex F w hw c).homologyπ k
  let pab := (stripComplex F w hw (a + b)).homologyπ (n + m)
  let pbc := (stripComplex F w hw (b + c)).homologyπ (m + k)
  let pt := (stripComplex F w hw t).homologyπ l
  let _ : Epi (pa ⊗ₘ pb) := epi_tensorHom_of_preservesEpimorphisms
  let _ : Epi ((pa ⊗ₘ pb) ⊗ₘ pc) := epi_tensorHom_of_preservesEpimorphisms
  have hc : 𝟙 ((stripComplex F w hw t).cycles l) ≫ pt =
      pt ≫ 𝟙 ((stripComplex F w hw t).homology l) := by simp
  simpa only [Category.comp_id] using pairing_associativity_of_epi
    (a := pa) (b := pb) (d₀ := pc) (x := pab) (y := pbc) (l := pt) (q := pt)
    (f := stripCycles F hMono μ hμ w hw a b (a + b) le_rfl n m (n + m) rfl)
    (g := stripCycles F hMono μ hμ w hw (a + b) c t (by omega)
      (n + m) k l (add_assoc n m k))
    (h := stripCycles F hMono μ hμ w hw b c (b + c) le_rfl m k (m + k) rfl)
    (k := stripCycles F hMono μ hμ w hw a (b + c) t le_rfl n (m + k) l rfl)
    (f' := stripHomology F hMono μ hμ w hw a b (a + b) le_rfl n m (n + m) rfl)
    (g' := stripHomology F hMono μ hμ w hw (a + b) c t (by omega)
      (n + m) k l (add_assoc n m k))
    (h' := stripHomology F hMono μ hμ w hw b c (b + c) le_rfl m k (m + k) rfl)
    (k' := stripHomology F hMono μ hμ w hw a (b + c) t le_rfl n (m + k) l rfl)
    (c := 𝟙 _) (c' := 𝟙 _)
    (stripHomology_π F hMono μ hμ w hw a b (a + b) le_rfl n m (n + m) rfl).symm
    (stripHomology_π F hMono μ hμ w hw (a + b) c t (by omega)
      (n + m) k l (add_assoc n m k)).symm
    (stripHomology_π F hMono μ hμ w hw b c (b + c) le_rfl m k (m + k) rfl).symm
    (stripHomology_π F hMono μ hμ w hw a (b + c) t le_rfl n (m + k) l rfl).symm
    hc (by simpa only [Category.comp_id] using
      stripCycles_associativity F hMono μ hμ hassoc w hw a b c n m k)

include hassoc in
/-- Associativity of a filtration-preserving chain multiplication gives the actual long-interval
associativity law of its constructed pairing at every positive width. The law is a conclusion
of the raw chain identity, its finite-cut restrictions and the native quotient/homology
universal properties. All cut and cohomological-degree indices may be negative integers. -/
theorem intervalPairingOfFilteredMultiplication_longAssociativity
    (ℓ : ℤ) (hℓ : 1 ≤ ℓ) :
    IntervalPairing.longAssociativity
      (intervalPairingOfFilteredMultiplication F F F hMono hMono hMono μ hμ)
      (intervalPairingOfFilteredMultiplication F F F hMono hMono hMono μ hμ)
      (intervalPairingOfFilteredMultiplication F F F hMono hMono hMono μ hμ)
      (intervalPairingOfFilteredMultiplication F F F hMono hMono hMono μ hμ)
      (𝟙 (ofMonicComplexDiagram F hMono)) ℓ hℓ := by
  intro n m k a b c
  have h0 : 0 ≤ ℓ := by omega
  change (stripHomology F hMono μ hμ ℓ h0 a b (a + b) le_rfl
        n m (n + m) rfl ⊗ₘ 𝟙 ((stripComplex F ℓ h0 c).homology k)) ≫
      stripHomology F hMono μ hμ ℓ h0 (a + b) c (a + (b + c))
        (by omega) (n + m) k (n + (m + k)) (add_assoc n m k) ≫ 𝟙 _ =
    (α_ ((stripComplex F ℓ h0 a).homology n) ((stripComplex F ℓ h0 b).homology m)
        ((stripComplex F ℓ h0 c).homology k)).hom ≫
      (𝟙 ((stripComplex F ℓ h0 a).homology n) ⊗ₘ
        stripHomology F hMono μ hμ ℓ h0 b c (b + c) le_rfl m k (m + k) rfl) ≫
      stripHomology F hMono μ hμ ℓ h0 a (b + c) (a + (b + c)) le_rfl
        n (m + k) (n + (m + k)) rfl
  simpa only [Category.comp_id] using
    stripHomology_associativity F hMono μ hμ hassoc ℓ h0 a b c n m k

include hassoc in
unseal SpectralObject.spectralSequence in
/-- The spectral-page multiplication of an associative filtered chain multiplication is
associative on every page `r ≥ 1`. Its initial long-interval law is constructed from the chain
identity above; the existing spectral pairing API supplies the page comparison. -/
theorem intervalPairingOfFilteredMultiplication_pageAssociativity
    (r : ℤ) (hr : 1 ≤ r) :
    (intervalPairingOfFilteredMultiplication F F F hMono hMono hMono μ hμ).pageAssociativity
      r hr := by
  intro a b c
  let P := intervalPairingOfFilteredMultiplication F F F hMono hMono hMono μ hμ
  have h := IntervalPairing.pagePairTo_associativity P P P P
    (𝟙 (ofMonicComplexDiagram F hMono)) r hr
    (intervalPairingOfFilteredMultiplication_longAssociativity F hMono μ hμ hassoc r hr)
    a b c
  have hId :
      ((𝟙 (ofMonicComplexDiagram F hMono)).spectralSequencePageMap
        skeletalPageCore r hr).f (a + (b + c)) =
      𝟙 (((ofMonicComplexDiagram F hMono).skeletalSpectralSequence.page r hr).X
        (a + (b + c))) := by
    change (Hom.pageMap (𝟙 (ofMonicComplexDiagram F hMono)) skeletalPageCore r hr).f
        (a + (b + c)) =
      𝟙 ((SpectralSequence.page (ofMonicComplexDiagram F hMono)
        skeletalPageCore r hr).X (a + (b + c)))
    simp only [Hom.pageMap_id, HomologicalComplex.id_f]
  simpa only [hId, Category.comp_id] using h

end Associativity

end CategoryTheory.Abelian.SpectralObject
