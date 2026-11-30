/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex
public import MathlibExt.Algebra.Homology.SpectralSequencePairing
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Finite filtration products and raw quotient representatives

A cochain multiplication that preserves the filtration descends to finite cuts.
The resulting maps and their naturality give raw products in interval quotients.
Their denominator-vanishing laws supply the input for component descent.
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


private lemma tensorHom_comp_local
    {K₁ K₂ L₁ L₂ M₁ M₂ : CochainComplex C ℤ}
    [K₁.HasTensor K₂] [L₁.HasTensor L₂] [M₁.HasTensor M₂]
    (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (g₁ : L₁ ⟶ M₁) (g₂ : L₂ ⟶ M₂) :
    HomologicalComplex.tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) =
      HomologicalComplex.tensorHom f₁ f₂ ≫ HomologicalComplex.tensorHom g₁ g₂ := by
  let T : (CochainComplex C ℤ × CochainComplex C ℤ) ⥤
      HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) := Functor.uncurry.obj
    ((curriedTensor C).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  let f : (K₁, K₂) ⟶ (L₁, L₂) := (f₁, f₂)
  let g : (L₁, L₂) ⟶ (M₁, M₂) := (g₁, g₂)
  letI : (T.obj (K₁, K₂)).HasTotal (ComplexShape.up ℤ) := by
    change K₁.HasTensor K₂
    infer_instance
  letI : (T.obj (L₁, L₂)).HasTotal (ComplexShape.up ℤ) := by
    change L₁.HasTensor L₂
    infer_instance
  letI : (T.obj (M₁, M₂)).HasTotal (ComplexShape.up ℤ) := by
    change M₁.HasTensor M₂
    infer_instance
  have hfg : f ≫ g = (f₁ ≫ g₁, f₂ ≫ g₂) := rfl
  have hmap : T.map (f₁ ≫ g₁, f₂ ≫ g₂) = T.map f ≫ T.map g :=
    (congrArg T.map hfg).symm.trans (T.map_comp f g)
  change HomologicalComplex₂.total.map (T.map (f₁ ≫ g₁, f₂ ≫ g₂))
      (ComplexShape.up ℤ) =
    HomologicalComplex₂.total.map (T.map f) (ComplexShape.up ℤ) ≫
      HomologicalComplex₂.total.map (T.map g) (ComplexShape.up ℤ)
  exact (congrArg
    (fun φ : T.obj (K₁, K₂) ⟶ T.obj (M₁, M₂) =>
      HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) hmap).trans
      (HomologicalComplex₂.total.map_comp (T.map f) (T.map g) (ComplexShape.up ℤ))

private lemma iota_tensorHom_local
    {K₁ K₂ L₁ L₂ : CochainComplex C ℤ} [K₁.HasTensor K₂] [L₁.HasTensor L₂]
    (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) (n m k : ℤ) (hnm : n + m = k) :
    HomologicalComplex.ιTensorObj K₁ K₂ n m k hnm ≫
        (HomologicalComplex.tensorHom f g).f k =
      (f.f n ⊗ₘ g.f m) ≫ HomologicalComplex.ιTensorObj L₁ L₂ n m k hnm := by
  simpa only [HomologicalComplex.ιTensorObj, HomologicalComplex.tensorHom,
    curriedTensor_map_app, curriedTensor_obj_map, tensorHom_def, Category.assoc] using
      HomologicalComplex.ι_mapBifunctorMap f g (curriedTensor C)
        (ComplexShape.up ℤ) n m k hnm

variable (F G H : EInt ⥤ CochainComplex C ℤ)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]


/-- Filtration preservation for a multiplication of total cochain complexes.
The product of the pieces at integer cuts `a,b` has zero image in the cokernel of the
inclusion from cut `a+b` to the total output complex. -/
def MultiplicationPreservesFiltration
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤) : Prop :=
  ∀ a b : ℤ,
    (HomologicalComplex.tensorHom
      (F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
      (G.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))) ≫ μ) ≫
        cokernel.π (H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))) = 0

/-- The finite-cut multiplication is the unique chain-map lift through the monomorphic
output filtration inclusion. It is defined from the total multiplication and its actual
filtration-preservation condition. -/
def finiteMultiply
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) (a b : ℤ) :
    HomologicalComplex.tensorObj (F.obj (a : EInt)) (G.obj (b : EInt)) ⟶
      H.obj ((a + b : ℤ) : EInt) := by
  let _ : Mono (H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))) := hMonoH _
  exact Abelian.monoLift
    (H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top)))
    (HomologicalComplex.tensorHom
      (F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
      (G.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))) ≫ μ) (hμ a b)

/-- The finite-cut multiplication recovers the restricted total multiplication after applying
the output inclusion. -/
@[reassoc]
theorem finiteMultiply_comp
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) (a b : ℤ) :
    finiteMultiply F G H hMonoH μ hμ a b ≫
        H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top)) =
      HomologicalComplex.tensorHom
        (F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
        (G.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))) ≫ μ := by
  let _ : Mono (H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))) := hMonoH _
  exact Abelian.monoLift_comp _ _ _

/-- Increasing the two finite input cuts commutes with multiplication and the corresponding
output inclusion. This follows from the unique lift of the same total-complex multiplication. -/
theorem finiteMultiply_naturality
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b a' b' : ℤ) (ha : a ≤ a') (hb : b ≤ b') :
    HomologicalComplex.tensorHom
        (F.map (homOfLE (show (a : EInt) ≤ (a' : EInt) by simpa using ha)))
        (G.map (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb))) ≫
      finiteMultiply F G H hMonoH μ hμ a' b' =
        finiteMultiply F G H hMonoH μ hμ a b ≫
          H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ((a' + b' : ℤ) : EInt)
            by simpa using add_le_add ha hb)) := by
  let f := F.map (homOfLE (show (a : EInt) ≤ (a' : EInt) by simpa using ha))
  let g := G.map (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb))
  let fa := F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top))
  let fb := G.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))
  let fa' := F.map (homOfLE (show (a' : EInt) ≤ ⊤ from le_top))
  let fb' := G.map (homOfLE (show (b' : EInt) ≤ ⊤ from le_top))
  let t := H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ((a' + b' : ℤ) : EInt)
    by simpa using add_le_add ha hb))
  let ta := H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))
  let ta' := H.map (homOfLE (show ((a' + b' : ℤ) : EInt) ≤ ⊤ from le_top))
  have hf : f ≫ fa' = fa :=
    (F.map_comp _ _).symm.trans (F.congr_map (Subsingleton.elim _ _))
  have hg : g ≫ fb' = fb :=
    (G.map_comp _ _).symm.trans (G.congr_map (Subsingleton.elim _ _))
  have ht : t ≫ ta' = ta :=
    (H.map_comp _ _).symm.trans (H.congr_map (Subsingleton.elim _ _))
  let _ : Mono ta' := hMonoH _
  apply (cancel_mono ta').1
  change (HomologicalComplex.tensorHom f g ≫
      finiteMultiply F G H hMonoH μ hμ a' b') ≫ ta' =
    (finiteMultiply F G H hMonoH μ hμ a b ≫ t) ≫ ta'
  calc
    _ = HomologicalComplex.tensorHom f g ≫
        (finiteMultiply F G H hMonoH μ hμ a' b' ≫ ta') := Category.assoc _ _ _
    _ = HomologicalComplex.tensorHom f g ≫
        (HomologicalComplex.tensorHom fa' fb' ≫ μ) :=
      congrArg (fun q => HomologicalComplex.tensorHom f g ≫ q)
        (finiteMultiply_comp F G H hMonoH μ hμ a' b')
    _ = (HomologicalComplex.tensorHom f g ≫ HomologicalComplex.tensorHom fa' fb') ≫ μ :=
      (Category.assoc _ _ _).symm
    _ = HomologicalComplex.tensorHom (f ≫ fa') (g ≫ fb') ≫ μ :=
      congrArg (fun q => q ≫ μ) (tensorHom_comp_local f g fa' fb').symm
    _ = HomologicalComplex.tensorHom fa fb ≫ μ := by rw [hf, hg]
    _ = finiteMultiply F G H hMonoH μ hμ a b ≫ ta :=
      (finiteMultiply_comp F G H hMonoH μ hμ a b).symm
    _ = finiteMultiply F G H hMonoH μ hμ a b ≫ (t ≫ ta') :=
      congrArg (fun q => finiteMultiply F G H hMonoH μ hμ a b ≫ q) ht.symm
    _ = _ := (Category.assoc _ _ _).symm

/-- The product on the upper filtration pieces, followed by the output interval quotient.
Only the upper-cut inequality is needed before quotienting the two input intervals. -/
def rawIntervalMultiply
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (b d s t : ℤ) (hst : s ≤ t) (hupper : b + d ≤ t) :
    HomologicalComplex.tensorObj (F.obj (b : EInt)) (G.obj (d : EInt)) ⟶
      intervalComplex H s t hst :=
  finiteMultiply F G H hMonoH μ hμ b d ≫
    H.map (homOfLE (show ((b + d : ℤ) : EInt) ≤ (t : EInt) by simpa using hupper)) ≫
      intervalComplexπ H s t hst

/-- The raw interval product kills the lower filtration piece in its first input.
The inequality `a+d≤s` puts that product inside the denominator of the output interval. -/
theorem rawIntervalMultiply_left_zero
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b d s t : ℤ) (hab : a ≤ b) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hupper : b + d ≤ t) :
    HomologicalComplex.tensorHom
        (F.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab)))
        (𝟙 (G.obj (d : EInt))) ≫
      rawIntervalMultiply F G H hMonoH μ hμ b d s t hst hupper = 0 := by
  have hNat := finiteMultiply_naturality F G H hMonoH μ hμ a d b d hab le_rfl
  have hNat' : HomologicalComplex.tensorHom
      (F.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab)))
      (𝟙 (G.obj (d : EInt))) ≫ finiteMultiply F G H hMonoH μ hμ b d =
    finiteMultiply F G H hMonoH μ hμ a d ≫
      H.map (homOfLE (show ((a + d : ℤ) : EInt) ≤ ((b + d : ℤ) : EInt)
        by simpa using add_le_add_right hab d)) := by
    have hself : G.map (homOfLE (show (d : EInt) ≤ (d : EInt) from le_rfl)) =
        𝟙 (G.obj (d : EInt)) := G.map_id (d : EInt)
    simpa only [hself] using hNat
  have hPath :
      H.map (homOfLE (show ((a + d : ℤ) : EInt) ≤ ((b + d : ℤ) : EInt)
        by simpa using add_le_add_right hab d)) ≫
        H.map (homOfLE (show ((b + d : ℤ) : EInt) ≤ (t : EInt)
          by simpa using hupper)) =
      H.map (homOfLE (show ((a + d : ℤ) : EInt) ≤ (s : EInt) by simpa using hleft)) ≫
        H.map (homOfLE (show (s : EInt) ≤ (t : EInt) by simpa using hst)) :=
    (H.map_comp _ _).symm.trans
      ((H.congr_map (Subsingleton.elim _ _)).trans (H.map_comp _ _))
  dsimp only [rawIntervalMultiply]
  rw [← Category.assoc, hNat', Category.assoc,
    ← Category.assoc (H.map _), hPath]
  simp only [Category.assoc, intervalComplexπ, cokernel.condition, comp_zero]

/-- The raw interval product kills the lower filtration piece in its second input.
The inequality `b+c≤s` puts that product inside the denominator of the output interval. -/
theorem rawIntervalMultiply_right_zero
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (b c d s t : ℤ) (hcd : c ≤ d) (hst : s ≤ t)
    (hright : b + c ≤ s) (hupper : b + d ≤ t) :
    HomologicalComplex.tensorHom (𝟙 (F.obj (b : EInt)))
        (G.map (homOfLE (show (c : EInt) ≤ (d : EInt) by simpa using hcd))) ≫
      rawIntervalMultiply F G H hMonoH μ hμ b d s t hst hupper = 0 := by
  have hNat := finiteMultiply_naturality F G H hMonoH μ hμ b c b d le_rfl hcd
  have hNat' : HomologicalComplex.tensorHom (𝟙 (F.obj (b : EInt)))
      (G.map (homOfLE (show (c : EInt) ≤ (d : EInt) by simpa using hcd))) ≫
        finiteMultiply F G H hMonoH μ hμ b d =
      finiteMultiply F G H hMonoH μ hμ b c ≫
        H.map (homOfLE (show ((b + c : ℤ) : EInt) ≤ ((b + d : ℤ) : EInt)
          by simpa using add_le_add_left hcd b)) := by
    have hself : F.map (homOfLE (show (b : EInt) ≤ (b : EInt) from le_rfl)) =
        𝟙 (F.obj (b : EInt)) := F.map_id (b : EInt)
    simpa only [hself] using hNat
  have hPath :
      H.map (homOfLE (show ((b + c : ℤ) : EInt) ≤ ((b + d : ℤ) : EInt)
        by simpa using add_le_add_left hcd b)) ≫
        H.map (homOfLE (show ((b + d : ℤ) : EInt) ≤ (t : EInt)
          by simpa using hupper)) =
      H.map (homOfLE (show ((b + c : ℤ) : EInt) ≤ (s : EInt) by simpa using hright)) ≫
        H.map (homOfLE (show (s : EInt) ≤ (t : EInt) by simpa using hst)) :=
    (H.map_comp _ _).symm.trans
      ((H.congr_map (Subsingleton.elim _ _)).trans (H.map_comp _ _))
  dsimp only [rawIntervalMultiply]
  rw [← Category.assoc, hNat', Category.assoc,
    ← Category.assoc (H.map _), hPath]
  simp only [Category.assoc, intervalComplexπ, cokernel.condition, comp_zero]

/-- The degree component of the raw interval multiplication is obtained from the corresponding
native tensor summand and the component of its genuine chain map. -/
def rawIntervalComponent
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (b d s t : ℤ) (hst : s ≤ t) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (F.obj (b : EInt)).X n ⊗ (G.obj (d : EInt)).X m ⟶
      (intervalComplex H s t hst).X k :=
  HomologicalComplex.ιTensorObj (F.obj (b : EInt)) (G.obj (d : EInt)) n m k hnm ≫
    (rawIntervalMultiply F G H hMonoH μ hμ b d s t hst hupper).f k

/-- The raw degree component annihilates the lower filtration inclusion in the first input.
The proof is the degree component of the zero chain-map product, using the native tensor map. -/
theorem rawIntervalComponent_left_zero
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b d s t : ℤ) (hab : a ≤ b) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    ((F.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))).f n ⊗ₘ
        𝟙 ((G.obj (d : EInt)).X m)) ≫
      rawIntervalComponent F G H hMonoH μ hμ b d s t hst hupper n m k hnm = 0 := by
  let f := F.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))
  let P := rawIntervalMultiply F G H hMonoH μ hμ b d s t hst hupper
  have hZero : (HomologicalComplex.tensorHom f (𝟙 (G.obj (d : EInt)))).f k ≫ P.f k = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      HomologicalComplex.congr_hom
        (rawIntervalMultiply_left_zero F G H hMonoH μ hμ a b d s t hab hst hleft hupper) k
  have hI := iota_tensorHom_local f (𝟙 (G.obj (d : EInt))) n m k hnm
  simp only [HomologicalComplex.id_f] at hI
  dsimp only [rawIntervalComponent]
  change (f.f n ⊗ₘ 𝟙 ((G.obj (d : EInt)).X m)) ≫
    (HomologicalComplex.ιTensorObj (F.obj (b : EInt)) (G.obj (d : EInt)) n m k hnm ≫ P.f k) = 0
  rw [← Category.assoc, ← hI, Category.assoc, hZero, comp_zero]

/-- The raw degree component annihilates the lower filtration inclusion in the second input. -/
theorem rawIntervalComponent_right_zero
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (b c d s t : ℤ) (hcd : c ≤ d) (hst : s ≤ t)
    (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (𝟙 ((F.obj (b : EInt)).X n) ⊗ₘ
        (G.map (homOfLE (show (c : EInt) ≤ (d : EInt) by simpa using hcd))).f m) ≫
      rawIntervalComponent F G H hMonoH μ hμ b d s t hst hupper n m k hnm = 0 := by
  let g := G.map (homOfLE (show (c : EInt) ≤ (d : EInt) by simpa using hcd))
  let P := rawIntervalMultiply F G H hMonoH μ hμ b d s t hst hupper
  have hZero : (HomologicalComplex.tensorHom (𝟙 (F.obj (b : EInt))) g).f k ≫ P.f k = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      HomologicalComplex.congr_hom
        (rawIntervalMultiply_right_zero F G H hMonoH μ hμ b c d s t hcd hst hright hupper) k
  have hI := iota_tensorHom_local (𝟙 (F.obj (b : EInt))) g n m k hnm
  simp only [HomologicalComplex.id_f] at hI
  dsimp only [rawIntervalComponent]
  change (𝟙 ((F.obj (b : EInt)).X n) ⊗ₘ g.f m) ≫
    (HomologicalComplex.ιTensorObj (F.obj (b : EInt)) (G.obj (d : EInt)) n m k hnm ≫ P.f k) = 0
  rw [← Category.assoc, ← hI, Category.assoc, hZero, comp_zero]

variable [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]

/-- Increasing the lower and upper cuts gives the canonical chain map between the two
relative complexes, induced by the commuting square of filtration inclusions. -/
def intervalComplexMap (J : EInt ⥤ CochainComplex C ℤ)
    (a b a' b' : ℤ) (hab : a ≤ b) (hab' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') :
    intervalComplex J a b hab ⟶ intervalComplex J a' b' hab' :=
  (intervalQuotientFunctor J).map (ComposableArrows.homMk₁
    (F := ComposableArrows.mk₁
      (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab)))
    (G := ComposableArrows.mk₁
      (homOfLE (show (a' : EInt) ≤ (b' : EInt) by simpa using hab')))
    (homOfLE (show (a : EInt) ≤ (a' : EInt) by simpa using ha))
    (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb))
    (Subsingleton.elim _ _))

/-- The chain-map quotient projection commutes with the upper endpoint map. -/
@[reassoc]
theorem intervalComplexπ_map (J : EInt ⥤ CochainComplex C ℤ)
    (a b a' b' : ℤ) (hab : a ≤ b) (hab' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') :
    intervalComplexπ J a b hab ≫ intervalComplexMap J a b a' b' hab hab' ha hb =
      J.map (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb)) ≫
        intervalComplexπ J a' b' hab' :=
  intervalQuotientFunctor_π_map J (ComposableArrows.homMk₁
    (F := ComposableArrows.mk₁
      (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab)))
    (G := ComposableArrows.mk₁
      (homOfLE (show (a' : EInt) ≤ (b' : EInt) by simpa using hab')))
    (homOfLE (show (a : EInt) ≤ (a' : EInt) by simpa using ha))
    (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb))
    (Subsingleton.elim _ _))

/-- The raw chain product is natural under increasing input upper cuts and both output
endpoints. This follows before input quotient descent from finite-cut multiplication and
the canonical quotient-projection square. -/
theorem rawIntervalMultiply_naturality
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (b d s t b' d' s' t' : ℤ) (hst : s ≤ t) (hst' : s' ≤ t')
    (hupper : b + d ≤ t) (hupper' : b' + d' ≤ t')
    (hb : b ≤ b') (hd : d ≤ d') (hs : s ≤ s') (ht : t ≤ t') :
    HomologicalComplex.tensorHom
        (F.map (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb)))
        (G.map (homOfLE (show (d : EInt) ≤ (d' : EInt) by simpa using hd))) ≫
      rawIntervalMultiply F G H hMonoH μ hμ b' d' s' t' hst' hupper' =
    rawIntervalMultiply F G H hMonoH μ hμ b d s t hst hupper ≫
      intervalComplexMap H s t s' t' hst hst' hs ht := by
  let f := F.map (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb))
  let g := G.map (homOfLE (show (d : EInt) ≤ (d' : EInt) by simpa using hd))
  let u := H.map (homOfLE (show ((b + d : ℤ) : EInt) ≤ (t : EInt)
    by simpa using hupper))
  let u' := H.map (homOfLE (show ((b' + d' : ℤ) : EInt) ≤ (t' : EInt)
    by simpa using hupper'))
  let v := H.map (homOfLE (show ((b + d : ℤ) : EInt) ≤ ((b' + d' : ℤ) : EInt)
    by simpa using add_le_add hb hd))
  let w := H.map (homOfLE (show (t : EInt) ≤ (t' : EInt) by simpa using ht))
  have hMul : HomologicalComplex.tensorHom f g ≫
      finiteMultiply F G H hMonoH μ hμ b' d' =
    finiteMultiply F G H hMonoH μ hμ b d ≫ v :=
    finiteMultiply_naturality F G H hMonoH μ hμ b d b' d' hb hd
  have hPath : v ≫ u' = u ≫ w :=
    (H.map_comp _ _).symm.trans
      ((H.congr_map (Subsingleton.elim _ _)).trans (H.map_comp _ _))
  have hπ := intervalComplexπ_map H s t s' t' hst hst' hs ht
  calc
    _ = finiteMultiply F G H hMonoH μ hμ b d ≫ v ≫ u' ≫
        intervalComplexπ H s' t' hst' := by
      simpa only [rawIntervalMultiply, Category.assoc] using
        congrArg (fun q => q ≫ u' ≫ intervalComplexπ H s' t' hst') hMul
    _ = finiteMultiply F G H hMonoH μ hμ b d ≫ u ≫ w ≫
        intervalComplexπ H s' t' hst' := by
      simpa only [Category.assoc] using
        congrArg (fun q => finiteMultiply F G H hMonoH μ hμ b d ≫ q ≫
          intervalComplexπ H s' t' hst') hPath
    _ = finiteMultiply F G H hMonoH μ hμ b d ≫ u ≫ intervalComplexπ H s t hst ≫
        intervalComplexMap H s t s' t' hst hst' hs ht := by
      rw [← hπ]
    _ = _ := by
      simp only [rawIntervalMultiply, u, Category.assoc]

/-- The raw degree products commute with upper input maps and the output interval map.
This is the component equation of the proved raw chain-map naturality square. -/
theorem rawIntervalComponent_naturality
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (b d s t b' d' s' t' : ℤ) (hst : s ≤ t) (hst' : s' ≤ t')
    (hupper : b + d ≤ t) (hupper' : b' + d' ≤ t')
    (hb : b ≤ b') (hd : d ≤ d') (hs : s ≤ s') (ht : t ≤ t')
    (n m k : ℤ) (hnm : n + m = k) :
    ((F.map (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb))).f n ⊗ₘ
        (G.map (homOfLE (show (d : EInt) ≤ (d' : EInt) by simpa using hd))).f m) ≫
      rawIntervalComponent F G H hMonoH μ hμ b' d' s' t' hst' hupper' n m k hnm =
    rawIntervalComponent F G H hMonoH μ hμ b d s t hst hupper n m k hnm ≫
      (intervalComplexMap H s t s' t' hst hst' hs ht).f k := by
  let f := F.map (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb))
  let g := G.map (homOfLE (show (d : EInt) ≤ (d' : EInt) by simpa using hd))
  let P := rawIntervalMultiply F G H hMonoH μ hμ b d s t hst hupper
  let P' := rawIntervalMultiply F G H hMonoH μ hμ b' d' s' t' hst' hupper'
  let q := intervalComplexMap H s t s' t' hst hst' hs ht
  have hc : (HomologicalComplex.tensorHom f g).f k ≫ P'.f k = P.f k ≫ q.f k := by
    simpa only [HomologicalComplex.comp_f] using
      HomologicalComplex.congr_hom
        (rawIntervalMultiply_naturality F G H hMonoH μ hμ
          b d s t b' d' s' t' hst hst' hupper hupper' hb hd hs ht) k
  have hi := iota_tensorHom_local f g n m k hnm
  dsimp only [rawIntervalComponent]
  change (f.f n ⊗ₘ g.f m) ≫
      (HomologicalComplex.ιTensorObj (F.obj (b' : EInt)) (G.obj (d' : EInt)) n m k hnm ≫
        P'.f k) =
    (HomologicalComplex.ιTensorObj (F.obj (b : EInt)) (G.obj (d : EInt)) n m k hnm ≫
      P.f k) ≫ q.f k
  rw [← Category.assoc, ← hi, Category.assoc, hc, Category.assoc]

/-- The two input-denominator maps jointly annihilate the raw degree component.
Their binary coproduct is the relation map used by the canonical tensor-cokernel descent. -/
theorem rawIntervalComponent_relation
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    coprod.desc
        (((F.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))).f n) ▷
          ((G.obj (d : EInt)).X m))
        (((F.obj (b : EInt)).X n) ◁
          ((G.map (homOfLE (show (c : EInt) ≤ (d : EInt) by simpa using hcd))).f m)) ≫
      rawIntervalComponent F G H hMonoH μ hμ b d s t hst hupper n m k hnm = 0 := by
  apply coprod.hom_ext
  · simp only [← Category.assoc, coprod.inl_desc, comp_zero]
    simpa only [tensorHom_id] using
      rawIntervalComponent_left_zero F G H hMonoH μ hμ
        a b d s t hab hst hleft hupper n m k hnm
  · simp only [← Category.assoc, coprod.inr_desc, comp_zero]
    simpa only [id_tensorHom] using
      rawIntervalComponent_right_zero F G H hMonoH μ hμ
        b c d s t hcd hst hright hupper n m k hnm

end CategoryTheory.Abelian.SpectralObject
