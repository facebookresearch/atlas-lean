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
# Products induced by multiplication of filtered cochain complexes

A multiplication of the total complexes is a genuine cochain map. Filtration preservation
means that the product of the pieces at `a,b` has zero image in the quotient by the piece at
`a+b`. The monomorphic filtration inclusion then gives a unique chain-map product at finite
cuts. Its naturality follows from the total multiplication and the monicity of the inclusions.

The tensor complexes need only exist for the specified filtration pieces and total objects.
The multiplication itself, rather than an assumed interval pairing or boundary identity, is
the input to the construction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Prod

universe u v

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

private lemma epi_tensorHom_from_cokernel_presentations
    {A B D E : C} (f : A ⟶ B) (g : D ⟶ E) [Epi f] [Epi g] : Epi (f ⊗ₘ g) := by
  let c₁ : CokernelCofork (kernel.ι f) := CokernelCofork.ofπ f (kernel.condition f)
  let c₂ : CokernelCofork (kernel.ι g) := CokernelCofork.ofπ g (kernel.condition g)
  have h₁ : IsColimit c₁ :=
    Abelian.epiIsCokernelOfKernel
      (KernelFork.ofι (kernel.ι f) (kernel.condition f)) (kernelIsKernel f)
  have h₂ : IsColimit c₂ :=
    Abelian.epiIsCokernelOfKernel
      (KernelFork.ofι (kernel.ι g) (kernel.condition g)) (kernelIsKernel g)
  exact CokernelCofork.epi_tensor_π c₁ h₁ c₂ h₂

private lemma epi_intervalComplex_component_projection
    (J : EInt ⥤ CochainComplex C ℤ) (a b : ℤ) (hab : a ≤ b) (n : ℤ) :
    Epi ((intervalComplexπ J a b hab).f n) :=
  Cofork.IsColimit.epi (intervalComponentIsColimit J a b hab n)

private def differentialLift
    (J : EInt ⥤ CochainComplex C ℤ)
    (hMonoJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (a b : ℤ) (hab : a ≤ b) (n : ℤ) {T : C}
    (x : T ⟶ (J.obj (b : EInt)).X n)
    (hx : (x ≫ (intervalComplexπ J a b hab).f n) ≫
      (intervalComplex J a b hab).d n (n + 1) = 0) :
    { z : T ⟶ (J.obj (a : EInt)).X (n + 1) //
      z ≫ (J.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))).f (n + 1) =
        x ≫ (J.obj (b : EInt)).d n (n + 1) } := by
  let i := J.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))
  let π := intervalComplexπ J a b hab
  let _ : Mono i := hMonoJ _
  have hzero : (x ≫ (J.obj (b : EInt)).d n (n + 1)) ≫ π.f (n + 1) = 0 := by
    calc
      _ = x ≫ ((J.obj (b : EInt)).d n (n + 1) ≫ π.f (n + 1)) := Category.assoc _ _ _
      _ = x ≫ (π.f n ≫ (intervalComplex J a b hab).d n (n + 1)) :=
        congrArg (fun q => x ≫ q) (π.comm n (n + 1)).symm
      _ = _ := (Category.assoc _ _ _).symm.trans hx
  let hKer := Abelian.monoIsKernelOfCokernel
    (intervalComponentCofork J a b hab (n + 1))
    (intervalComponentIsColimit J a b hab (n + 1))
  exact KernelFork.IsLimit.lift' hKer (x ≫ (J.obj (b : EInt)).d n (n + 1)) hzero

private lemma liftedDifferential_closed
    (J : EInt ⥤ CochainComplex C ℤ)
    (hMonoJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (a b : ℤ) (hab : a ≤ b) (n : ℤ) {T : C}
    (x : T ⟶ (J.obj (b : EInt)).X n)
    (z : T ⟶ (J.obj (a : EInt)).X (n + 1))
    (hz : z ≫ (J.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))).f (n + 1) =
      x ≫ (J.obj (b : EInt)).d n (n + 1)) :
    z ≫ (J.obj (a : EInt)).d (n + 1) (n + 1 + 1) = 0 := by
  let i := J.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))
  let _ : Mono i := hMonoJ _
  apply (cancel_mono (i.f (n + 1 + 1))).1
  rw [Category.assoc, ← i.comm, ← Category.assoc, hz, Category.assoc,
    HomologicalComplex.d_comp_d, comp_zero, zero_comp]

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

/-- Pairing two relative cocycles gives a relative cocycle. This follows from the proved
quotient Leibniz law, since both input differentials vanish on their cycle objects. -/
theorem intervalComponentProduct_cycles_d
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (((intervalComplex F a b hab).iCycles n ⊗ₘ (intervalComplex G c d hcd).iCycles m) ≫
        intervalComponentProduct F G H hMonoH μ hμ a b c d s t
          hab hcd hst hleft hright hupper n m k hnm) ≫
      (intervalComplex H s t hst).d k (k + 1) = 0 := by
  let K := intervalComplex F a b hab
  let L := intervalComplex G c d hcd
  have h1 : (K.iCycles n ⊗ₘ L.iCycles m) ≫
      (K.d n (n + 1) ⊗ₘ 𝟙 (L.X m)) = 0 := by
    rw [tensorHom_comp_tensorHom, K.iCycles_d n (n + 1)]
    simp
  have h2 : (K.iCycles n ⊗ₘ L.iCycles m) ≫
      (𝟙 (K.X n) ⊗ₘ L.d m (m + 1)) = 0 := by
    rw [tensorHom_comp_tensorHom, L.iCycles_d m (m + 1)]
    simp
  dsimp only [K, L] at h1 h2
  rw [Category.assoc, intervalComponentProduct_leibniz,
    Preadditive.comp_add, Preadditive.comp_zsmul]
  simp only [← Category.assoc, h1, h2, zero_comp, zero_add, smul_zero]

/-- The product on the two relative cycle objects, defined by the kernel universal property
of the output cycle object and the derived cocycle equation. -/
def intervalCyclesProduct
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (intervalComplex F a b hab).cycles n ⊗ (intervalComplex G c d hcd).cycles m ⟶
      (intervalComplex H s t hst).cycles k :=
  (intervalComplex H s t hst).liftCycles
    (((intervalComplex F a b hab).iCycles n ⊗ₘ (intervalComplex G c d hcd).iCycles m) ≫
      intervalComponentProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm)
    (k + 1) (by simp)
    (intervalComponentProduct_cycles_d F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm)

/-- Including the constructed output cycle recovers multiplication on the input cocycles. -/
@[reassoc]
theorem intervalCyclesProduct_i
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm ≫ (intervalComplex H s t hst).iCycles k =
      ((intervalComplex F a b hab).iCycles n ⊗ₘ (intervalComplex G c d hcd).iCycles m) ≫
        intervalComponentProduct F G H hMonoH μ hμ a b c d s t
          hab hcd hst hleft hright hupper n m k hnm :=
  (intervalComplex H s t hst).liftCycles_i _ _ (by simp) _

/-- Pairing a boundary in the first input with a cocycle gives the boundary of the product
of its preceding-degree representative with that cocycle. -/
theorem intervalCyclesProduct_left_boundary
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    ((intervalComplex F a b hab).toCycles (n - 1) n ⊗ₘ
        𝟙 ((intervalComplex G c d hcd).cycles m)) ≫
      intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm =
    (𝟙 ((intervalComplex F a b hab).X (n - 1)) ⊗ₘ
        (intervalComplex G c d hcd).iCycles m) ≫
      intervalComponentProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper (n - 1) m (k - 1) (by omega) ≫
      (intervalComplex H s t hst).toCycles (k - 1) k := by
  let K := intervalComplex F a b hab
  let L := intervalComplex G c d hcd
  let M := intervalComplex H s t hst
  let p (i j l : ℤ) (hij : i + j = l) :=
    intervalComponentProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper i j l hij
  have hLeib : p (n - 1) m (k - 1) (by omega) ≫ M.d (k - 1) k =
      (K.d (n - 1) n ⊗ₘ 𝟙 (L.X m)) ≫ p n m k hnm +
        ((n - 1).negOnePow : ℤ) •
          ((𝟙 (K.X (n - 1)) ⊗ₘ L.d m (m + 1)) ≫
            p (n - 1) (m + 1) k (by omega)) := by
    have aux (i j l l' : ℤ) (hij : i + 1 = j) (hll : l + 1 = l')
        (hil : i + m = l) :
        p i m l hil ≫ M.d l l' =
          (K.d i j ⊗ₘ 𝟙 (L.X m)) ≫ p j m l' (by omega) +
            (i.negOnePow : ℤ) •
              ((𝟙 (K.X i) ⊗ₘ L.d m (m + 1)) ≫ p i (m + 1) l' (by omega)) := by
      subst j
      subst l'
      exact intervalComponentProduct_leibniz F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper i m l hil
    exact aux (n - 1) n (k - 1) k (sub_add_cancel n 1) (sub_add_cancel k 1) (by omega)
  have hkill : (𝟙 (K.X (n - 1)) ⊗ₘ L.iCycles m) ≫
      (𝟙 (K.X (n - 1)) ⊗ₘ L.d m (m + 1)) = 0 := by
    rw [tensorHom_comp_tensorHom, L.iCycles_d m (m + 1)]
    simp
  have hEq := congrArg (fun q => (𝟙 (K.X (n - 1)) ⊗ₘ L.iCycles m) ≫ q) hLeib
  rw [Preadditive.comp_add, Preadditive.comp_zsmul] at hEq
  simp only [← Category.assoc, hkill, zero_comp, smul_zero, add_zero,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id] at hEq
  apply (cancel_mono (M.iCycles k)).1
  rw [Category.assoc, intervalCyclesProduct_i]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, K.toCycles_i,
    Category.id_comp, Category.comp_id]
  rw [Category.assoc, M.toCycles_i]
  simpa only [p, K, L, M, HomologicalComplex.toCycles_i] using hEq.symm

/-- The left input-boundary relation vanishes after projecting the constructed output cycle
to homology, because the preceding lemma identifies it with an output boundary. -/
theorem intervalCyclesProduct_left_homology_zero
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (((intervalComplex F a b hab).toCycles (n - 1) n ⊗ₘ
        𝟙 ((intervalComplex G c d hcd).cycles m)) ≫
      intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm) ≫
      (intervalComplex H s t hst).homologyπ k = 0 := by
  rw [intervalCyclesProduct_left_boundary]
  simp only [Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]

/-- The product with a second-factor boundary, multiplied by the unit sign `(-1)^n`, is an
output boundary. This is the second summand of the proved quotient Leibniz rule. -/
theorem intervalCyclesProduct_right_boundary
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (n.negOnePow : ℤ) •
      (((𝟙 ((intervalComplex F a b hab).cycles n) ⊗ₘ
          (intervalComplex G c d hcd).toCycles (m - 1) m)) ≫
        intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
          hab hcd hst hleft hright hupper n m k hnm) =
    ((intervalComplex F a b hab).iCycles n ⊗ₘ
        𝟙 ((intervalComplex G c d hcd).X (m - 1))) ≫
      intervalComponentProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n (m - 1) (k - 1) (by omega) ≫
      (intervalComplex H s t hst).toCycles (k - 1) k := by
  let K := intervalComplex F a b hab
  let L := intervalComplex G c d hcd
  let M := intervalComplex H s t hst
  let p (i j l : ℤ) (hij : i + j = l) :=
    intervalComponentProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper i j l hij
  have hLeib : p n (m - 1) (k - 1) (by omega) ≫ M.d (k - 1) k =
      (K.d n (n + 1) ⊗ₘ 𝟙 (L.X (m - 1))) ≫ p (n + 1) (m - 1) k (by omega) +
        (n.negOnePow : ℤ) •
          ((𝟙 (K.X n) ⊗ₘ L.d (m - 1) m) ≫ p n m k hnm) := by
    have aux (j j' l l' : ℤ) (hjj : j + 1 = j') (hll : l + 1 = l')
        (hnj : n + j = l) :
        p n j l hnj ≫ M.d l l' =
          (K.d n (n + 1) ⊗ₘ 𝟙 (L.X j)) ≫ p (n + 1) j l' (by omega) +
            (n.negOnePow : ℤ) •
              ((𝟙 (K.X n) ⊗ₘ L.d j j') ≫ p n j' l' (by omega)) := by
      subst j'
      subst l'
      exact intervalComponentProduct_leibniz F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n j l hnj
    exact aux (m - 1) m (k - 1) k (sub_add_cancel m 1) (sub_add_cancel k 1) (by omega)
  have hkill : (K.iCycles n ⊗ₘ 𝟙 (L.X (m - 1))) ≫
      (K.d n (n + 1) ⊗ₘ 𝟙 (L.X (m - 1))) = 0 := by
    rw [tensorHom_comp_tensorHom, K.iCycles_d n (n + 1)]
    simp
  have hEq := congrArg (fun q => (K.iCycles n ⊗ₘ 𝟙 (L.X (m - 1))) ≫ q) hLeib
  rw [Preadditive.comp_add, Preadditive.comp_zsmul] at hEq
  simp only [← Category.assoc, hkill, zero_comp, zero_add,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id] at hEq
  apply (cancel_mono (M.iCycles k)).1
  rw [Preadditive.zsmul_comp, Category.assoc, intervalCyclesProduct_i]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, L.toCycles_i,
    Category.id_comp, Category.comp_id]
  rw [Category.assoc, M.toCycles_i]
  simpa only [p, K, L, M, HomologicalComplex.toCycles_i] using hEq.symm

/-- The second input-boundary relation vanishes in output homology. The unit sign can be
cancelled, so no torsion-freeness or flatness is required. -/
theorem intervalCyclesProduct_right_homology_zero
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (((𝟙 ((intervalComplex F a b hab).cycles n) ⊗ₘ
        (intervalComplex G c d hcd).toCycles (m - 1) m)) ≫
      intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm) ≫
      (intervalComplex H s t hst).homologyπ k = 0 := by
  have h := congrArg (fun q => q ≫ (intervalComplex H s t hst).homologyπ k)
    (intervalCyclesProduct_right_boundary F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm)
  rw [Preadditive.zsmul_comp] at h
  simp only [Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, comp_zero] at h
  let z := (((𝟙 ((intervalComplex F a b hab).cycles n) ⊗ₘ
      (intervalComplex G c d hcd).toCycles (m - 1) m)) ≫
    intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm) ≫
    (intervalComplex H s t hst).homologyπ k
  have hUnit : n.negOnePow • z = 0 := by
    simpa only [z, Units.smul_def, Category.assoc] using h
  have hInv := congrArg (fun q => n.negOnePow⁻¹ • q) hUnit
  simpa only [inv_smul_smul, smul_zero] using hInv

/-- The two boundary-to-cycles relations jointly vanish under the product followed by output
homology projection. This is the relation needed for tensor homology descent. -/
theorem intervalCyclesProduct_homology_relation
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    coprod.desc
        ((intervalComplex F a b hab).toCycles (n - 1) n ▷
          (intervalComplex G c d hcd).cycles m)
        ((intervalComplex F a b hab).cycles n ◁
          (intervalComplex G c d hcd).toCycles (m - 1) m) ≫
      (intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm ≫
          (intervalComplex H s t hst).homologyπ k) = 0 := by
  apply coprod.hom_ext
  · simp only [← Category.assoc, coprod.inl_desc, comp_zero]
    simpa only [tensorHom_id] using
      intervalCyclesProduct_left_homology_zero F G H hMonoH μ hμ
        a b c d s t hab hcd hst hleft hright hupper n m k hnm
  · simp only [← Category.assoc, coprod.inr_desc, comp_zero]
    simpa only [id_tensorHom] using
      intervalCyclesProduct_right_homology_zero F G H hMonoH μ hμ
        a b c d s t hab hcd hst hleft hright hupper n m k hnm

/-- The interval cohomology product constructed from global filtered chain multiplication.
It is the canonical descent of the cycle product through the two homology cokernels.
The input-denominator and boundary relations have been proved from multiplication. -/
def intervalHomologyProduct
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (intervalComplex F a b hab).homology n ⊗ (intervalComplex G c d hcd).homology m ⟶
      (intervalComplex H s t hst).homology k :=
  HomologicalComplex.tensorHomologyDesc
    (intervalComplex F a b hab) (n - 1) n (by simp)
    (intervalComplex G c d hcd) (m - 1) m (by simp)
    (intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm ≫
        (intervalComplex H s t hst).homologyπ k)
    (intervalCyclesProduct_homology_relation F G H hMonoH μ hμ
      a b c d s t hab hcd hst hleft hright hupper n m k hnm)

/-- The product on homology recovers the output homology class of the product of cocycles. -/
@[reassoc]
theorem intervalHomologyProduct_π
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    ((intervalComplex F a b hab).homologyπ n ⊗ₘ
        (intervalComplex G c d hcd).homologyπ m) ≫
      intervalHomologyProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm =
    intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm ≫
        (intervalComplex H s t hst).homologyπ k :=
  HomologicalComplex.tensor_homologyπ_comp_tensorHomologyDesc
    (intervalComplex F a b hab) (n - 1) n (by simp)
    (intervalComplex G c d hcd) (m - 1) m (by simp) _ _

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

/-- The cycle products commute with all endpoint maps, as a consequence of the quotient
component-product square and the kernel universal property of the output cycles. -/
theorem intervalCyclesProduct_naturality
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
    (HomologicalComplex.cyclesMap (intervalComplexMap F a b a' b' hab hab' ha hb) n ⊗ₘ
        HomologicalComplex.cyclesMap (intervalComplexMap G c d c' d' hcd hcd' hc hd) m) ≫
      intervalCyclesProduct F G H hMonoH μ hμ a' b' c' d' s' t'
        hab' hcd' hst' hleft' hright' hupper' n m k hnm =
    intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm ≫
        HomologicalComplex.cyclesMap (intervalComplexMap H s t s' t' hst hst' hs ht) k := by
  apply (cancel_mono ((intervalComplex H s' t' hst').iCycles k)).1
  rw [Category.assoc, intervalCyclesProduct_i]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, HomologicalComplex.cyclesMap_i]
  rw [Category.assoc, HomologicalComplex.cyclesMap_i,
    ← Category.assoc, intervalCyclesProduct_i]
  have h := intervalComponentProduct_naturality F G H hMonoH μ hμ
    a b c d s t a' b' c' d' s' t' hab hcd hst hab' hcd' hst'
      hleft hright hupper hleft' hright' hupper' ha hb hc hd hs ht n m k hnm
  simpa only [← Category.assoc, tensorHom_comp_tensorHom] using
    congrArg
      (fun q : (intervalComplex F a b hab).X n ⊗ (intervalComplex G c d hcd).X m ⟶
          (intervalComplex H s' t' hst').X k =>
        ((intervalComplex F a b hab).iCycles n ⊗ₘ
          (intervalComplex G c d hcd).iCycles m) ≫ q) h

/-- The constructed interval homology products are natural in all endpoint maps.
The proof descends the already-proved cycle square through the two homology cokernels. -/
theorem intervalHomologyProduct_naturality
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
    (HomologicalComplex.homologyMap (intervalComplexMap F a b a' b' hab hab' ha hb) n ⊗ₘ
        HomologicalComplex.homologyMap (intervalComplexMap G c d c' d' hcd hcd' hc hd) m) ≫
      intervalHomologyProduct F G H hMonoH μ hμ a' b' c' d' s' t'
        hab' hcd' hst' hleft' hright' hupper' n m k hnm =
    intervalHomologyProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm ≫
        HomologicalComplex.homologyMap (intervalComplexMap H s t s' t' hst hst' hs ht) k := by
  let K := intervalComplex F a b hab
  let L := intervalComplex G c d hcd
  let K' := intervalComplex F a' b' hab'
  let L' := intervalComplex G c' d' hcd'
  let M := intervalComplex H s t hst
  let M' := intervalComplex H s' t' hst'
  let f := intervalComplexMap F a b a' b' hab hab' ha hb
  let g := intervalComplexMap G c d c' d' hcd hcd' hc hd
  let h := intervalComplexMap H s t s' t' hst hst' hs ht
  let p := intervalHomologyProduct F G H hMonoH μ hμ a b c d s t
    hab hcd hst hleft hright hupper n m k hnm
  let p' := intervalHomologyProduct F G H hMonoH μ hμ a' b' c' d' s' t'
    hab' hcd' hst' hleft' hright' hupper' n m k hnm
  let q := intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
    hab hcd hst hleft hright hupper n m k hnm
  let q' := intervalCyclesProduct F G H hMonoH μ hμ a' b' c' d' s' t'
    hab' hcd' hst' hleft' hright' hupper' n m k hnm
  have hTensor : (K.homologyπ n ⊗ₘ L.homologyπ m) ≫
      (HomologicalComplex.homologyMap f n ⊗ₘ HomologicalComplex.homologyMap g m) =
    (HomologicalComplex.cyclesMap f n ⊗ₘ HomologicalComplex.cyclesMap g m) ≫
      (K'.homologyπ n ⊗ₘ L'.homologyπ m) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      HomologicalComplex.homologyπ_naturality, HomologicalComplex.homologyπ_naturality]
  have hq : (HomologicalComplex.cyclesMap f n ⊗ₘ HomologicalComplex.cyclesMap g m) ≫ q' =
      q ≫ HomologicalComplex.cyclesMap h k :=
    intervalCyclesProduct_naturality F G H hMonoH μ hμ
      a b c d s t a' b' c' d' s' t' hab hcd hst hab' hcd' hst'
      hleft hright hupper hleft' hright' hupper' ha hb hc hd hs ht n m k hnm
  have hp : (K.homologyπ n ⊗ₘ L.homologyπ m) ≫ p = q ≫ M.homologyπ k :=
    intervalHomologyProduct_π F G H hMonoH μ hμ
      a b c d s t hab hcd hst hleft hright hupper n m k hnm
  have hp' : (K'.homologyπ n ⊗ₘ L'.homologyπ m) ≫ p' = q' ≫ M'.homologyπ k :=
    intervalHomologyProduct_π F G H hMonoH μ hμ
      a' b' c' d' s' t' hab' hcd' hst' hleft' hright' hupper' n m k hnm
  apply HomologicalComplex.tensor_homologyπ_hom_ext
    K (n - 1) n (by simp) L (m - 1) m (by simp)
  calc
    _ = ((K.homologyπ n ⊗ₘ L.homologyπ m) ≫
        (HomologicalComplex.homologyMap f n ⊗ₘ HomologicalComplex.homologyMap g m)) ≫ p' :=
      (Category.assoc _ _ _).symm
    _ = ((HomologicalComplex.cyclesMap f n ⊗ₘ HomologicalComplex.cyclesMap g m) ≫
        (K'.homologyπ n ⊗ₘ L'.homologyπ m)) ≫ p' := congrArg (fun z => z ≫ p') hTensor
    _ = (HomologicalComplex.cyclesMap f n ⊗ₘ HomologicalComplex.cyclesMap g m) ≫
        (q' ≫ M'.homologyπ k) := by rw [Category.assoc, hp']
    _ = (q ≫ HomologicalComplex.cyclesMap h k) ≫ M'.homologyπ k := by
      rw [← Category.assoc, hq]
    _ = q ≫ (M.homologyπ k ≫ HomologicalComplex.homologyMap h k) := by
      rw [Category.assoc, ← HomologicalComplex.homologyπ_naturality]
    _ = ((K.homologyπ n ⊗ₘ L.homologyπ m) ≫ p) ≫ HomologicalComplex.homologyMap h k := by
      rw [← Category.assoc, ← hp]
    _ = _ := Category.assoc _ _ _

private lemma intervalBoundary_representative
    (J : EInt ⥤ CochainComplex C ℤ)
    (hMonoJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (a₀ a₁ a₂ : ℤ) (ha₀₁ : a₀ ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (n : ℤ) {T : C}
    (x : T ⟶ (J.obj (a₂ : EInt)).X n)
    (dx : T ⟶ (J.obj (a₁ : EInt)).X (n + 1))
    (hx : (x ≫ (intervalComplexπ J a₁ a₂ ha₁₂).f n) ≫
      (intervalComplex J a₁ a₂ ha₁₂).d n (n + 1) = 0)
    (hdx : dx ≫ (J.obj (a₁ : EInt)).d (n + 1) (n + 1 + 1) = 0)
    (hz : dx ≫ (J.map (homOfLE (show (a₁ : EInt) ≤ (a₂ : EInt)
      by simpa using ha₁₂))).f (n + 1) = x ≫ (J.obj (a₂ : EInt)).d n (n + 1)) :
    ((intervalComplex J a₁ a₂ ha₁₂).liftCycles
      (x ≫ (intervalComplexπ J a₁ a₂ ha₁₂).f n) (n + 1) (by simp) hx ≫
        (intervalComplex J a₁ a₂ ha₁₂).homologyπ n) ≫
      (ofMonicComplexDiagram J hMonoJ).intervalδ n (n + 1) a₀ a₁ a₂ ha₀₁ ha₁₂ rfl =
    (intervalComplex J a₀ a₁ ha₀₁).liftCycles
      (dx ≫ (intervalComplexπ J a₀ a₁ ha₀₁).f (n + 1)) (n + 1 + 1) (by simp) (by
        rw [Category.assoc, (intervalComplexπ J a₀ a₁ ha₀₁).comm,
          ← Category.assoc, hdx, zero_comp]) ≫
      (intervalComplex J a₀ a₁ ha₀₁).homologyπ (n + 1) := by
  let f := homOfLE (show (a₀ : EInt) ≤ (a₁ : EInt) by simpa using ha₀₁)
  let g := homOfLE (show (a₁ : EInt) ≤ (a₂ : EInt) by simpa using ha₁₂)
  let S := intervalQuotientSequence J (ComposableArrows.mk₂ f g)
  have hS : S.ShortExact :=
    intervalQuotientSequence_shortExact J hMonoJ (ComposableArrows.mk₂ f g)
  let π₁ : J.obj (a₁ : EInt) ⟶ S.X₁ := intervalComplexπ J a₀ a₁ ha₀₁
  let π₂ : J.obj (a₂ : EInt) ⟶ S.X₂ := intervalComplexπ J a₀ a₂ (ha₀₁.trans ha₁₂)
  let π₃ : J.obj (a₂ : EInt) ⟶ S.X₃ := intervalComplexπ J a₁ a₂ ha₁₂
  have hπ₂ : π₂ ≫ S.g = π₃ := by
    change cokernel.π (J.map (f ≫ g)) ≫
      cokernel.map (J.map (f ≫ g)) (J.map g) (J.map f) (𝟙 _)
        (by rw [Category.comp_id, J.map_comp]) = cokernel.π (J.map g)
    simp only [cokernel.map, cokernel.π_desc, Category.id_comp]
  have hπ₁ : π₁ ≫ S.f = J.map g ≫ π₂ := by
    change cokernel.π (J.map f) ≫
      cokernel.map (J.map f) (J.map (f ≫ g)) (𝟙 _) (J.map g)
        (by rw [Category.id_comp, J.map_comp]) =
        J.map g ≫ cokernel.π (J.map (f ≫ g))
    exact cokernel.π_desc _ _ _
  have h₂ : (x ≫ π₂.f n) ≫ S.g.f n = x ≫ π₃.f n := by
    have h : π₂.f n ≫ S.g.f n = π₃.f n := by
      exact (HomologicalComplex.comp_f π₂ S.g n).symm.trans
        (HomologicalComplex.congr_hom hπ₂ n)
    exact (Category.assoc _ _ _).trans (congrArg (fun q => x ≫ q) h)
  have h₁ : (dx ≫ π₁.f (n + 1)) ≫ S.f.f (n + 1) =
      (x ≫ π₂.f n) ≫ S.X₂.d n (n + 1) := by
    have h : π₁.f (n + 1) ≫ S.f.f (n + 1) =
        (J.map g).f (n + 1) ≫ π₂.f (n + 1) := by
      exact (HomologicalComplex.comp_f π₁ S.f (n + 1)).symm.trans
        ((HomologicalComplex.congr_hom hπ₁ (n + 1)).trans
          (HomologicalComplex.comp_f (J.map g) π₂ (n + 1)))
    calc
      _ = dx ≫ (π₁.f (n + 1) ≫ S.f.f (n + 1)) := Category.assoc _ _ _
      _ = dx ≫ ((J.map g).f (n + 1) ≫ π₂.f (n + 1)) := congrArg (fun q => dx ≫ q) h
      _ = (dx ≫ (J.map g).f (n + 1)) ≫ π₂.f (n + 1) := (Category.assoc _ _ _).symm
      _ = (x ≫ (J.obj (a₂ : EInt)).d n (n + 1)) ≫ π₂.f (n + 1) :=
        congrArg (fun q => q ≫ π₂.f (n + 1)) hz
      _ = _ := by rw [Category.assoc, ← π₂.comm, ← Category.assoc]
  have hδ := hS.δ_eq n (n + 1) rfl (x ≫ π₃.f n) hx
    (x ≫ π₂.f n) h₂ (dx ≫ π₁.f (n + 1)) h₁ (n + 1 + 1) (by simp)
  change (S.X₃.liftCycles (x ≫ π₃.f n) (n + 1) (by simp) hx ≫ S.X₃.homologyπ n) ≫
      hS.δ n (n + 1) rfl =
    S.X₁.liftCycles (dx ≫ π₁.f (n + 1)) (n + 1 + 1) (by simp) _ ≫
      S.X₁.homologyπ (n + 1)
  exact (Category.assoc _ _ _).trans hδ

private def cutMultiply
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b t : ℤ) (ht : a + b ≤ t) :
    HomologicalComplex.tensorObj (F.obj (a : EInt)) (G.obj (b : EInt)) ⟶
      H.obj (t : EInt) :=
  finiteMultiply F G H hMonoH μ hμ a b ≫
    H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ (t : EInt) by simpa using ht))

private def cutComponent
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b t : ℤ) (ht : a + b ≤ t) (n m k : ℤ) (hnm : n + m = k) :
    (F.obj (a : EInt)).X n ⊗ (G.obj (b : EInt)).X m ⟶ (H.obj (t : EInt)).X k :=
  HomologicalComplex.ιTensorObj (F.obj (a : EInt)) (G.obj (b : EInt)) n m k hnm ≫
    (cutMultiply F G H hMonoH μ hμ a b t ht).f k

private lemma cutMultiply_naturality
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b t a' b' t' : ℤ) (ht : a + b ≤ t) (ht' : a' + b' ≤ t')
    (ha : a ≤ a') (hb : b ≤ b') (htt' : t ≤ t') :
    HomologicalComplex.tensorHom
        (F.map (homOfLE (show (a : EInt) ≤ (a' : EInt) by simpa using ha)))
        (G.map (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb))) ≫
      cutMultiply F G H hMonoH μ hμ a' b' t' ht' =
    cutMultiply F G H hMonoH μ hμ a b t ht ≫
      H.map (homOfLE (show (t : EInt) ≤ (t' : EInt) by simpa using htt')) := by
  have h := finiteMultiply_naturality F G H hMonoH μ hμ a b a' b' ha hb
  let v := H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ((a' + b' : ℤ) : EInt)
    by simpa using add_le_add ha hb))
  let u := H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ (t : EInt)
    by simpa using ht))
  let u' := H.map (homOfLE (show ((a' + b' : ℤ) : EInt) ≤ (t' : EInt)
    by simpa using ht'))
  let w := H.map (homOfLE (show (t : EInt) ≤ (t' : EInt) by simpa using htt'))
  have hw : v ≫ u' = u ≫ w :=
    (H.map_comp _ _).symm.trans
      ((H.congr_map (Subsingleton.elim _ _)).trans (H.map_comp _ _))
  calc
    _ = (finiteMultiply F G H hMonoH μ hμ a b ≫ v) ≫ u' := by
      simpa only [cutMultiply, Category.assoc] using congrArg (fun z => z ≫ u') h
    _ = finiteMultiply F G H hMonoH μ hμ a b ≫ (u ≫ w) := by
      rw [Category.assoc, hw]
    _ = _ := (Category.assoc _ _ _).symm

private lemma cutComponent_naturality
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b t a' b' t' : ℤ) (ht : a + b ≤ t) (ht' : a' + b' ≤ t')
    (ha : a ≤ a') (hb : b ≤ b') (htt' : t ≤ t')
    (n m k : ℤ) (hnm : n + m = k) :
    ((F.map (homOfLE (show (a : EInt) ≤ (a' : EInt) by simpa using ha))).f n ⊗ₘ
        (G.map (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb))).f m) ≫
      cutComponent F G H hMonoH μ hμ a' b' t' ht' n m k hnm =
    cutComponent F G H hMonoH μ hμ a b t ht n m k hnm ≫
      (H.map (homOfLE (show (t : EInt) ≤ (t' : EInt) by simpa using htt'))).f k := by
  let f := F.map (homOfLE (show (a : EInt) ≤ (a' : EInt) by simpa using ha))
  let g := G.map (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb))
  let w := H.map (homOfLE (show (t : EInt) ≤ (t' : EInt) by simpa using htt'))
  have hc : (HomologicalComplex.tensorHom f g).f k ≫
      (cutMultiply F G H hMonoH μ hμ a' b' t' ht').f k =
    (cutMultiply F G H hMonoH μ hμ a b t ht).f k ≫ w.f k := by
    simpa only [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom
      (cutMultiply_naturality F G H hMonoH μ hμ
        a b t a' b' t' ht ht' ha hb htt') k
  dsimp only [cutComponent]
  rw [← Category.assoc, ← iota_tensorHom_local f g n m k hnm, Category.assoc,
    hc, Category.assoc]

private lemma cutComponent_leibniz
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b t : ℤ) (ht : a + b ≤ t) (n m k : ℤ) (hnm : n + m = k) :
    cutComponent F G H hMonoH μ hμ a b t ht n m k hnm ≫
        (H.obj (t : EInt)).d k (k + 1) =
      ((F.obj (a : EInt)).d n (n + 1) ⊗ₘ 𝟙 ((G.obj (b : EInt)).X m)) ≫
          cutComponent F G H hMonoH μ hμ a b t ht (n + 1) m (k + 1) (by omega) +
        (n.negOnePow : ℤ) •
          ((𝟙 ((F.obj (a : EInt)).X n) ⊗ₘ (G.obj (b : EInt)).d m (m + 1)) ≫
            cutComponent F G H hMonoH μ hμ a b t ht n (m + 1) (k + 1) (by omega)) :=
  tensorChainMap_leibniz (cutMultiply F G H hMonoH μ hμ a b t ht) n m k hnm

private lemma rawIntervalComponent_eq_cut
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b s t : ℤ) (hst : s ≤ t) (ht : a + b ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    rawIntervalComponent F G H hMonoH μ hμ a b s t hst ht n m k hnm =
      cutComponent F G H hMonoH μ hμ a b t ht n m k hnm ≫
        (intervalComplexπ H s t hst).f k := by
  simp only [rawIntervalComponent, rawIntervalMultiply, cutComponent, cutMultiply,
    HomologicalComplex.comp_f, Category.assoc]

/-- In a monoidal abelian category where tensoring preserves coequalizers, relative cocycle
representatives `x : U → F_b^n` and `y : V → G_d^m` multiply to the class of their actual
chain-level product in `H_t/H_s`, for `n+m=k`, `a+d≤s`, `b+c≤s` and `b+d≤t`.
The output cocycle equation and this class formula follow from the constructed quotient and
homology products; they are conclusions rather than additional inputs. -/
theorem intervalHomologyProduct_representative
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) {U V : C}
    (x : U ⟶ (F.obj (b : EInt)).X n) (y : V ⟶ (G.obj (d : EInt)).X m)
    (hx : (x ≫ (intervalComplexπ F a b hab).f n) ≫
      (intervalComplex F a b hab).d n (n + 1) = 0)
    (hy : (y ≫ (intervalComplexπ G c d hcd).f m) ≫
      (intervalComplex G c d hcd).d m (m + 1) = 0) :
    let K := intervalComplex F a b hab
    let L := intervalComplex G c d hcd
    let M := intervalComplex H s t hst
    let lx := K.liftCycles (x ≫ (intervalComplexπ F a b hab).f n) (n + 1) (by simp) hx
    let ly := L.liftCycles (y ≫ (intervalComplexπ G c d hcd).f m) (m + 1) (by simp) hy
    let z := (x ⊗ₘ y) ≫ rawIntervalComponent F G H hMonoH μ hμ b d s t
      hst hupper n m k hnm
    ∃ hz : z ≫ M.d k (k + 1) = 0,
      ((lx ≫ K.homologyπ n) ⊗ₘ (ly ≫ L.homologyπ m)) ≫
          intervalHomologyProduct F G H hMonoH μ hμ a b c d s t
            hab hcd hst hleft hright hupper n m k hnm =
        M.liftCycles z (k + 1) (by simp) hz ≫ M.homologyπ k := by
  dsimp only
  let K := intervalComplex F a b hab
  let L := intervalComplex G c d hcd
  let M := intervalComplex H s t hst
  let lx := K.liftCycles (x ≫ (intervalComplexπ F a b hab).f n) (n + 1) (by simp) hx
  let ly := L.liftCycles (y ≫ (intervalComplexπ G c d hcd).f m) (m + 1) (by simp) hy
  let q := intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
    hab hcd hst hleft hright hupper n m k hnm
  let z := (x ⊗ₘ y) ≫ rawIntervalComponent F G H hMonoH μ hμ b d s t
    hst hupper n m k hnm
  have hzq : ((lx ⊗ₘ ly) ≫ q) ≫ M.iCycles k = z := by
    rw [Category.assoc, intervalCyclesProduct_i, ← Category.assoc,
      tensorHom_comp_tensorHom, K.liftCycles_i, L.liftCycles_i,
      ← tensorHom_comp_tensorHom, Category.assoc, intervalComponentProduct_π]
  have hz : z ≫ M.d k (k + 1) = 0 := by
    rw [← hzq, Category.assoc, M.iCycles_d k (k + 1), comp_zero]
  refine ⟨hz, ?_⟩
  have hlift : (lx ⊗ₘ ly) ≫ q = M.liftCycles z (k + 1) (by simp) hz := by
    apply (cancel_mono (M.iCycles k)).1
    rw [hzq, M.liftCycles_i]
  rw [← tensorHom_comp_tensorHom, Category.assoc, intervalHomologyProduct_π,
    ← Category.assoc, hlift]

private lemma intervalHomologyProduct_boundary_representatives
    (hMonoF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hMonoG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a₀ a₁ a₂ b₀ b₁ b₂ s₀ s₁ s₂ : ℤ)
    (ha₀₁ : a₀ ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb₀₁ : b₀ ≤ b₁) (hb₁₂ : b₁ ≤ b₂)
    (hs₀₁ : s₀ ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (h₂₂ : a₂ + b₂ ≤ s₂) (h₁₂ : a₁ + b₂ ≤ s₁) (h₂₁ : a₂ + b₁ ≤ s₁)
    (h₀₂ : a₀ + b₂ ≤ s₀) (h₁₁ : a₁ + b₁ ≤ s₀) (h₂₀ : a₂ + b₀ ≤ s₀)
    (n m : ℤ) {U V : C}
    (x : U ⟶ (F.obj (a₂ : EInt)).X n) (y : V ⟶ (G.obj (b₂ : EInt)).X m)
    (hx : (x ≫ (intervalComplexπ F a₁ a₂ ha₁₂).f n) ≫
      (intervalComplex F a₁ a₂ ha₁₂).d n (n + 1) = 0)
    (hy : (y ≫ (intervalComplexπ G b₁ b₂ hb₁₂).f m) ≫
      (intervalComplex G b₁ b₂ hb₁₂).d m (m + 1) = 0) :
    let K := intervalComplex F a₁ a₂ ha₁₂
    let L := intervalComplex G b₁ b₂ hb₁₂
    let cx := K.liftCycles (x ≫ (intervalComplexπ F a₁ a₂ ha₁₂).f n)
      (n + 1) (by simp) hx ≫ K.homologyπ n
    let cy := L.liftCycles (y ≫ (intervalComplexπ G b₁ b₂ hb₁₂).f m)
      (m + 1) (by simp) hy ≫ L.homologyπ m
    let p := intervalHomologyProduct F G H hMonoH μ hμ
      a₁ a₂ b₁ b₂ s₁ s₂ ha₁₂ hb₁₂ hs₁₂ h₁₂ h₂₁ h₂₂ n m (n + m) rfl
    let p₁ := intervalHomologyProduct F G H hMonoH μ hμ
      a₀ a₁ b₁ b₂ s₀ s₁ ha₀₁ hb₁₂ hs₀₁ h₀₂ h₁₁ h₁₂ (n + 1) m
        (n + m + 1) (by omega)
    let p₂ := intervalHomologyProduct F G H hMonoH μ hμ
      a₁ a₂ b₀ b₁ s₀ s₁ ha₁₂ hb₀₁ hs₀₁ h₁₁ h₂₀ h₂₁ n (m + 1)
        (n + m + 1) (by omega)
    ((cx ⊗ₘ cy) ≫ p) ≫
        (ofMonicComplexDiagram H hMonoH).intervalδ (n + m) (n + m + 1)
          s₀ s₁ s₂ hs₀₁ hs₁₂ rfl =
      ((cx ≫ (ofMonicComplexDiagram F hMonoF).intervalδ n (n + 1)
          a₀ a₁ a₂ ha₀₁ ha₁₂ rfl) ⊗ₘ cy) ≫ p₁ +
        (n.negOnePow : ℤ) •
          ((cx ⊗ₘ (cy ≫ (ofMonicComplexDiagram G hMonoG).intervalδ m (m + 1)
            b₀ b₁ b₂ hb₀₁ hb₁₂ rfl)) ≫ p₂) := by
  dsimp only
  let K := intervalComplex F a₁ a₂ ha₁₂
  let L := intervalComplex G b₁ b₂ hb₁₂
  let K₀ := intervalComplex F a₀ a₁ ha₀₁
  let L₀ := intervalComplex G b₀ b₁ hb₀₁
  let M := intervalComplex H s₁ s₂ hs₁₂
  let M₀ := intervalComplex H s₀ s₁ hs₀₁
  let dx := differentialLift F hMonoF a₁ a₂ ha₁₂ n x hx
  let dy := differentialLift G hMonoG b₁ b₂ hb₁₂ m y hy
  have hdx : dx.val ≫ (F.obj (a₁ : EInt)).d (n + 1) (n + 1 + 1) = 0 :=
    liftedDifferential_closed F hMonoF a₁ a₂ ha₁₂ n x dx.val dx.property
  have hdy : dy.val ≫ (G.obj (b₁ : EInt)).d (m + 1) (m + 1 + 1) = 0 :=
    liftedDifferential_closed G hMonoG b₁ b₂ hb₁₂ m y dy.val dy.property
  have hx₀ : (dx.val ≫ (intervalComplexπ F a₀ a₁ ha₀₁).f (n + 1)) ≫
      K₀.d (n + 1) (n + 1 + 1) = 0 := by
    rw [Category.assoc, (intervalComplexπ F a₀ a₁ ha₀₁).comm,
      ← Category.assoc, hdx, zero_comp]
  have hy₀ : (dy.val ≫ (intervalComplexπ G b₀ b₁ hb₀₁).f (m + 1)) ≫
      L₀.d (m + 1) (m + 1 + 1) = 0 := by
    rw [Category.assoc, (intervalComplexπ G b₀ b₁ hb₀₁).comm,
      ← Category.assoc, hdy, zero_comp]
  let cx := K.liftCycles (x ≫ (intervalComplexπ F a₁ a₂ ha₁₂).f n)
    (n + 1) (by simp) hx ≫ K.homologyπ n
  let cy := L.liftCycles (y ≫ (intervalComplexπ G b₁ b₂ hb₁₂).f m)
    (m + 1) (by simp) hy ≫ L.homologyπ m
  let cdx := K₀.liftCycles (dx.val ≫ (intervalComplexπ F a₀ a₁ ha₀₁).f (n + 1))
    (n + 1 + 1) (by simp) hx₀ ≫ K₀.homologyπ (n + 1)
  let cdy := L₀.liftCycles (dy.val ≫ (intervalComplexπ G b₀ b₁ hb₀₁).f (m + 1))
    (m + 1 + 1) (by simp) hy₀ ≫ L₀.homologyπ (m + 1)
  have hδx : cx ≫ (ofMonicComplexDiagram F hMonoF).intervalδ n (n + 1)
      a₀ a₁ a₂ ha₀₁ ha₁₂ rfl = cdx :=
    intervalBoundary_representative F hMonoF a₀ a₁ a₂ ha₀₁ ha₁₂ n
      x dx.val hx hdx dx.property
  have hδy : cy ≫ (ofMonicComplexDiagram G hMonoG).intervalδ m (m + 1)
      b₀ b₁ b₂ hb₀₁ hb₁₂ rfl = cdy :=
    intervalBoundary_representative G hMonoG b₀ b₁ b₂ hb₀₁ hb₁₂ m
      y dy.val hy hdy dy.property
  let z := (x ⊗ₘ y) ≫ cutComponent F G H hMonoH μ hμ
    a₂ b₂ s₂ h₂₂ n m (n + m) rfl
  let z₁ := (dx.val ⊗ₘ y) ≫ cutComponent F G H hMonoH μ hμ
    a₁ b₂ s₁ h₁₂ (n + 1) m (n + m + 1) (by omega)
  let z₂ := (x ⊗ₘ dy.val) ≫ cutComponent F G H hMonoH μ hμ
    a₂ b₁ s₁ h₂₁ n (m + 1) (n + m + 1) (by omega)
  let dz := z₁ + (n.negOnePow : ℤ) • z₂
  let iF := F.map (homOfLE (show (a₁ : EInt) ≤ (a₂ : EInt) by simpa using ha₁₂))
  let iG := G.map (homOfLE (show (b₁ : EInt) ≤ (b₂ : EInt) by simpa using hb₁₂))
  let iH := H.map (homOfLE (show (s₁ : EInt) ≤ (s₂ : EInt) by simpa using hs₁₂))
  have hNat₁ : (iF.f (n + 1) ⊗ₘ 𝟙 ((G.obj (b₂ : EInt)).X m)) ≫
      cutComponent F G H hMonoH μ hμ a₂ b₂ s₂ h₂₂
        (n + 1) m (n + m + 1) (by omega) =
    cutComponent F G H hMonoH μ hμ a₁ b₂ s₁ h₁₂
      (n + 1) m (n + m + 1) (by omega) ≫ iH.f (n + m + 1) := by
    have hSelf : G.map (homOfLE (show (b₂ : EInt) ≤ (b₂ : EInt) from le_rfl)) =
        𝟙 (G.obj (b₂ : EInt)) := G.map_id (b₂ : EInt)
    simpa only [hSelf, HomologicalComplex.id_f, iF, iH] using
      cutComponent_naturality F G H hMonoH μ hμ
        a₁ b₂ s₁ a₂ b₂ s₂ h₁₂ h₂₂ ha₁₂ le_rfl hs₁₂
        (n + 1) m (n + m + 1) (by omega)
  have hNat₂ : (𝟙 ((F.obj (a₂ : EInt)).X n) ⊗ₘ iG.f (m + 1)) ≫
      cutComponent F G H hMonoH μ hμ a₂ b₂ s₂ h₂₂
        n (m + 1) (n + m + 1) (by omega) =
    cutComponent F G H hMonoH μ hμ a₂ b₁ s₁ h₂₁
      n (m + 1) (n + m + 1) (by omega) ≫ iH.f (n + m + 1) := by
    have hSelf : F.map (homOfLE (show (a₂ : EInt) ≤ (a₂ : EInt) from le_rfl)) =
        𝟙 (F.obj (a₂ : EInt)) := F.map_id (a₂ : EInt)
    simpa only [hSelf, HomologicalComplex.id_f, iG, iH] using
      cutComponent_naturality F G H hMonoH μ hμ
        a₂ b₁ s₁ a₂ b₂ s₂ h₂₁ h₂₂ le_rfl hb₁₂ hs₁₂
        n (m + 1) (n + m + 1) (by omega)
  have hDeriv₁ : ((x ⊗ₘ y) ≫
      ((F.obj (a₂ : EInt)).d n (n + 1) ⊗ₘ 𝟙 ((G.obj (b₂ : EInt)).X m))) ≫
        cutComponent F G H hMonoH μ hμ a₂ b₂ s₂ h₂₂
          (n + 1) m (n + m + 1) (by omega) = z₁ ≫ iH.f (n + m + 1) := by
    have hTensor : (dx.val ⊗ₘ y) ≫
        (iF.f (n + 1) ⊗ₘ 𝟙 ((G.obj (b₂ : EInt)).X m)) =
      (x ≫ (F.obj (a₂ : EInt)).d n (n + 1)) ⊗ₘ y := by
      rw [tensorHom_comp_tensorHom, Category.comp_id, dx.property]
    calc
      _ = ((x ≫ (F.obj (a₂ : EInt)).d n (n + 1)) ⊗ₘ y) ≫
          cutComponent F G H hMonoH μ hμ a₂ b₂ s₂ h₂₂
            (n + 1) m (n + m + 1) (by omega) := by
        rw [tensorHom_comp_tensorHom, Category.comp_id]
      _ = ((dx.val ⊗ₘ y) ≫
          (iF.f (n + 1) ⊗ₘ 𝟙 ((G.obj (b₂ : EInt)).X m))) ≫
          cutComponent F G H hMonoH μ hμ a₂ b₂ s₂ h₂₂
            (n + 1) m (n + m + 1) (by omega) := by rw [hTensor]
      _ = _ := by rw [Category.assoc, hNat₁, ← Category.assoc]
  have hDeriv₂ : ((x ⊗ₘ y) ≫
      (𝟙 ((F.obj (a₂ : EInt)).X n) ⊗ₘ (G.obj (b₂ : EInt)).d m (m + 1))) ≫
        cutComponent F G H hMonoH μ hμ a₂ b₂ s₂ h₂₂
          n (m + 1) (n + m + 1) (by omega) = z₂ ≫ iH.f (n + m + 1) := by
    have hTensor : (x ⊗ₘ dy.val) ≫
        (𝟙 ((F.obj (a₂ : EInt)).X n) ⊗ₘ iG.f (m + 1)) =
      x ⊗ₘ (y ≫ (G.obj (b₂ : EInt)).d m (m + 1)) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id, dy.property]
    calc
      _ = (x ⊗ₘ (y ≫ (G.obj (b₂ : EInt)).d m (m + 1))) ≫
          cutComponent F G H hMonoH μ hμ a₂ b₂ s₂ h₂₂
            n (m + 1) (n + m + 1) (by omega) := by
        rw [tensorHom_comp_tensorHom, Category.comp_id]
      _ = ((x ⊗ₘ dy.val) ≫
          (𝟙 ((F.obj (a₂ : EInt)).X n) ⊗ₘ iG.f (m + 1))) ≫
          cutComponent F G H hMonoH μ hμ a₂ b₂ s₂ h₂₂
            n (m + 1) (n + m + 1) (by omega) := by rw [hTensor]
      _ = _ := by rw [Category.assoc, hNat₂, ← Category.assoc]
  have hdz : dz ≫ iH.f (n + m + 1) = z ≫ (H.obj (s₂ : EInt)).d
      (n + m) (n + m + 1) := by
    calc
      _ = z₁ ≫ iH.f (n + m + 1) +
          (n.negOnePow : ℤ) • (z₂ ≫ iH.f (n + m + 1)) := by
        rw [Preadditive.add_comp, Preadditive.zsmul_comp]
      _ = ((x ⊗ₘ y) ≫
          ((F.obj (a₂ : EInt)).d n (n + 1) ⊗ₘ 𝟙 ((G.obj (b₂ : EInt)).X m))) ≫
            cutComponent F G H hMonoH μ hμ a₂ b₂ s₂ h₂₂
              (n + 1) m (n + m + 1) (by omega) +
          (n.negOnePow : ℤ) •
            (((x ⊗ₘ y) ≫
              (𝟙 ((F.obj (a₂ : EInt)).X n) ⊗ₘ (G.obj (b₂ : EInt)).d m (m + 1))) ≫
              cutComponent F G H hMonoH μ hμ a₂ b₂ s₂ h₂₂
                n (m + 1) (n + m + 1) (by omega)) := by rw [hDeriv₁, hDeriv₂]
      _ = _ := by
        have hLeib := cutComponent_leibniz F G H hMonoH μ hμ a₂ b₂ s₂ h₂₂
          n m (n + m) rfl
        have h := congrArg (fun q => (x ⊗ₘ y) ≫ q) hLeib
        rw [Preadditive.comp_add, Preadditive.comp_zsmul] at h
        simpa only [z, Category.assoc] using h.symm
  have hdzClosed : dz ≫ (H.obj (s₁ : EInt)).d
      (n + m + 1) (n + m + 1 + 1) = 0 :=
    liftedDifferential_closed H hMonoH s₁ s₂ hs₁₂ (n + m) z dz hdz
  obtain ⟨hz, hTop⟩ := intervalHomologyProduct_representative F G H hMonoH μ hμ
    a₁ a₂ b₁ b₂ s₁ s₂ ha₁₂ hb₁₂ hs₁₂ h₁₂ h₂₁ h₂₂
      n m (n + m) rfl x y hx hy
  obtain ⟨hz₁, hLeft⟩ := intervalHomologyProduct_representative F G H hMonoH μ hμ
    a₀ a₁ b₁ b₂ s₀ s₁ ha₀₁ hb₁₂ hs₀₁ h₀₂ h₁₁ h₁₂
      (n + 1) m (n + m + 1) (by omega) dx.val y hx₀ hy
  obtain ⟨hz₂, hRight⟩ := intervalHomologyProduct_representative F G H hMonoH μ hμ
    a₁ a₂ b₀ b₁ s₀ s₁ ha₁₂ hb₀₁ hs₀₁ h₁₁ h₂₀ h₂₁
      n (m + 1) (n + m + 1) (by omega) x dy.val hx hy₀
  have hz' : (z ≫ (intervalComplexπ H s₁ s₂ hs₁₂).f (n + m)) ≫
      M.d (n + m) (n + m + 1) = 0 := by
    simpa only [z, rawIntervalComponent_eq_cut, Category.assoc] using hz
  have hTop' : (cx ⊗ₘ cy) ≫ intervalHomologyProduct F G H hMonoH μ hμ
      a₁ a₂ b₁ b₂ s₁ s₂ ha₁₂ hb₁₂ hs₁₂ h₁₂ h₂₁ h₂₂ n m (n + m) rfl =
    M.liftCycles (z ≫ (intervalComplexπ H s₁ s₂ hs₁₂).f (n + m))
      (n + m + 1) (by simp) hz' ≫ M.homologyπ (n + m) := by
    simpa only [cx, cy, z, rawIntervalComponent_eq_cut, Category.assoc] using hTop
  have hδz := intervalBoundary_representative H hMonoH
    s₀ s₁ s₂ hs₀₁ hs₁₂ (n + m) z dz hz' hdzClosed hdz
  let u₁ := (dx.val ⊗ₘ y) ≫ rawIntervalComponent F G H hMonoH μ hμ
    a₁ b₂ s₀ s₁ hs₀₁ h₁₂ (n + 1) m (n + m + 1) (by omega)
  let u₂ := (x ⊗ₘ dy.val) ≫ rawIntervalComponent F G H hMonoH μ hμ
    a₂ b₁ s₀ s₁ hs₀₁ h₂₁ n (m + 1) (n + m + 1) (by omega)
  have hu : dz ≫ (intervalComplexπ H s₀ s₁ hs₀₁).f (n + m + 1) =
      u₁ + (n.negOnePow : ℤ) • u₂ := by
    simp only [dz, z₁, z₂, u₁, u₂, rawIntervalComponent_eq_cut,
      Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc]
  have hLift : M₀.liftCycles
      (dz ≫ (intervalComplexπ H s₀ s₁ hs₀₁).f (n + m + 1))
        (n + m + 1 + 1) (by simp) (by
          rw [Category.assoc, (intervalComplexπ H s₀ s₁ hs₀₁).comm,
            ← Category.assoc, hdzClosed, zero_comp]) =
    M₀.liftCycles u₁ (n + m + 1 + 1) (by simp) hz₁ +
      (n.negOnePow : ℤ) • M₀.liftCycles u₂ (n + m + 1 + 1) (by simp) hz₂ := by
    apply (cancel_mono (M₀.iCycles (n + m + 1))).1
    have hLeft : M₀.liftCycles
        (dz ≫ (intervalComplexπ H s₀ s₁ hs₀₁).f (n + m + 1))
        (n + m + 1 + 1) (by simp) (by
          rw [Category.assoc, (intervalComplexπ H s₀ s₁ hs₀₁).comm,
            ← Category.assoc, hdzClosed, zero_comp]) ≫ M₀.iCycles (n + m + 1) =
      dz ≫ (intervalComplexπ H s₀ s₁ hs₀₁).f (n + m + 1) := M₀.liftCycles_i _ _ _ _
    have hFirst : M₀.liftCycles u₁ (n + m + 1 + 1) (by simp) hz₁ ≫
        M₀.iCycles (n + m + 1) = u₁ := M₀.liftCycles_i _ _ _ _
    have hSecond : M₀.liftCycles u₂ (n + m + 1 + 1) (by simp) hz₂ ≫
        M₀.iCycles (n + m + 1) = u₂ := M₀.liftCycles_i _ _ _ _
    have hRight : (M₀.liftCycles u₁ (n + m + 1 + 1) (by simp) hz₁ +
        (n.negOnePow : ℤ) • M₀.liftCycles u₂ (n + m + 1 + 1) (by simp) hz₂) ≫
        M₀.iCycles (n + m + 1) = u₁ + (n.negOnePow : ℤ) • u₂ := by
      rw [Preadditive.add_comp, Preadditive.zsmul_comp, hFirst, hSecond]
    exact hLeft.trans (hu.trans hRight.symm)
  change ((cx ⊗ₘ cy) ≫ _) ≫ _ = ((cx ≫ _) ⊗ₘ cy) ≫ _ +
    (n.negOnePow : ℤ) • ((cx ⊗ₘ (cy ≫ _)) ≫ _)
  rw [hTop', hδz, hLift, Preadditive.add_comp, Preadditive.zsmul_comp, hδx, hδy]
  change M₀.liftCycles u₁ (n + m + 1 + 1) (by simp) hz₁ ≫
      M₀.homologyπ (n + m + 1) +
    (n.negOnePow : ℤ) • (M₀.liftCycles u₂ (n + m + 1 + 1) (by simp) hz₂ ≫
      M₀.homologyπ (n + m + 1)) =
    (cdx ⊗ₘ cy) ≫ intervalHomologyProduct F G H hMonoH μ hμ
      a₀ a₁ b₁ b₂ s₀ s₁ ha₀₁ hb₁₂ hs₀₁ h₀₂ h₁₁ h₁₂
        (n + 1) m (n + m + 1) (by omega) +
    (n.negOnePow : ℤ) • ((cx ⊗ₘ cdy) ≫ intervalHomologyProduct F G H hMonoH μ hμ
      a₁ a₂ b₀ b₁ s₀ s₁ ha₁₂ hb₀₁ hs₀₁ h₁₁ h₂₀ h₂₁
        n (m + 1) (n + m + 1) (by omega))
  exact congrArg₂
    (fun f g : U ⊗ V ⟶ M₀.homology (n + m + 1) => f + (n.negOnePow : ℤ) • g)
    hLeft.symm hRight.symm

/-- For three nested input and output intervals, the connecting map of the product is
the sum of the two input connecting maps, with sign `(-1)^n` on the second one.

The six inequalities put the two differential lifts in the middle output cut and all
denominator terms in its lower cut. The proof lifts relative cocycles under epi refinements,
uses the Leibniz equation of the given chain multiplication, and applies the connecting-map
formula for the actual quotient short exact sequence. -/
theorem intervalHomologyProduct_boundary
    (hMonoF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hMonoG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a₀ a₁ a₂ b₀ b₁ b₂ s₀ s₁ s₂ : ℤ)
    (ha₀₁ : a₀ ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb₀₁ : b₀ ≤ b₁) (hb₁₂ : b₁ ≤ b₂)
    (hs₀₁ : s₀ ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (h₂₂ : a₂ + b₂ ≤ s₂) (h₁₂ : a₁ + b₂ ≤ s₁) (h₂₁ : a₂ + b₁ ≤ s₁)
    (h₀₂ : a₀ + b₂ ≤ s₀) (h₁₁ : a₁ + b₁ ≤ s₀) (h₂₀ : a₂ + b₀ ≤ s₀)
    (n m : ℤ) :
    intervalHomologyProduct F G H hMonoH μ hμ
        a₁ a₂ b₁ b₂ s₁ s₂ ha₁₂ hb₁₂ hs₁₂ h₁₂ h₂₁ h₂₂ n m (n + m) rfl ≫
      (ofMonicComplexDiagram H hMonoH).intervalδ (n + m) (n + m + 1)
        s₀ s₁ s₂ hs₀₁ hs₁₂ rfl =
    ((show (intervalComplex F a₁ a₂ ha₁₂).homology n ⟶
        (intervalComplex F a₀ a₁ ha₀₁).homology (n + 1) from
        (ofMonicComplexDiagram F hMonoF).intervalδ n (n + 1)
          a₀ a₁ a₂ ha₀₁ ha₁₂ rfl) ⊗ₘ
      𝟙 ((intervalComplex G b₁ b₂ hb₁₂).homology m)) ≫
        intervalHomologyProduct F G H hMonoH μ hμ
          a₀ a₁ b₁ b₂ s₀ s₁ ha₀₁ hb₁₂ hs₀₁ h₀₂ h₁₁ h₁₂
            (n + 1) m (n + m + 1) (by omega) +
      (n.negOnePow : ℤ) •
        ((𝟙 ((intervalComplex F a₁ a₂ ha₁₂).homology n) ⊗ₘ
          (show (intervalComplex G b₁ b₂ hb₁₂).homology m ⟶
              (intervalComplex G b₀ b₁ hb₀₁).homology (m + 1) from
            (ofMonicComplexDiagram G hMonoG).intervalδ m (m + 1)
              b₀ b₁ b₂ hb₀₁ hb₁₂ rfl)) ≫
          intervalHomologyProduct F G H hMonoH μ hμ
            a₁ a₂ b₀ b₁ s₀ s₁ ha₁₂ hb₀₁ hs₀₁ h₁₁ h₂₀ h₂₁
              n (m + 1) (n + m + 1) (by omega)) := by
  let K := intervalComplex F a₁ a₂ ha₁₂
  let L := intervalComplex G b₁ b₂ hb₁₂
  let K₀ := intervalComplex F a₀ a₁ ha₀₁
  let L₀ := intervalComplex G b₀ b₁ hb₀₁
  let M := intervalComplex H s₁ s₂ hs₁₂
  let M₀ := intervalComplex H s₀ s₁ hs₀₁
  let δF : K.homology n ⟶ K₀.homology (n + 1) :=
    (ofMonicComplexDiagram F hMonoF).intervalδ n (n + 1) a₀ a₁ a₂ ha₀₁ ha₁₂ rfl
  let δG : L.homology m ⟶ L₀.homology (m + 1) :=
    (ofMonicComplexDiagram G hMonoG).intervalδ m (m + 1) b₀ b₁ b₂ hb₀₁ hb₁₂ rfl
  let δH : M.homology (n + m) ⟶ M₀.homology (n + m + 1) :=
    (ofMonicComplexDiagram H hMonoH).intervalδ (n + m) (n + m + 1)
      s₀ s₁ s₂ hs₀₁ hs₁₂ rfl
  let p : K.homology n ⊗ L.homology m ⟶ M.homology (n + m) :=
    intervalHomologyProduct F G H hMonoH μ hμ
      a₁ a₂ b₁ b₂ s₁ s₂ ha₁₂ hb₁₂ hs₁₂ h₁₂ h₂₁ h₂₂ n m (n + m) rfl
  let p₁ : K₀.homology (n + 1) ⊗ L.homology m ⟶ M₀.homology (n + m + 1) :=
    intervalHomologyProduct F G H hMonoH μ hμ
      a₀ a₁ b₁ b₂ s₀ s₁ ha₀₁ hb₁₂ hs₀₁ h₀₂ h₁₁ h₁₂ (n + 1) m (n + m + 1) (by omega)
  let p₂ : K.homology n ⊗ L₀.homology (m + 1) ⟶ M₀.homology (n + m + 1) :=
    intervalHomologyProduct F G H hMonoH μ hμ
      a₁ a₂ b₀ b₁ s₀ s₁ ha₁₂ hb₀₁ hs₀₁ h₁₁ h₂₀ h₂₁ n (m + 1) (n + m + 1) (by omega)
  let πK := intervalComplexπ F a₁ a₂ ha₁₂
  let πL := intervalComplexπ G b₁ b₂ hb₁₂
  let _ : Epi (πK.f n) := epi_intervalComplex_component_projection F a₁ a₂ ha₁₂ n
  let _ : Epi (πL.f m) := epi_intervalComplex_component_projection G b₁ b₂ hb₁₂ m
  obtain ⟨U, pU, hpU, x, hx⟩ :=
    CategoryTheory.surjective_up_to_refinements_of_epi (πK.f n) (K.iCycles n)
  obtain ⟨V, pV, hpV, y, hy⟩ :=
    CategoryTheory.surjective_up_to_refinements_of_epi (πL.f m) (L.iCycles m)
  let _ : Epi pU := hpU
  let _ : Epi pV := hpV
  let _ : Epi (pU ⊗ₘ pV) := epi_tensorHom_from_cokernel_presentations pU pV
  have hxCycle : (x ≫ πK.f n) ≫ K.d n (n + 1) = 0 := by
    rw [← hx, Category.assoc, K.iCycles_d n (n + 1), comp_zero]
  have hyCycle : (y ≫ πL.f m) ≫ L.d m (m + 1) = 0 := by
    rw [← hy, Category.assoc, L.iCycles_d m (m + 1), comp_zero]
  have hxLift : pU = K.liftCycles (x ≫ πK.f n) (n + 1) (by simp) hxCycle := by
    apply (cancel_mono (K.iCycles n)).1
    rw [K.liftCycles_i, hx]
  have hyLift : pV = L.liftCycles (y ≫ πL.f m) (m + 1) (by simp) hyCycle := by
    apply (cancel_mono (L.iCycles m)).1
    rw [L.liftCycles_i, hy]
  have h := intervalHomologyProduct_boundary_representatives F G H
    hMonoF hMonoG hMonoH μ hμ a₀ a₁ a₂ b₀ b₁ b₂ s₀ s₁ s₂
      ha₀₁ ha₁₂ hb₀₁ hb₁₂ hs₀₁ hs₁₂ h₂₂ h₁₂ h₂₁ h₀₂ h₁₁ h₂₀ n m x y hxCycle hyCycle
  dsimp only at h
  let cx := K.liftCycles (x ≫ πK.f n) (n + 1) (by simp) hxCycle ≫ K.homologyπ n
  let cy := L.liftCycles (y ≫ πL.f m) (m + 1) (by simp) hyCycle ≫ L.homologyπ m
  have h' : ((cx ⊗ₘ cy) ≫ p) ≫ δH =
      ((cx ≫ δF) ⊗ₘ cy) ≫ p₁ + (n.negOnePow : ℤ) • ((cx ⊗ₘ (cy ≫ δG)) ≫ p₂) := h
  change p ≫ δH = (δF ⊗ₘ 𝟙 (L.homology m)) ≫ p₁ +
    (n.negOnePow : ℤ) • ((𝟙 (K.homology n) ⊗ₘ δG) ≫ p₂)
  apply HomologicalComplex.tensor_homologyπ_hom_ext
    K (n - 1) n (by simp) L (m - 1) m (by simp)
  apply (cancel_epi (pU ⊗ₘ pV)).1
  rw [hxLift, hyLift]
  simpa only [cx, cy, Category.assoc, tensorHom_comp_tensorHom_assoc,
    Preadditive.comp_add, Preadditive.comp_zsmul, Category.comp_id] using h'

private lemma intervalδ_diagonal_lower
    (J : EInt ⥤ CochainComplex C ℤ)
    (hMonoJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (n a b : ℤ) (hab : a ≤ b) :
    (ofMonicComplexDiagram J hMonoJ).intervalδ n (n + 1) a a b le_rfl hab rfl = 0 := by
  let X := ofMonicComplexDiagram J hMonoJ
  have hzero : IsZero (X.intervalH (n + 1) a a le_rfl) := by
    have hSelf : homOfLE (show (a : EInt) ≤ (a : EInt) from le_rfl) =
        𝟙 (a : EInt) := Subsingleton.elim _ _
    simpa only [intervalH, hSelf] using
      X.isZero_H_map_mk₁_of_isIso (n + 1) (𝟙 (a : EInt))
  exact hzero.eq_zero_of_tgt _

private lemma negOnePow_smul_twice {A B : C} (n : ℤ) (f : A ⟶ B) :
    (n.negOnePow : ℤ) • ((n.negOnePow : ℤ) • f) = f := by
  have hu : n.negOnePow * n.negOnePow = 1 := by
    rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]
  have hz := congrArg (fun u : ℤˣ => (u : ℤ)) hu
  change (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 at hz
  rw [smul_smul, hz, one_smul]

/-- A chain multiplication preserving three monomorphic filtrations induces their interval
pairing, including the first-factor, signed second-factor and aligned connecting-map laws.

The category is monoidal abelian and tensoring on either side preserves coequalizers.
Tensor complexes are required only for the stated filtration pieces and total objects.
The multiplication is a chain map whose restricted products vanish in the specified output
cokernels. All interval products and boundary identities are constructed from these inputs;
neither an interval pairing nor a connecting-map equation is assumed. -/
def intervalPairingOfFilteredMultiplication
    (hMonoF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hMonoG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) :
    IntervalPairing (ofMonicComplexDiagram F hMonoF)
      (ofMonicComplexDiagram G hMonoG) (ofMonicComplexDiagram H hMonoH) where
  pair n m k a b c d s t hnm hab hcd hst hleft hright hupper :=
    intervalHomologyProduct F G H hMonoH μ hμ
      a b c d s t hab hcd hst hleft hright hupper n m k hnm
  naturality n m k a b c d s t a' b' c' d' s' t' hnm
      hab hcd hst hab' hcd' hst' hleft hright hupper hleft' hright' hupper'
      ha hb hc hd hs ht :=
    intervalHomologyProduct_naturality F G H hMonoH μ hμ
      a b c d s t a' b' c' d' s' t' hab hcd hst hab' hcd' hst'
        hleft hright hupper hleft' hright' hupper' ha hb hc hd hs ht n m k hnm
  boundary_left n m a b ℓ u hu huℓ := by
    have aux (i j k k' : ℤ) (hij : i + 1 = j) (hkk : k + 1 = k')
        (hik : i + m = k) :
        intervalHomologyProduct F G H hMonoH μ hμ
          a (a + u - 1) (b - ℓ) b (a + b) (a + b + u - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            i m k hik ≫
          (show (intervalComplex H (a + b) (a + b + u - 1) (by omega)).homology k ⟶
              (intervalComplex H (a + b - 1) (a + b) (by omega)).homology k' from
            (ofMonicComplexDiagram H hMonoH).intervalδ k k'
              (a + b - 1) (a + b) (a + b + u - 1)
                (by omega) (by omega) hkk) =
        ((show (intervalComplex F a (a + u - 1) (by omega)).homology i ⟶
            (intervalComplex F (a - 1) a (by omega)).homology j from
          (ofMonicComplexDiagram F hMonoF).intervalδ i j
            (a - 1) a (a + u - 1) (by omega) (by omega) hij) ⊗ₘ
          𝟙 ((intervalComplex G (b - ℓ) b (by omega)).homology m)) ≫
            intervalHomologyProduct F G H hMonoH μ hμ
              (a - 1) a (b - ℓ) b (a + b - 1) (a + b)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                j m k' (by omega) := by
      subst k
      subst j
      subst k'
      have h := intervalHomologyProduct_boundary F G H hMonoF hMonoG hMonoH μ hμ
        (a - 1) a (a + u - 1) (b - ℓ) (b - ℓ) b
          (a + b - 1) (a + b) (a + b + u - 1)
          (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) i m
      let K := intervalComplex F a (a + u - 1) (by omega)
      let K₀ := intervalComplex F (a - 1) a (by omega)
      let L := intervalComplex G (b - ℓ) b (by omega)
      let L₀ := intervalComplex G (b - ℓ) (b - ℓ) le_rfl
      let M := intervalComplex H (a + b) (a + b + u - 1) (by omega)
      let M₀ := intervalComplex H (a + b - 1) (a + b) (by omega)
      let δF : K.homology i ⟶ K₀.homology (i + 1) :=
        (ofMonicComplexDiagram F hMonoF).intervalδ i (i + 1)
          (a - 1) a (a + u - 1) (by omega) (by omega) rfl
      let δG : L.homology m ⟶ L₀.homology (m + 1) :=
        (ofMonicComplexDiagram G hMonoG).intervalδ m (m + 1)
          (b - ℓ) (b - ℓ) b le_rfl (by omega) rfl
      let δH : M.homology (i + m) ⟶ M₀.homology (i + m + 1) :=
        (ofMonicComplexDiagram H hMonoH).intervalδ (i + m) (i + m + 1)
          (a + b - 1) (a + b) (a + b + u - 1) (by omega) (by omega) rfl
      let p : K.homology i ⊗ L.homology m ⟶ M.homology (i + m) :=
        intervalHomologyProduct F G H hMonoH μ hμ
          a (a + u - 1) (b - ℓ) b (a + b) (a + b + u - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) i m (i + m) rfl
      let p₁ : K₀.homology (i + 1) ⊗ L.homology m ⟶ M₀.homology (i + m + 1) :=
        intervalHomologyProduct F G H hMonoH μ hμ
          (a - 1) a (b - ℓ) b (a + b - 1) (a + b)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (i + 1) m (i + m + 1) (by omega)
      let p₂ : K.homology i ⊗ L₀.homology (m + 1) ⟶ M₀.homology (i + m + 1) :=
        intervalHomologyProduct F G H hMonoH μ hμ
          a (a + u - 1) (b - ℓ) (b - ℓ) (a + b - 1) (a + b)
          (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
            i (m + 1) (i + m + 1) (by omega)
      let eK := 𝟙 (K.homology i)
      let eL := 𝟙 (L.homology m)
      have hh : p ≫ δH = (δF ⊗ₘ eL) ≫ p₁ +
          (i.negOnePow : ℤ) • ((eK ⊗ₘ δG) ≫ p₂) := h
      have hzG : δG = 0 := intervalδ_diagonal_lower G hMonoG m (b - ℓ) b (by omega)
      have hzTensor : eK ⊗ₘ δG = 0 :=
        (congrArg (fun f : L.homology m ⟶ L₀.homology (m + 1) => eK ⊗ₘ f) hzG).trans
          (MonoidalPreadditive.tensor_zero
            (Y := L.homology m) (Z := L₀.homology (m + 1)) eK)
      have hzComp : (eK ⊗ₘ δG) ≫ p₂ = 0 :=
        (congrArg (fun f : K.homology i ⊗ L.homology m ⟶
            K.homology i ⊗ L₀.homology (m + 1) => f ≫ p₂) hzTensor).trans (zero_comp p₂)
      have hzScalar : (i.negOnePow : ℤ) • ((eK ⊗ₘ δG) ≫ p₂) = 0 :=
        (congrArg (fun f : K.homology i ⊗ L.homology m ⟶ M₀.homology (i + m + 1) =>
          (i.negOnePow : ℤ) • f) hzComp).trans (smul_zero (i.negOnePow : ℤ))
      change p ≫ δH = (δF ⊗ₘ eL) ≫ p₁
      exact hh.trans ((congrArg (fun f : K.homology i ⊗ L.homology m ⟶
        M₀.homology (i + m + 1) => (δF ⊗ₘ eL) ≫ p₁ + f) hzScalar).trans
          (add_zero ((δF ⊗ₘ eL) ≫ p₁)))
    have h := aux (n - 1) n (n + m - 1) (n + m)
      (sub_add_cancel n 1) (sub_add_cancel (n + m) 1) (by omega)
    have hNat := intervalHomologyProduct_naturality F G H hMonoH μ hμ
      (a - 1) a (b - ℓ) b (a + b - 1) (a + b)
        (a - 1) a (b - 1) b (a + b - 1) (a + b)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        le_rfl le_rfl (by omega) le_rfl le_rfl le_rfl n m (n + m) rfl
    have hFid : HomologicalComplex.homologyMap
        (intervalComplexMap F (a - 1) a (a - 1) a (by omega) (by omega)
          le_rfl le_rfl) n = 𝟙 _ :=
      (ofMonicComplexDiagram F hMonoF).intervalMap_id n (a - 1) a (by omega)
    have hHid : HomologicalComplex.homologyMap
        (intervalComplexMap H (a + b - 1) (a + b) (a + b - 1) (a + b)
          (by omega) (by omega) le_rfl le_rfl) (n + m) = 𝟙 _ :=
      (ofMonicComplexDiagram H hMonoH).intervalMap_id (n + m)
        (a + b - 1) (a + b) (by omega)
    rw [hFid, hHid, Category.comp_id] at hNat
    have hLeft :
        ((show (intervalComplex F a (a + u - 1) (by omega)).homology (n - 1) ⟶
            (intervalComplex F (a - 1) a (by omega)).homology n from
          (ofMonicComplexDiagram F hMonoF).intervalδ (n - 1) n
            (a - 1) a (a + u - 1) (by omega) (by omega) (by omega)) ⊗ₘ
          HomologicalComplex.homologyMap
            (intervalComplexMap G (b - ℓ) b (b - 1) b
              (by omega) (by omega) (by omega) le_rfl) m) ≫
          intervalHomologyProduct F G H hMonoH μ hμ
            (a - 1) a (b - 1) b (a + b - 1) (a + b)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              n m (n + m) rfl =
        ((show (intervalComplex F a (a + u - 1) (by omega)).homology (n - 1) ⟶
            (intervalComplex F (a - 1) a (by omega)).homology n from
          (ofMonicComplexDiagram F hMonoF).intervalδ (n - 1) n
            (a - 1) a (a + u - 1) (by omega) (by omega) (by omega)) ⊗ₘ 𝟙 _) ≫
          intervalHomologyProduct F G H hMonoH μ hμ
            (a - 1) a (b - ℓ) b (a + b - 1) (a + b)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              n m (n + m) rfl := by
      let δF : (intervalComplex F a (a + u - 1) (by omega)).homology (n - 1) ⟶
          (intervalComplex F (a - 1) a (by omega)).homology n :=
        (ofMonicComplexDiagram F hMonoF).intervalδ (n - 1) n
          (a - 1) a (a + u - 1) (by omega) (by omega) (by omega)
      let gMap : (intervalComplex G (b - ℓ) b (by omega)).homology m ⟶
          (intervalComplex G (b - 1) b (by omega)).homology m :=
        HomologicalComplex.homologyMap (intervalComplexMap G (b - ℓ) b (b - 1) b
          (by omega) (by omega) (by omega) le_rfl) m
      let p : (intervalComplex F (a - 1) a (by omega)).homology n ⊗
          (intervalComplex G (b - ℓ) b (by omega)).homology m ⟶
          (intervalComplex H (a + b - 1) (a + b) (by omega)).homology (n + m) :=
        intervalHomologyProduct F G H hMonoH μ hμ
          (a - 1) a (b - ℓ) b (a + b - 1) (a + b)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) n m (n + m) rfl
      let p' : (intervalComplex F (a - 1) a (by omega)).homology n ⊗
          (intervalComplex G (b - 1) b (by omega)).homology m ⟶
          (intervalComplex H (a + b - 1) (a + b) (by omega)).homology (n + m) :=
        intervalHomologyProduct F G H hMonoH μ hμ
          (a - 1) a (b - 1) b (a + b - 1) (a + b)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) n m (n + m) rfl
      let eG := 𝟙 ((intervalComplex G (b - ℓ) b (by omega)).homology m)
      let eF := 𝟙 ((intervalComplex F (a - 1) a (by omega)).homology n)
      have hN : (eF ⊗ₘ gMap) ≫ p' = p := hNat
      have hTensor : (δF ⊗ₘ eG) ≫ (eF ⊗ₘ gMap) = δF ⊗ₘ gMap :=
        (tensorHom_comp_tensorHom δF eG eF gMap).trans
          (congrArg₂ (fun f g => f ⊗ₘ g) (Category.comp_id δF) (Category.id_comp gMap))
      change (δF ⊗ₘ gMap) ≫ p' = (δF ⊗ₘ eG) ≫ p
      calc
        _ = ((δF ⊗ₘ eG) ≫ (eF ⊗ₘ gMap)) ≫ p' :=
          congrArg (fun q => q ≫ p') hTensor.symm
        _ = (δF ⊗ₘ eG) ≫ ((eF ⊗ₘ gMap) ≫ p') := Category.assoc _ _ _
        _ = _ := congrArg (fun q => (δF ⊗ₘ eG) ≫ q) hN
    change (((show (intervalComplex F a (a + u - 1) (by omega)).homology (n - 1) ⟶
        (intervalComplex F (a - 1) a (by omega)).homology n from
      (ofMonicComplexDiagram F hMonoF).intervalδ (n - 1) n
        (a - 1) a (a + u - 1) (by omega) (by omega) (by omega)) ⊗ₘ
      HomologicalComplex.homologyMap
        (intervalComplexMap G (b - ℓ) b (b - 1) b
          (by omega) (by omega) (by omega) le_rfl) m) ≫ _) = _
    exact hLeft.trans h.symm
  boundary_right n m a b ℓ u hu huℓ := by
    have aux (j j' k k' : ℤ) (hjj : j + 1 = j') (hkk : k + 1 = k')
        (hnj : n + j = k) :
        intervalHomologyProduct F G H hMonoH μ hμ
          (a - ℓ) a b (b + u - 1) (a + b) (a + b + u - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            n j k hnj ≫
          (show (intervalComplex H (a + b) (a + b + u - 1) (by omega)).homology k ⟶
              (intervalComplex H (a + b - 1) (a + b) (by omega)).homology k' from
            (ofMonicComplexDiagram H hMonoH).intervalδ k k'
              (a + b - 1) (a + b) (a + b + u - 1)
                (by omega) (by omega) hkk) =
        (n.negOnePow : ℤ) •
          ((𝟙 ((intervalComplex F (a - ℓ) a (by omega)).homology n) ⊗ₘ
            (show (intervalComplex G b (b + u - 1) (by omega)).homology j ⟶
                (intervalComplex G (b - 1) b (by omega)).homology j' from
              (ofMonicComplexDiagram G hMonoG).intervalδ j j'
                (b - 1) b (b + u - 1) (by omega) (by omega) hjj)) ≫
            intervalHomologyProduct F G H hMonoH μ hμ
              (a - ℓ) a (b - 1) b (a + b - 1) (a + b)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                n j' k' (by omega)) := by
      subst k
      subst j'
      subst k'
      have h := intervalHomologyProduct_boundary F G H hMonoF hMonoG hMonoH μ hμ
        (a - ℓ) (a - ℓ) a (b - 1) b (b + u - 1)
          (a + b - 1) (a + b) (a + b + u - 1)
          le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) n j
      let K := intervalComplex F (a - ℓ) a (by omega)
      let K₀ := intervalComplex F (a - ℓ) (a - ℓ) le_rfl
      let L := intervalComplex G b (b + u - 1) (by omega)
      let L₀ := intervalComplex G (b - 1) b (by omega)
      let M := intervalComplex H (a + b) (a + b + u - 1) (by omega)
      let M₀ := intervalComplex H (a + b - 1) (a + b) (by omega)
      let δF : K.homology n ⟶ K₀.homology (n + 1) :=
        (ofMonicComplexDiagram F hMonoF).intervalδ n (n + 1)
          (a - ℓ) (a - ℓ) a le_rfl (by omega) rfl
      let δG : L.homology j ⟶ L₀.homology (j + 1) :=
        (ofMonicComplexDiagram G hMonoG).intervalδ j (j + 1)
          (b - 1) b (b + u - 1) (by omega) (by omega) rfl
      let δH : M.homology (n + j) ⟶ M₀.homology (n + j + 1) :=
        (ofMonicComplexDiagram H hMonoH).intervalδ (n + j) (n + j + 1)
          (a + b - 1) (a + b) (a + b + u - 1) (by omega) (by omega) rfl
      let p : K.homology n ⊗ L.homology j ⟶ M.homology (n + j) :=
        intervalHomologyProduct F G H hMonoH μ hμ
          (a - ℓ) a b (b + u - 1) (a + b) (a + b + u - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) n j (n + j) rfl
      let p₁ : K₀.homology (n + 1) ⊗ L.homology j ⟶ M₀.homology (n + j + 1) :=
        intervalHomologyProduct F G H hMonoH μ hμ
          (a - ℓ) (a - ℓ) b (b + u - 1) (a + b - 1) (a + b)
          le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
            (n + 1) j (n + j + 1) (by omega)
      let p₂ : K.homology n ⊗ L₀.homology (j + 1) ⟶ M₀.homology (n + j + 1) :=
        intervalHomologyProduct F G H hMonoH μ hμ
          (a - ℓ) a (b - 1) b (a + b - 1) (a + b)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            n (j + 1) (n + j + 1) (by omega)
      let eK := 𝟙 (K.homology n)
      let eL := 𝟙 (L.homology j)
      have hh : p ≫ δH = (δF ⊗ₘ eL) ≫ p₁ +
          (n.negOnePow : ℤ) • ((eK ⊗ₘ δG) ≫ p₂) := h
      have hzF : δF = 0 := intervalδ_diagonal_lower F hMonoF n (a - ℓ) a (by omega)
      have hzTensor : δF ⊗ₘ eL = 0 :=
        (congrArg (fun f : K.homology n ⟶ K₀.homology (n + 1) => f ⊗ₘ eL) hzF).trans
          (MonoidalPreadditive.zero_tensor
            (W := K.homology n) (X := K₀.homology (n + 1)) eL)
      have hzComp : (δF ⊗ₘ eL) ≫ p₁ = 0 :=
        (congrArg (fun f : K.homology n ⊗ L.homology j ⟶
          K₀.homology (n + 1) ⊗ L.homology j => f ≫ p₁) hzTensor).trans (zero_comp p₁)
      change p ≫ δH = (n.negOnePow : ℤ) • ((eK ⊗ₘ δG) ≫ p₂)
      exact hh.trans ((congrArg (fun f : K.homology n ⊗ L.homology j ⟶
        M₀.homology (n + j + 1) => f + (n.negOnePow : ℤ) • ((eK ⊗ₘ δG) ≫ p₂))
          hzComp).trans (zero_add ((n.negOnePow : ℤ) • ((eK ⊗ₘ δG) ≫ p₂))))
    have h := aux (m - 1) m (n + m - 1) (n + m)
      (sub_add_cancel m 1) (sub_add_cancel (n + m) 1) (by omega)
    have hNat := intervalHomologyProduct_naturality F G H hMonoH μ hμ
      (a - ℓ) a (b - 1) b (a + b - 1) (a + b)
        (a - 1) a (b - 1) b (a + b - 1) (a + b)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) le_rfl le_rfl le_rfl le_rfl le_rfl n m (n + m) rfl
    have hGid : HomologicalComplex.homologyMap
        (intervalComplexMap G (b - 1) b (b - 1) b (by omega) (by omega)
          le_rfl le_rfl) m = 𝟙 _ :=
      (ofMonicComplexDiagram G hMonoG).intervalMap_id m (b - 1) b (by omega)
    have hHid : HomologicalComplex.homologyMap
        (intervalComplexMap H (a + b - 1) (a + b) (a + b - 1) (a + b)
          (by omega) (by omega) le_rfl le_rfl) (n + m) = 𝟙 _ :=
      (ofMonicComplexDiagram H hMonoH).intervalMap_id (n + m)
        (a + b - 1) (a + b) (by omega)
    rw [hGid, hHid, Category.comp_id] at hNat
    have hRight :
        (HomologicalComplex.homologyMap
            (intervalComplexMap F (a - ℓ) a (a - 1) a
              (by omega) (by omega) (by omega) le_rfl) n ⊗ₘ
          (show (intervalComplex G b (b + u - 1) (by omega)).homology (m - 1) ⟶
              (intervalComplex G (b - 1) b (by omega)).homology m from
            (ofMonicComplexDiagram G hMonoG).intervalδ (m - 1) m
              (b - 1) b (b + u - 1) (by omega) (by omega) (by omega))) ≫
          intervalHomologyProduct F G H hMonoH μ hμ
            (a - 1) a (b - 1) b (a + b - 1) (a + b)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              n m (n + m) rfl =
        (𝟙 _ ⊗ₘ (show (intervalComplex G b (b + u - 1) (by omega)).homology (m - 1) ⟶
              (intervalComplex G (b - 1) b (by omega)).homology m from
            (ofMonicComplexDiagram G hMonoG).intervalδ (m - 1) m
              (b - 1) b (b + u - 1) (by omega) (by omega) (by omega))) ≫
          intervalHomologyProduct F G H hMonoH μ hμ
            (a - ℓ) a (b - 1) b (a + b - 1) (a + b)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              n m (n + m) rfl := by
      let δG : (intervalComplex G b (b + u - 1) (by omega)).homology (m - 1) ⟶
          (intervalComplex G (b - 1) b (by omega)).homology m :=
        (ofMonicComplexDiagram G hMonoG).intervalδ (m - 1) m
          (b - 1) b (b + u - 1) (by omega) (by omega) (by omega)
      let fMap : (intervalComplex F (a - ℓ) a (by omega)).homology n ⟶
          (intervalComplex F (a - 1) a (by omega)).homology n :=
        HomologicalComplex.homologyMap (intervalComplexMap F (a - ℓ) a (a - 1) a
          (by omega) (by omega) (by omega) le_rfl) n
      let p : (intervalComplex F (a - ℓ) a (by omega)).homology n ⊗
          (intervalComplex G (b - 1) b (by omega)).homology m ⟶
          (intervalComplex H (a + b - 1) (a + b) (by omega)).homology (n + m) :=
        intervalHomologyProduct F G H hMonoH μ hμ
          (a - ℓ) a (b - 1) b (a + b - 1) (a + b)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) n m (n + m) rfl
      let p' : (intervalComplex F (a - 1) a (by omega)).homology n ⊗
          (intervalComplex G (b - 1) b (by omega)).homology m ⟶
          (intervalComplex H (a + b - 1) (a + b) (by omega)).homology (n + m) :=
        intervalHomologyProduct F G H hMonoH μ hμ
          (a - 1) a (b - 1) b (a + b - 1) (a + b)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) n m (n + m) rfl
      let eF := 𝟙 ((intervalComplex F (a - ℓ) a (by omega)).homology n)
      let eG := 𝟙 ((intervalComplex G (b - 1) b (by omega)).homology m)
      have hN : (fMap ⊗ₘ eG) ≫ p' = p := hNat
      have hTensor : (eF ⊗ₘ δG) ≫ (fMap ⊗ₘ eG) = fMap ⊗ₘ δG :=
        (tensorHom_comp_tensorHom eF δG fMap eG).trans
          (congrArg₂ (fun f g => f ⊗ₘ g) (Category.id_comp fMap) (Category.comp_id δG))
      change (fMap ⊗ₘ δG) ≫ p' = (eF ⊗ₘ δG) ≫ p
      calc
        _ = ((eF ⊗ₘ δG) ≫ (fMap ⊗ₘ eG)) ≫ p' :=
          congrArg (fun q => q ≫ p') hTensor.symm
        _ = (eF ⊗ₘ δG) ≫ ((fMap ⊗ₘ eG) ≫ p') := Category.assoc _ _ _
        _ = _ := congrArg (fun q => (eF ⊗ₘ δG) ≫ q) hN
    have hSign := congrArg (fun q => (n.negOnePow : ℤ) • q) h
    simp only [negOnePow_smul_twice] at hSign
    change ((HomologicalComplex.homologyMap
      (intervalComplexMap F (a - ℓ) a (a - 1) a
        (by omega) (by omega) (by omega) le_rfl) n ⊗ₘ
      (show (intervalComplex G b (b + u - 1) (by omega)).homology (m - 1) ⟶
          (intervalComplex G (b - 1) b (by omega)).homology m from
        (ofMonicComplexDiagram G hMonoG).intervalδ (m - 1) m
          (b - 1) b (b + u - 1) (by omega) (by omega) (by omega))) ≫ _) = _
    exact hRight.trans hSign.symm
  boundary_aligned n m a b r hr := by
    exact intervalHomologyProduct_boundary F G H hMonoF hMonoG hMonoH μ hμ
      (a - r - r) (a - r) a (b - r - r) (b - r) b
        (a + b - r - r) (a + b - r) (a + b)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) n m

/-- The constructed interval pairing uses the canonical homology product descended from
filtered multiplication. This computation rule lets clients use the representative formulas
without unfolding the construction's connecting-map proofs. -/
@[simp]
theorem intervalPairingOfFilteredMultiplication_pair
    (hMonoF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hMonoG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (n m k a b c d s t : ℤ) (hnm : n + m = k)
    (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t) :
    (intervalPairingOfFilteredMultiplication F G H hMonoF hMonoG hMonoH μ hμ).pair
        n m k a b c d s t hnm hab hcd hst hleft hright hupper =
      intervalHomologyProduct F G H hMonoH μ hμ
        a b c d s t hab hcd hst hleft hright hupper n m k hnm := rfl

end CategoryTheory.Abelian.SpectralObject
