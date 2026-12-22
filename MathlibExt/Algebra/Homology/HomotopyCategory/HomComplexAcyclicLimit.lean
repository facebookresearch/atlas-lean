/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexLimits
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitDifference
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public meta import Lean.Elab.Tactic.Omega

/-!
# Acyclic limits of Hom-complex towers

Exact countable products preserve acyclicity of cochain complexes.
For an inverse tower with degreewise right inverses for successor maps,
the Roos difference is epic. Its kernel sequence and the long exact
homology sequence show that the limit is acyclic.

Postcomposition transports these right inverses to the Hom-complex tower.
The Hom-complex limit comparison then gives a K-injective limit criterion.
The source category needs countable products; exact countable products
are used in abelian groups.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v uD vD uJ vJ

namespace CochainComplex

/-- Countable products of cochain complexes are constructed degreewise. -/
instance countableProducts_cochainComplex
    {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasCountableProducts D] :
    HasCountableProducts (CochainComplex D ℤ) where
  out := by
    intro J hJ
    infer_instance

section ExactProducts

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D]

private theorem exact_of_exact_evaluation
    {J : Type uJ} [Category.{vJ} J] (S : ShortComplex (J ⥤ D))
    (hS : ∀ j : J, (S.map ((evaluation J D).obj j)).Exact) : S.Exact := by
  apply (ShortComplex.exact_iff_isZero_homology S).2
  apply (IsZero.iff_id_eq_zero S.homology).2
  apply NatTrans.ext
  funext j
  change (𝟙 (S.homology.obj j)) = 0
  have hj : IsZero ((S.map ((evaluation J D).obj j)).homology) :=
    (ShortComplex.exact_iff_isZero_homology _).1 (hS j)
  have hz : IsZero (S.homology.obj j) :=
    (S.mapHomologyIso ((evaluation J D).obj j)).isZero_iff.1 hj
  exact hz.eq_zero_of_src _

private def transposeDiagram
    {J : Type uJ} [Category.{vJ} J] (F : J ⥤ CochainComplex D ℤ) :
    CochainComplex (J ⥤ D) ℤ where
  X n := F ⋙ HomologicalComplex.eval D (.up ℤ) n
  d n m :=
    { app := fun j => (F.obj j).d n m
      naturality i j f := (F.map f).comm n m }
  shape n m h := by
    apply NatTrans.ext
    funext j
    exact (F.obj j).shape n m h
  d_comp_d' n m k _ _ := by
    apply NatTrans.ext
    funext j
    exact (F.obj j).d_comp_d n m k

private theorem transposeDiagram_acyclic
    {J : Type uJ} [Category.{vJ} J] (F : J ⥤ CochainComplex D ℤ)
    (hF : ∀ j : J, (F.obj j).Acyclic) : (transposeDiagram F).Acyclic := by
  intro n
  apply exact_of_exact_evaluation ((transposeDiagram F).sc n)
  intro j
  change (F.obj j).ExactAt n
  exact hF j n

/-- Exact countable products preserve acyclicity of cochain products. -/
theorem product_acyclic_of_exact_countable_products
    (X : ℕ → CochainComplex D ℤ) (hX : ∀ p : ℕ, (X p).Acyclic) :
    (∏ᶜ X).Acyclic := by
  let F : Discrete ℕ ⥤ CochainComplex D ℤ := Discrete.functor X
  let U := transposeDiagram F
  let L : (Discrete ℕ ⥤ D) ⥤ D := lim
  letI : L.PreservesHomology := inferInstance
  have hU : U.Acyclic := transposeDiagram_acyclic F (fun j => hX j.as)
  let B := (L.mapHomologicalComplex (.up ℤ)).obj U
  have hB : B.Acyclic := by
    intro n
    change ((U.sc n).map L).Exact
    exact (hU n).map L
  let e : (∏ᶜ X) ≅ B :=
    limit.isoLimitCone
      (⟨HomologicalComplex.coneOfHasLimitEval F,
        HomologicalComplex.isLimitConeOfHasLimitEval F⟩ : LimitCone F)
  intro n
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ n).2
  exact (hB n).isZero_homology.of_iso (HomologicalComplex.homologyMapIso e n)

/-- Degreewise successor sections make each component of the cochain Roos difference epic. -/
theorem sequentialDifference_f_epi_of_degreewise_sections
    (T : ℕᵒᵖ ⥤ CochainComplex D ℤ)
    (s : ∀ p : ℕ, ∀ n : ℤ, (T.obj (op p)).X n ⟶ (T.obj (op (p + 1))).X n)
    (hs : ∀ p : ℕ, ∀ n : ℤ,
      s p n ≫ (T.map (homOfLE (Nat.le_succ p)).op).f n = 𝟙 _) (n : ℤ) :
    Epi ((sequentialDifference T).f n) := by
  let E := HomologicalComplex.eval D (.up ℤ) n
  letI : Epi (sequentialDifference (T ⋙ E)) :=
    epi_sequentialDifference_of_sections (T ⋙ E) (fun p => s p n) (fun p => hs p n)
  let e := asIso (piComparison E (fun p : ℕ => T.obj (op p)))
  have he : (sequentialDifference T).f n ≫ e.hom =
      e.hom ≫ sequentialDifference (T ⋙ E) := by
    apply Pi.hom_ext
    intro p
    calc
      ((sequentialDifference T).f n ≫ e.hom) ≫
          Pi.π (fun p : ℕ => (T ⋙ E).obj (op p)) p =
        E.map (sequentialDifference T ≫ Pi.π (fun p : ℕ => T.obj (op p)) p) := by
          change (E.map (sequentialDifference T) ≫
            piComparison E (fun p : ℕ => T.obj (op p))) ≫
              Pi.π (fun p : ℕ => (T ⋙ E).obj (op p)) p = _
          rw [Category.assoc, piComparison_comp_π, Functor.map_comp]
      _ = E.map (Pi.π (fun p : ℕ => T.obj (op p)) p) -
          E.map (Pi.π (fun p : ℕ => T.obj (op p)) (p + 1)) ≫
            E.map (T.map (homOfLE (Nat.le_succ p)).op) := by
          rw [sequentialDifference_π, Functor.map_sub, Functor.map_comp]
      _ = (e.hom ≫ sequentialDifference (T ⋙ E)) ≫
          Pi.π (fun p : ℕ => (T ⋙ E).obj (op p)) p := by
          change E.map (Pi.π (fun p : ℕ => T.obj (op p)) p) -
              E.map (Pi.π (fun p : ℕ => T.obj (op p)) (p + 1)) ≫
                E.map (T.map (homOfLE (Nat.le_succ p)).op) =
            (piComparison E (fun p : ℕ => T.obj (op p)) ≫
              sequentialDifference (T ⋙ E)) ≫
                Pi.π (fun p : ℕ => (T ⋙ E).obj (op p)) p
          simp only [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
            piComparison_comp_π, piComparison_comp_π_assoc, Functor.comp_map]
  letI : Epi ((sequentialDifference T).f n ≫ e.hom) := by
    rw [he]
    infer_instance
  exact (epi_comp_iff_of_isIso ((sequentialDifference T).f n) e.hom).1 inferInstance

/-- The cochain Roos difference is epic for degreewise split successor maps. -/
theorem sequentialDifference_epi_of_degreewise_sections
    (T : ℕᵒᵖ ⥤ CochainComplex D ℤ)
    (s : ∀ p : ℕ, ∀ n : ℤ, (T.obj (op p)).X n ⟶ (T.obj (op (p + 1))).X n)
    (hs : ∀ p : ℕ, ∀ n : ℤ,
      s p n ≫ (T.map (homOfLE (Nat.le_succ p)).op).f n = 𝟙 _) :
    Epi (sequentialDifference T) :=
  HomologicalComplex.epi_of_epi_f _
    (fun n => sequentialDifference_f_epi_of_degreewise_sections T s hs n)

/-- The Roos kernel sequence makes a limit of acyclic degreewise split towers acyclic. -/
theorem limit_acyclic_of_degreewise_sections
    (T : ℕᵒᵖ ⥤ CochainComplex D ℤ) [HasLimit T]
    (hT : ∀ p : ℕ, (T.obj (op p)).Acyclic)
    (s : ∀ p : ℕ, ∀ n : ℤ, (T.obj (op p)).X n ⟶ (T.obj (op (p + 1))).X n)
    (hs : ∀ p : ℕ, ∀ n : ℤ,
      s p n ≫ (T.map (homOfLE (Nat.le_succ p)).op).f n = 𝟙 _) :
    (limit T).Acyclic := by
  have hP : (sequentialProduct T).Acyclic :=
    product_acyclic_of_exact_countable_products (fun p => T.obj (op p)) hT
  let S := sequentialLimitShortComplex T
  have hS : S.ShortExact where
    exact := sequentialLimitShortComplex_exact T
    mono_f := inferInstance
    epi_g := sequentialDifference_epi_of_degreewise_sections T s hs
  intro n
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ n).2
  have he := hS.homology_exact₁ (n - 1) n (by change (n - 1) + 1 = n; omega)
  exact he.isZero_X₂
    ((hP (n - 1)).isZero_homology.eq_zero_of_src _)
    ((hP n).isZero_homology.eq_zero_of_tgt _)

end ExactProducts

section HomLimits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasLimitsOfShape ℕᵒᵖ C] (A : CochainComplex C ℤ)

/-- The Hom complex of a tower limit is acyclic when the Hom-complex
stages are acyclic and successor maps have degreewise right inverses.
Exact countable products are used in abelian groups. -/
theorem HomComplex.limit_acyclic_of_degreewise_sections
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (hT : ∀ p : ℕ, (CochainComplex.HomComplex A (T.obj (op p))).Acyclic)
    (s : ∀ p : ℕ, ∀ n : ℤ, (T.obj (op p)).X n ⟶ (T.obj (op (p + 1))).X n)
    (hs : ∀ p : ℕ, ∀ n : ℤ,
      s p n ≫ (T.map (homOfLE (Nat.le_succ p)).op).f n = 𝟙 _) :
    (CochainComplex.HomComplex A (limit T)).Acyclic := by
  have hL : (limit (T ⋙ HomComplex.functorRight A)).Acyclic :=
    CochainComplex.limit_acyclic_of_degreewise_sections (T ⋙ HomComplex.functorRight A) hT
      (fun p n => HomComplex.gradedSection A (s p) n)
      (fun p n => HomComplex.towerGradedSection_comp A T s hs p n)
  intro n
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ n).2
  exact (hL n).isZero_homology.of_iso
    (HomologicalComplex.homologyMapIso (HomComplex.limitIso A T) n)

end HomLimits

section KInjective

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The Hom complex from an acyclic source to a K-injective target
is acyclic in every integer degree. -/
theorem HomComplex.acyclic_of_isKInjective
    (A B : CochainComplex C ℤ) [B.IsKInjective] (hA : A.Acyclic) :
    (CochainComplex.HomComplex A B).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1)
    ((ComplexShape.up ℤ).prev_eq' (by change (n - 1) + 1 = n; omega))
    ((ComplexShape.up ℤ).next_eq' (by rfl))]
  apply (ShortComplex.ab_exact_iff _).2
  intro z hz
  have hz' : HomComplex.δ n (n + 1) z = 0 := hz
  let c := HomComplex.Cocycle.mk z (n + 1) rfl hz'
  obtain ⟨b, hb⟩ := IsKInjective.eq_δ_of_cocycle c hA (n - 1) (by omega)
  exact ⟨b, hb⟩

/-- Acyclicity of Hom complexes from all acyclic sources implies
K-injectivity. -/
theorem isKInjective_of_homComplex_acyclic (B : CochainComplex C ℤ)
    (hB : ∀ (A : CochainComplex C ℤ), A.Acyclic →
      (CochainComplex.HomComplex A B).Acyclic) : B.IsKInjective where
  nonempty_homotopy_zero {A} f hA := by
    have he := hB A hA 0
    rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1
      ((ComplexShape.up ℤ).prev_eq' (by simp))
      ((ComplexShape.up ℤ).next_eq' (by rfl))] at he
    have h := (ShortComplex.ab_exact_iff _).1 he
    obtain ⟨b, hb⟩ := h (HomComplex.Cochain.ofHom f)
      (by exact HomComplex.δ_ofHom f)
    exact ⟨(HomComplex.Cochain.equivHomotopy f 0).symm
      ⟨b, by simpa only [HomComplex.Cochain.ofHom_zero, add_zero] using hb.symm⟩⟩

variable [HasCountableProducts C]

local instance : HasLimitsOfShape ℕᵒᵖ C where
  has_limit F := hasLimit_of_equalizer_and_product F

/-- An inverse limit of K-injective cochain complexes is K-injective
for degreewise split successor maps. Countable-product exactness is used
in the abelian-group Hom towers. -/
theorem isKInjective_limit_of_degreewise_sections
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (hT : ∀ p : ℕ, (T.obj (op p)).IsKInjective)
    (s : ∀ p : ℕ, ∀ n : ℤ, (T.obj (op p)).X n ⟶ (T.obj (op (p + 1))).X n)
    (hs : ∀ p : ℕ, ∀ n : ℤ,
      s p n ≫ (T.map (homOfLE (Nat.le_succ p)).op).f n = 𝟙 _) :
    (limit T).IsKInjective := by
  apply isKInjective_of_homComplex_acyclic
  intro A hA
  apply HomComplex.limit_acyclic_of_degreewise_sections A T
  · intro p
    letI := hT p
    exact HomComplex.acyclic_of_isKInjective A (T.obj (op p)) hA
  · exact s
  · exact hs

end KInjective

end CochainComplex
