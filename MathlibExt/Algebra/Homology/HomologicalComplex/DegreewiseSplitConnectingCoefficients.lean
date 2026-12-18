/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.DegreewiseSplitCoefficientSequences
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyFunctor
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Actual nonzero connecting readouts under degreewise split coefficients

For an original short complex \(S\) with actual degreewise splittings,
additive \(F:C\to D\) earns the native mapped short exact sequence. Its
actual native connecting map is
\(\delta_F:H_i(F(S.X_3))\to H_j(F(S.X_1))\).

Actual splittings of the two outer original complexes supply the existing
canonical homology comparisons. Their forward and inverse maps give the
coefficient readout \(F(H_i(S.X_3))\to F(H_j(S.X_1))\). Arbitrary
noninvertible coefficient transformations preserve these actual maps, by
native connecting-map naturality. No equality with \(F(\delta_S)\) is
assumed or claimed. A split middle complex with zero original homology in
the two degrees earns invertibility of the actual mapped connecting map.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I} {S : ShortComplex (HomologicalComplex C c)}

/-- **The actual coefficient connecting readout on original homology objects.**
Let \(S\) have native degreewise splittings \(t_i\), and let its outer
complexes have actual splittings \(s_1,s_3\). For additive \(F:C\to D\)
and \(c(i,j)\), compose the existing outer canonical homology comparisons
with the actual native mapped connecting map to obtain
\(F(H_i(S.X_3))\to F(H_j(S.X_1))\).

Source: derived here. -/
def degreewiseSplitCoefficientConnecting
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) :
    F.obj (S.X₃.homology i) ⟶ F.obj (S.X₁.homology j) :=
  (s₃.mapHomologyIso F i).inv ≫ (mappedDegreewiseSplitShortExact t F).δ i j hij ≫
    (s₁.mapHomologyIso F j).hom

private theorem canonical_homology_coefficient_square (K : HomologicalComplex C c)
    (s : Splitting K) (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I) :
    homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i ≫ (s.mapHomologyIso G i).hom =
      (s.mapHomologyIso F i).hom ≫ τ.app (K.homology i) := by
  letI := s.preservesLeftHomologyOf F i
  letI := s.preservesRightHomologyOf F i
  letI := s.preservesLeftHomologyOf G i
  letI := s.preservesRightHomologyOf G i
  have h : homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i =
      (s.mapHomologyIso F i).hom ≫ τ.app (K.homology i) ≫ (s.mapHomologyIso G i).inv := by
    exact ShortComplex.homologyMap_mapNatTrans (S := K.sc i) (F := F) (G := G) τ
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem canonical_homology_coefficient_inv_square (K : HomologicalComplex C c)
    (s : Splitting K) (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I) :
    τ.app (K.homology i) ≫ (s.mapHomologyIso G i).inv =
      (s.mapHomologyIso F i).inv ≫ homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i := by
  apply (cancel_mono (s.mapHomologyIso G i).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    canonical_homology_coefficient_square, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- **The actual mapped connecting map has native coefficient naturality.**
For abelian \(C,D\), original \(S,t_i\), additive \(F,G\), arbitrary
\(\tau:F\to G\), and \(c(i,j)\), the two native mapped short exact
sequences and their original coefficient morphism satisfy the native
connecting-map naturality square. Neither coefficient is assumed exact globally.

Source: derived here. -/
@[reassoc]
theorem degreewiseSplitMappedConnecting_coefficient_naturality
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G)
    (i j : I) (hij : c.Rel i j) :
    (mappedDegreewiseSplitShortExact t F).δ i j hij ≫
        homologyMap ((NatTrans.mapHomologicalComplex τ c).app S.X₁) j =
      homologyMap ((NatTrans.mapHomologicalComplex τ c).app S.X₃) i ≫
        (mappedDegreewiseSplitShortExact t G).δ i j hij := by
  exact HomologySequence.δ_naturality (S.mapNatTrans (NatTrans.mapHomologicalComplex τ c))
    (mappedDegreewiseSplitShortExact t F) (mappedDegreewiseSplitShortExact t G) i j hij

/-- **Arbitrary noninvertible coefficients preserve the actual connecting readout.**
Let \(C,D\) be abelian, let \(S\) have actual degreewise splittings \(t_i\)
and outer complex splittings \(s_1,s_3\), and let additive \(F,G\) have any
\(\tau:F\to G\). For \(c(i,j)\), the original coefficient components on
\(H_i(S.X_3),H_j(S.X_1)\) commute with the actual two connecting readouts.

Source: derived here. -/
@[reassoc]
theorem degreewiseSplitCoefficientConnecting_naturality
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₃ : Splitting S.X₃)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G)
    (i j : I) (hij : c.Rel i j) :
    τ.app (S.X₃.homology i) ≫ degreewiseSplitCoefficientConnecting t s₁ s₃ G i j hij =
      degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij ≫ τ.app (S.X₁.homology j) := by
  let a := (s₃.mapHomologyIso F i).inv
  let b := (s₃.mapHomologyIso G i).inv
  let dF := (mappedDegreewiseSplitShortExact t F).δ i j hij
  let dG := (mappedDegreewiseSplitShortExact t G).δ i j hij
  let u := homologyMap ((NatTrans.mapHomologicalComplex τ c).app S.X₃) i
  let v := homologyMap ((NatTrans.mapHomologicalComplex τ c).app S.X₁) j
  let p := (s₁.mapHomologyIso F j).hom
  let q := (s₁.mapHomologyIso G j).hom
  let t₃ := τ.app (S.X₃.homology i)
  let t₁ := τ.app (S.X₁.homology j)
  have ha : t₃ ≫ b = a ≫ u :=
    canonical_homology_coefficient_inv_square S.X₃ s₃ F G τ i
  have hd : dF ≫ v = u ≫ dG :=
    degreewiseSplitMappedConnecting_coefficient_naturality t F G τ i j hij
  have hp : v ≫ q = p ≫ t₁ := canonical_homology_coefficient_square S.X₁ s₁ F G τ j
  change t₃ ≫ (b ≫ dG ≫ q) = (a ≫ dF ≫ p) ≫ t₁
  calc
    _ = (t₃ ≫ b) ≫ (dG ≫ q) := by simp only [Category.assoc]
    _ = (a ≫ u) ≫ (dG ≫ q) := congrArg (fun m => m ≫ (dG ≫ q)) ha
    _ = a ≫ ((u ≫ dG) ≫ q) := by simp only [Category.assoc]
    _ = a ≫ ((dF ≫ v) ≫ q) := congrArg (fun m => a ≫ (m ≫ q)) hd.symm
    _ = a ≫ (dF ≫ (v ≫ q)) := by simp only [Category.assoc]
    _ = a ≫ (dF ≫ (p ≫ t₁)) := congrArg (fun m => a ≫ (dF ≫ m)) hp
    _ = (a ≫ dF ≫ p) ≫ t₁ := by simp only [Category.assoc]

/-- **The connecting readout does not depend on the outer splitting certificates.**
For original \(S,t_i\), two actual choices \(s_1,s'_1,s_3,s'_3\), additive
\(F:C\to D\), and \(c(i,j)\), the connecting readouts agree. The
existing native outer homology comparisons supply the certificate independence.

Source: derived here. -/
theorem degreewiseSplitCoefficientConnecting_eq
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ s₁' : Splitting S.X₁) (s₃ s₃' : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) :
    degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij =
      degreewiseSplitCoefficientConnecting t s₁' s₃' F i j hij := by
  unfold degreewiseSplitCoefficientConnecting
  rw [Splitting.mapHomologyIso_eq s₁ s₁' F j, Splitting.mapHomologyIso_eq s₃ s₃' F i]

/-- **A split middle complex with zero homology earns an invertible mapped connecting map.**
For actual degreewise \(S,t_i\), middle splitting \(s_2\), additive \(F\),
and \(c(i,j)\), suppose the original \(H_i(S.X_2)\) and \(H_j(S.X_2)\)
are zero objects. The existing canonical homology comparisons earn the two
mapped zeros, and the native short-exact connecting theorem makes \(\delta_F\) invertible.

Source: derived here. -/
theorem degreewiseSplitMappedConnecting_isIso
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₂ : Splitting S.X₂) (F : C ⥤ D) [F.Additive]
    (i j : I) (hij : c.Rel i j)
    (hi : IsZero (S.X₂.homology i)) (hj : IsZero (S.X₂.homology j)) :
    IsIso ((mappedDegreewiseSplitShortExact t F).δ i j hij) := by
  have hFi : IsZero (((F.mapHomologicalComplex c).obj S.X₂).homology i) :=
    (Functor.map_isZero F hi).of_iso (s₂.mapHomologyIso F i)
  have hFj : IsZero (((F.mapHomologicalComplex c).obj S.X₂).homology j) :=
    (Functor.map_isZero F hj).of_iso (s₂.mapHomologyIso F j)
  exact (mappedDegreewiseSplitShortExact t F).isIso_δ i j hij hFi hFj

/-- **The original-homology connecting readout is then an earned isomorphism.**
With the same original middle-zero and split-object data and outer splittings
\(s_1,s_3\), the two original canonical homology factors and the actual
native \(\delta_F\) make the coefficient connecting readout invertible.

Source: derived here. -/
theorem degreewiseSplitCoefficientConnecting_isIso
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j)
    (hi : IsZero (S.X₂.homology i)) (hj : IsZero (S.X₂.homology j)) :
    IsIso (degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij) := by
  letI := degreewiseSplitMappedConnecting_isIso t s₂ F i j hij hi hj
  unfold degreewiseSplitCoefficientConnecting
  infer_instance

end HomologicalComplex
