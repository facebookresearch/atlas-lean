/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.DegreewiseSplitConnectingDiagrams
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitExact

/-!
# Original source maps and contractible middle connecting readouts

For actual degreewise split short complexes \(S,T\), retain an arbitrary
original map \(\phi:S\to T\). Native connecting-map naturality and the
existing outer canonical homology comparisons make the coefficient connecting
readouts natural in \(\phi\). No compatibility of independently chosen
reverse maps is required.

A given original contracting homotopy of the middle complex earns its
splitting and all original homology zeros. Every additive coefficient then
has an invertible actual mapped connecting map and connecting readout.
These statements reuse the original native factories and neither assume nor
assert an equality with a proposed \(F(\delta_S)\).

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I}
  {S T : ShortComplex (HomologicalComplex C c)}

private theorem canonical_homology_source_inv_square
    {K L : HomologicalComplex C c} (s : Splitting K) (t : Splitting L) (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (i : I) :
    F.map (homologyMap φ i) ≫ (t.mapHomologyIso F i).inv =
      (s.mapHomologyIso F i).inv ≫ homologyMap ((F.mapHomologicalComplex c).map φ) i := by
  apply (cancel_mono (t.mapHomologyIso F i).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    Splitting.mapHomologyIso_naturality s t φ F i, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- **Arbitrary original short-complex maps preserve the actual connecting readouts.**
For abelian \(C,D\), shape \(c\), original \(\phi:S\to T\), degreewise
splittings \(t^S,t^T\), and independently selected outer complex splittings,
additive \(F\) transports the native source connecting square to the original
coefficient homology objects. Only the actual \(S,T,\phi\) maps are used.

Source: derived here. -/
theorem degreewiseSplitCoefficientConnecting_source_naturality
    (φ : S ⟶ T)
    (tS : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (tT : ∀ k, (T.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₃ : Splitting S.X₃)
    (u₁ : Splitting T.X₁) (u₃ : Splitting T.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) :
    degreewiseSplitCoefficientConnecting tS s₁ s₃ F i j hij ≫ F.map (homologyMap φ.τ₁ j) =
      F.map (homologyMap φ.τ₃ i) ≫ degreewiseSplitCoefficientConnecting tT u₁ u₃ F i j hij := by
  let a := (s₃.mapHomologyIso F i).inv
  let b := (u₃.mapHomologyIso F i).inv
  let dS := (mappedDegreewiseSplitShortExact tS F).δ i j hij
  let dT := (mappedDegreewiseSplitShortExact tT F).δ i j hij
  let u := homologyMap ((F.mapHomologicalComplex c).map φ.τ₃) i
  let v := homologyMap ((F.mapHomologicalComplex c).map φ.τ₁) j
  let p := (s₁.mapHomologyIso F j).hom
  let q := (u₁.mapHomologyIso F j).hom
  let f := F.map (homologyMap φ.τ₃ i)
  let g := F.map (homologyMap φ.τ₁ j)
  have hp : p ≫ g = v ≫ q :=
    (Splitting.mapHomologyIso_naturality s₁ u₁ φ.τ₁ F j).symm
  have hd : dS ≫ v = u ≫ dT :=
    HomologySequence.δ_naturality ((F.mapHomologicalComplex c).mapShortComplex.map φ)
      (mappedDegreewiseSplitShortExact tS F) (mappedDegreewiseSplitShortExact tT F) i j hij
  have ha : f ≫ b = a ≫ u := canonical_homology_source_inv_square s₃ u₃ φ.τ₃ F i
  change (a ≫ dS ≫ p) ≫ g = f ≫ (b ≫ dT ≫ q)
  calc
    _ = a ≫ (dS ≫ (p ≫ g)) := by simp only [Category.assoc]
    _ = a ≫ (dS ≫ (v ≫ q)) := congrArg (fun m => a ≫ (dS ≫ m)) hp
    _ = a ≫ ((dS ≫ v) ≫ q) := by simp only [Category.assoc]
    _ = a ≫ ((u ≫ dT) ≫ q) := congrArg (fun m => a ≫ (m ≫ q)) hd
    _ = (a ≫ u) ≫ (dT ≫ q) := by simp only [Category.assoc]
    _ = (f ≫ b) ≫ (dT ≫ q) := congrArg (fun m => m ≫ (dT ≫ q)) ha.symm
    _ = f ≫ (b ≫ dT ≫ q) := by simp only [Category.assoc]

/-- **The actual source connecting readout is independent of degreewise certificates.**
For abelian \(C,D\), fixed original \(S\), outer splittings \(s_1,s_3\),
additive \(F\), and \(c(i,j)\), two actual degreewise splitting certificates
produce the same native connecting readout. They earn short exactness of the
same actual mapped sequence; its native proof data is propositional.

Source: derived here. -/
theorem degreewiseSplitCoefficientConnecting_degreewise_eq
    (t t' : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) :
    degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij =
      degreewiseSplitCoefficientConnecting t' s₁ s₃ F i j hij := rfl

/-- **A given contracting homotopy earns all original middle homology zeros.**
For abelian \(C\), an arbitrary-shape complex \(K\), and an actual native
\(h:1_K\simeq0\), every \(H_i(K)\) is a zero object. The identity and
zero homology maps are identified by the native homotopy theorem.

Source: derived here. -/
theorem originalContractingHomotopy_homology_isZero
    (K : HomologicalComplex C c) (h : Homotopy (𝟙 K) 0) (i : I) :
    IsZero (K.homology i) := by
  rw [IsZero.iff_id_eq_zero]
  simpa only [homologyMap_id, homologyMap_zero] using h.homologyMap_eq i

/-- **An actual contractible middle earns every mapped connecting-map isomorphism.**
For original degreewise split \(S\), actual \(h:1_{S.X_2}\simeq0\),
additive \(F:C\to D\), and \(c(i,j)\), the native mapped \(\delta_F\)
is invertible. The existing contracting-homotopy splitting and canonical
middle homology comparisons earn the needed mapped zeros.

Source: derived here. -/
theorem degreewiseSplitMappedConnecting_isIso_of_contractible_middle
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (h : Homotopy (𝟙 S.X₂) 0) (F : C ⥤ D) [F.Additive]
    (i j : I) (hij : c.Rel i j) :
    IsIso ((mappedDegreewiseSplitShortExact t F).δ i j hij) :=
  degreewiseSplitMappedConnecting_isIso t (Splitting.ofHomotopyIdZero h) F i j hij
    (originalContractingHomotopy_homology_isZero S.X₂ h i)
    (originalContractingHomotopy_homology_isZero S.X₂ h j)

/-- **The actual original-homology connecting readout is then invertible.**
For the same contractible-middle source data, outer native splittings
\(s_1,s_3\), additive \(F\), and \(c(i,j)\), the actual coefficient
connecting readout is an isomorphism. No output comparison is supplied as an input.

Source: derived here. -/
theorem degreewiseSplitCoefficientConnecting_isIso_of_contractible_middle
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (h : Homotopy (𝟙 S.X₂) 0) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) :
    IsIso (degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij) :=
  degreewiseSplitCoefficientConnecting_isIso t s₁ (Splitting.ofHomotopyIdZero h) s₃ F i j hij
    (originalContractingHomotopy_homology_isZero S.X₂ h i)
    (originalContractingHomotopy_homology_isZero S.X₂ h j)

/-- **An actual contractible middle gives the given coefficient connecting-diagram iso.**
For abelian \(C,D\), degreewise split \(S\), outer splittings \(s_1,s_3\),
actual middle contracting homotopy \(h\), \(c(i,j)\), and a given diagram
\(U\) of additive coefficient functors, the actual connecting readouts form
a natural isomorphism. All given coefficient arrows may be noninvertible.

Source: derived here. -/
def degreewiseSplitConnectingDiagramIso_of_contractible_middle
    {J : Type*} [Category J]
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (h : Homotopy (𝟙 S.X₂) 0) (s₃ : Splitting S.X₃)
    (i j : I) (hij : c.Rel i j) (U : J ⥤ C ⥤ D) [∀ k, (U.obj k).Additive] :
    U ⋙ (evaluation C D).obj (S.X₃.homology i) ≅
      U ⋙ (evaluation C D).obj (S.X₁.homology j) :=
  degreewiseSplitConnectingDiagramIso t s₁ (Splitting.ofHomotopyIdZero h) s₃ i j hij
    (originalContractingHomotopy_homology_isZero S.X₂ h i)
    (originalContractingHomotopy_homology_isZero S.X₂ h j) U

end HomologicalComplex
