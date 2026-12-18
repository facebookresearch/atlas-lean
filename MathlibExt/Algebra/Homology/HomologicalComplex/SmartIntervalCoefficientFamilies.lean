/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalOneSidedComparisons

/-!
# Actual diagrams of interval comparisons for coefficient families

For a category `J`, a functor `F : J ⥤ (C ⥤ D)` specifies actual coefficient
functors and their possibly noninvertible arrows. Objectwise additivity gives
the original mapped-interval diagram and the interval-of-mapped-complex diagram.
Their one-sided interval comparisons form a natural isomorphism when the source
has the relevant strict term bound and every coefficient functor preserves only
the remaining literal local kernel or cokernel. Finite `J` gives finite coefficient
diagrams without changing the maps or introducing stronger exactness hypotheses.

Source: the actual native coefficient maps of complexes and smart truncation
functors, together with the earned one-sided interval comparison squares.
-/

@[expose] public section

universe vC uC vD uD vJ uJ

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {J : Type uJ} [Category.{vJ} J]

/-- **The actual mapped-interval coefficient-family diagram.**
For abelian `C,D`, category `J`, actual `F : J ⥤ (C ⥤ D)` with each `F.obj j`
additive, integer cochain `K` and cuts `a,b`, the original coefficient arrows give
\[
 j\longmapsto F_j(\tau_{\le b}\tau_{\ge a}K),\qquad
 (i\xrightarrow{f}j)\longmapsto(Ff)_{\tau_{\le b}\tau_{\ge a}K}.
\]

Source: derived here by the native mapped-complex coefficient components. -/
noncomputable def smartIntervalMappedFamily (F : J ⥤ (C ⥤ D))
    [∀ j, (F.obj j).Additive] (K : CochainComplex C ℤ) (a b : ℤ) :
    J ⥤ CochainComplex D ℤ where
  obj j := ((F.obj j).mapHomologicalComplex (.up ℤ)).obj ((K.truncGE a).truncLE b)
  map f := ((F.map f).mapHomologicalComplex (.up ℤ)).app ((K.truncGE a).truncLE b)
  map_id j := by rw [F.map_id]; rfl
  map_comp f g := by rw [F.map_comp]; rfl

/-- **The actual interval-of-coefficients family diagram.**
For the same abelian `C,D`, category `J`, additive coefficient family `F`,
integer `K,a,b`, apply the two native truncation functors to each actual component:
\[
 j\longmapsto\tau_{\le b}\tau_{\ge a}(F_jK),\qquad
 f\longmapsto\tau_{\le b}\tau_{\ge a}((Ff)_K).
\]

Source: derived here by the two native smart truncation functors on actual coefficients. -/
noncomputable def smartIntervalTargetFamily (F : J ⥤ (C ⥤ D))
    [∀ j, (F.obj j).Additive] (K : CochainComplex C ℤ) (a b : ℤ) :
    J ⥤ CochainComplex D ℤ where
  obj j := ((((F.obj j).mapHomologicalComplex (.up ℤ)).obj K).truncGE a).truncLE b
  map f := truncLEMap
    (truncGEMap (((F.map f).mapHomologicalComplex (.up ℤ)).app K) a) b
  map_id j := by
    rw [F.map_id]
    change ((embeddingUpIntLE b).truncLEFunctor D).map
      (((embeddingUpIntGE a).truncGEFunctor D).map (𝟙 _)) = 𝟙 _
    rw [Functor.map_id, Functor.map_id]
  map_comp f g := by
    rw [F.map_comp]
    change ((embeddingUpIntLE b).truncLEFunctor D).map
      (((embeddingUpIntGE a).truncGEFunctor D).map
        ((((F.map f).mapHomologicalComplex (.up ℤ)).app K) ≫
          (((F.map g).mapHomologicalComplex (.up ℤ)).app K))) = _
    rw [Functor.map_comp, Functor.map_comp]

/-- **An actual coefficient-family transformation on the mapped intervals.**
For abelian `C,D`, category `J`, objectwise additive `F,G : J ⥤ (C ⥤ D)`,
arbitrary `σ : F ⟶ G`, and integer complex `K` with cuts `a,b`, the actual
coefficient components yield the original family map
\[
 \{F_j(\tau_{\le b}\tau_{\ge a}K)\}_j
   \longrightarrow\{G_j(\tau_{\le b}\tau_{\ge a}K)\}_j.
\]

Source: derived here from `σ.naturality` and native mapped-complex coefficient components. -/
noncomputable def smartIntervalMappedFamilyMap
    {F G : J ⥤ (C ⥤ D)} [∀ j, (F.obj j).Additive] [∀ j, (G.obj j).Additive]
    (σ : F ⟶ G) (K : CochainComplex C ℤ) (a b : ℤ) :
    smartIntervalMappedFamily F K a b ⟶ smartIntervalMappedFamily G K a b where
  app j := ((σ.app j).mapHomologicalComplex (.up ℤ)).app ((K.truncGE a).truncLE b)
  naturality i j f := by
    exact congrArg (fun τ => (τ.mapHomologicalComplex (.up ℤ)).app
      ((K.truncGE a).truncLE b)) (σ.naturality f)

/-- **An actual coefficient-family transformation on the target intervals.**
For the same abelian categories, category `J`, additive coefficient families,
arbitrary `σ : F ⟶ G`, integer `K,a,b`, the two native truncation functors give
\[
 \{\tau_{\le b}\tau_{\ge a}(F_jK)\}_j
   \longrightarrow\{\tau_{\le b}\tau_{\ge a}(G_jK)\}_j.
\]

Source: derived here by the two native functors from the original `σ.naturality` square. -/
noncomputable def smartIntervalTargetFamilyMap
    {F G : J ⥤ (C ⥤ D)} [∀ j, (F.obj j).Additive] [∀ j, (G.obj j).Additive]
    (σ : F ⟶ G) (K : CochainComplex C ℤ) (a b : ℤ) :
    smartIntervalTargetFamily F K a b ⟶ smartIntervalTargetFamily G K a b where
  app j := truncLEMap (truncGEMap (((σ.app j).mapHomologicalComplex (.up ℤ)).app K) a) b
  naturality i j f := by
    have h := congrArg (fun τ => (τ.mapHomologicalComplex (.up ℤ)).app K)
      (σ.naturality f)
    have h' := congrArg ((embeddingUpIntGE a).truncGEFunctor D).map h
    have h'' := congrArg ((embeddingUpIntLE b).truncLEFunctor D).map h'
    simpa only [Functor.map_comp] using h''

/-- **A strictly upper-supported interval gives a one-sided family NatIso.**
For abelian `C,D`, category `J`, objectwise additive `F : J ⥤ (C ⥤ D)`,
integer `K,a,b`, assume actual strict upper support at `b` and that every `F_j`
preserves only the original incoming cokernel at `a`. The actual family arrows
commute with the earned interval comparisons:
\[
 \{F_j(\tau_{\le b}\tau_{\ge a}K)\}_j\simeq
   \{\tau_{\le b}\tau_{\ge a}(F_jK)\}_j.
\]

Source: derived here from the one-sided interval Iso and actual coefficient naturality. -/
noncomputable def smartIntervalUpperSupportedFamilyIso (F : J ⥤ (C ⥤ D))
    [∀ j, (F.obj j).Additive] (K : CochainComplex C ℤ) (a b : ℤ) [K.IsStrictlyLE b]
    [∀ j, PreservesColimit (parallelPair (K.sc a).f 0) (F.obj j)] :
    smartIntervalMappedFamily F K a b ≅ smartIntervalTargetFamily F K a b :=
  NatIso.ofComponents (fun j => smartIntervalIsoOfStrictlyLE K (F.obj j) a b) (by
    intro i j f
    letI := smartInterval_preservesKernel_of_strictlyLE K (F.obj i) a b
    letI := smartInterval_preservesKernel_of_strictlyLE K (F.obj j) a b
    exact smartIntervalCoefficientIso_coefficient K (F.map f) a b)

/-- **A strictly lower-supported interval gives the dual one-sided family NatIso.**
For abelian `C,D`, category `J`, objectwise additive coefficient family `F`,
integer `K,a,b`, assume actual strict lower support at `a` and that each `F_j`
preserves the outgoing kernel at `b` of `K.truncGE a`. Then the original arrows give
\[
 \{F_j(\tau_{\le b}\tau_{\ge a}K)\}_j\simeq
   \{\tau_{\le b}\tau_{\ge a}(F_jK)\}_j.
\]

Source: derived here from the lower-supported interval Iso and actual coefficient squares. -/
noncomputable def smartIntervalLowerSupportedFamilyIso (F : J ⥤ (C ⥤ D))
    [∀ j, (F.obj j).Additive] (K : CochainComplex C ℤ) (a b : ℤ) [K.IsStrictlyGE a]
    [∀ j, PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) (F.obj j)] :
    smartIntervalMappedFamily F K a b ≅ smartIntervalTargetFamily F K a b :=
  NatIso.ofComponents (fun j => smartIntervalIsoOfStrictlyGE K (F.obj j) a b) (by
    intro i j f
    letI := smartInterval_preservesCokernel_of_strictlyGE K (F.obj i) a
    letI := smartInterval_preservesCokernel_of_strictlyGE K (F.obj j) a
    exact smartIntervalCoefficientIso_coefficient K (F.map f) a b)

/-- **Noninvertible family transformations commute with the upper-supported NatIso.**
For abelian `C,D`, category `J`, additive `F,G : J ⥤ (C ⥤ D)`, arbitrary
`σ : F ⟶ G`, integer `K,a,b`, strict upper support at `b`, and the original
incoming cokernel preservation for every coefficient, the original family square is
\[
 \sigma_{\mathrm{mapped}}\,w_G^{\le b}
    =w_F^{\le b}\,\sigma_{\mathrm{interval}}.
\]

Source: derived here from the actual interval coefficient square at each original vertex. -/
lemma smartIntervalUpperSupportedFamilyIso_naturality
    {F G : J ⥤ (C ⥤ D)} [∀ j, (F.obj j).Additive] [∀ j, (G.obj j).Additive]
    (σ : F ⟶ G) (K : CochainComplex C ℤ) (a b : ℤ) [K.IsStrictlyLE b]
    [∀ j, PreservesColimit (parallelPair (K.sc a).f 0) (F.obj j)]
    [∀ j, PreservesColimit (parallelPair (K.sc a).f 0) (G.obj j)] :
    smartIntervalMappedFamilyMap σ K a b ≫ (smartIntervalUpperSupportedFamilyIso G K a b).hom =
      (smartIntervalUpperSupportedFamilyIso F K a b).hom ≫
        smartIntervalTargetFamilyMap σ K a b := by
  apply NatTrans.ext'
  funext j
  letI := smartInterval_preservesKernel_of_strictlyLE K (F.obj j) a b
  letI := smartInterval_preservesKernel_of_strictlyLE K (G.obj j) a b
  exact smartIntervalCoefficientIso_coefficient K (σ.app j) a b

/-- **Noninvertible family transformations commute with the lower-supported NatIso.**
For the same abelian categories, category `J`, additive families, arbitrary
`σ : F ⟶ G`, integer `K,a,b`, strict lower support at `a`, and every actual
outgoing lower-cut kernel preservation at `b`, the original family square gives
\[
 \sigma_{\mathrm{mapped}}\,w_G^{\ge a}
    =w_F^{\ge a}\,\sigma_{\mathrm{interval}}.
\]

Source: derived here from the actual lower-supported coefficient square at each vertex. -/
lemma smartIntervalLowerSupportedFamilyIso_naturality
    {F G : J ⥤ (C ⥤ D)} [∀ j, (F.obj j).Additive] [∀ j, (G.obj j).Additive]
    (σ : F ⟶ G) (K : CochainComplex C ℤ) (a b : ℤ) [K.IsStrictlyGE a]
    [∀ j, PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) (F.obj j)]
    [∀ j, PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) (G.obj j)] :
    smartIntervalMappedFamilyMap σ K a b ≫ (smartIntervalLowerSupportedFamilyIso G K a b).hom =
      (smartIntervalLowerSupportedFamilyIso F K a b).hom ≫
        smartIntervalTargetFamilyMap σ K a b := by
  apply NatTrans.ext'
  funext j
  letI := smartInterval_preservesCokernel_of_strictlyGE K (F.obj j) a
  letI := smartInterval_preservesCokernel_of_strictlyGE K (G.obj j) a
  exact smartIntervalCoefficientIso_coefficient K (σ.app j) a b

end CochainComplex
