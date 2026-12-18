/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientCompositionWeakPreservation

/-!
# Explicit actual incoming and outgoing rows of coefficient composition defects

For an actually exact incoming-zero S and zero-preserving F : C ⥤ D,G : D ⥤ E,
the native composition tail identifies with the actual row
G(D_L(S,F))→D_L(S,F⋙G)→D_L(S.map F,G). Its exactness and epic last map
are transported from the existing native six-term sequence.

For an actually exact outgoing-zero S, the native composition head identifies
with D_R(S.map F,G)→D_R(S,F⋙G)→G(D_R(S,F)), with monic first map.
The maps below are explicit native sequence maps conjugated by the proved
object isomorphisms, not expected row maps supplied as hypotheses.

All abelian categories have independent universes. No global coefficient
exactness or preservation of arbitrary diagrams is assumed. Products are diagrammatic.

Source: actual native composition exactness and the proved coefficient-defect object
identifications.
-/

public section

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {E : Type uE} [Category.{vE} E] [Abelian E]

/-- **The actual native incoming composition tail gives the explicit coefficient-defect row.**

For C,D,E,F,G and actual S.Exact with S.f=0, the computed row is
\[
 G(D_L(S,F))\longrightarrow D_L(S,F\star G)
 \longrightarrow D_L(S\mathrm{map}F,G).
\]
Both arrows are conjugates of the native six-term tail maps by the proved
actual object isomorphisms.

Source: native incoming composition sequence and its tail object identifications. -/
noncomputable def incomingCoefficientDefectRow
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) : ShortComplex E := by
  let K := incomingCoefficientCompositionSequence S F G
  let hK := incomingCoefficientCompositionSequence_exact S F G
  let i3 := incomingCoefficientCompositionTailFirstIso S F G hS hf
  let i4 := incomingCoefficientCompositionMiddleIso S F G
  let i5 := incomingCoefficientCompositionLastIso S F G
  exact ShortComplex.mk
    (i3.inv ≫ K.map' 3 4 ≫ i4.hom)
    (i4.inv ≫ K.map' 4 5 ≫ i5.hom) (by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (K.map' 3 4) (K.map' 4 5) i5.hom,
        hK.toIsComplex.zero' 3 4 5, CategoryTheory.Limits.zero_comp,
        CategoryTheory.Limits.comp_zero])

/-- **The explicit incoming defect row is the original native composition tail up to actual object
isomorphisms.**

For the same categories, coefficients and actual one-zero source, with K and h
the native composition sequence and its proved exactness,
\[
 K|_{3,4,5}\cong\bigl(GD_L(S,F)\to D_L(S,F\star G)\to D_L(SF,G)\bigr).
\]
The three isomorphism components are the already-constructed native object comparisons.

Source: native ShortComplex.isoMk and the actual tail identifications. -/
noncomputable def incomingCoefficientDefectRowIso
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) :
    let h := incomingCoefficientCompositionSequence_exact S F G
    (incomingCoefficientCompositionSequence S F G).sc' h.toIsComplex 3 4 5 ≅
      incomingCoefficientDefectRow S F G hS hf := by
  exact ShortComplex.isoMk
    (incomingCoefficientCompositionTailFirstIso S F G hS hf)
    (incomingCoefficientCompositionMiddleIso S F G)
    (incomingCoefficientCompositionLastIso S F G)
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc])
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc])

/-- **The explicit incoming coefficient-defect row is native exact.**

For actual S.Exact,S.f=0 and the same arbitrary zero-preserving F,G,
\[
 \mathrm{Exact}\bigl(GD_L(S,F)\to D_L(S,F\star G)\to D_L(SF,G)\bigr).
\]
No exactness of the two functors is supplied.

Source: incomingCoefficientComposition_tail_exact and native exact_iff_of_iso. -/
lemma incomingCoefficientDefectRow_exact
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) : (incomingCoefficientDefectRow S F G hS hf).Exact :=
  (exact_iff_of_iso (incomingCoefficientDefectRowIso S F G hS hf)).mp
    (incomingCoefficientComposition_tail_exact S F G)

/-- **The explicit incoming row retains the original native epic last map.**

For the same actual one-zero source and coefficients,
\[
 \mathrm{Epi}\bigl(D_L(S,F\star G)\to D_L(SF,G)\bigr).
\]
The native tail map is epic and both object-identification factors are isomorphisms.

Source: incomingCoefficientCompositionSequence endpoint instance. -/
lemma incomingCoefficientDefectRow_last_epi
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) : Epi (incomingCoefficientDefectRow S F G hS hf).g := by
  letI : Epi ((incomingCoefficientCompositionSequence S F G).map' 4 5) :=
    (incomingCoefficientCompositionSequence_endpoints S F G).2
  change Epi ((incomingCoefficientCompositionMiddleIso S F G).inv ≫
    (incomingCoefficientCompositionSequence S F G).map' 4 5 ≫
    (incomingCoefficientCompositionLastIso S F G).hom)
  infer_instance

/-- **The actual native outgoing composition head gives the explicit coefficient-defect row.**

For C,D,E,F,G and actual S.Exact with S.g=0, the computed row is
\[
 D_R(S\mathrm{map}F,G)\longrightarrow D_R(S,F\star G)
 \longrightarrow G(D_R(S,F)).
\]
Both maps are native head maps conjugated by the proved actual object isomorphisms.

Source: native outgoing composition sequence and its head object identifications. -/
noncomputable def outgoingCoefficientDefectRow
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) : ShortComplex E := by
  let K := outgoingCoefficientCompositionSequence S F G
  let hK := outgoingCoefficientCompositionSequence_exact S F G
  let i0 := outgoingCoefficientCompositionFirstIso S F G
  let i1 := outgoingCoefficientCompositionMiddleIso S F G
  let i2 := outgoingCoefficientCompositionHeadLastIso S F G hS hg
  exact ShortComplex.mk
    (i0.inv ≫ K.map' 0 1 ≫ i1.hom)
    (i1.inv ≫ K.map' 1 2 ≫ i2.hom) (by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (K.map' 0 1) (K.map' 1 2) i2.hom,
        hK.toIsComplex.zero' 0 1 2, CategoryTheory.Limits.zero_comp,
        CategoryTheory.Limits.comp_zero])

/-- **The explicit outgoing defect row is the native composition head under actual object
comparisons.**

For the same categories, coefficients and actual outgoing-zero source,
\[
 K|_{0,1,2}\cong\bigl(D_R(SF,G)\to D_R(S,F\star G)\to GD_R(S,F)\bigr).
\]
The three object comparisons are constructed native isomorphisms.

Source: native ShortComplex.isoMk and the actual head identifications. -/
noncomputable def outgoingCoefficientDefectRowIso
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) :
    let h := outgoingCoefficientCompositionSequence_exact S F G
    (outgoingCoefficientCompositionSequence S F G).sc' h.toIsComplex 0 1 2 ≅
      outgoingCoefficientDefectRow S F G hS hg := by
  exact ShortComplex.isoMk
    (outgoingCoefficientCompositionFirstIso S F G)
    (outgoingCoefficientCompositionMiddleIso S F G)
    (outgoingCoefficientCompositionHeadLastIso S F G hS hg)
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc])
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc])

/-- **The explicit outgoing coefficient-defect row is native exact.**

For actual S.Exact,S.g=0 and arbitrary zero-preserving F,G,
\[
 \mathrm{Exact}\bigl(D_R(SF,G)\to D_R(S,F\star G)\to GD_R(S,F)\bigr).
\]
The proof transports the original native composition-head exactness.

Source: outgoingCoefficientComposition_head_exact and native exact_iff_of_iso. -/
lemma outgoingCoefficientDefectRow_exact
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) : (outgoingCoefficientDefectRow S F G hS hg).Exact :=
  (exact_iff_of_iso (outgoingCoefficientDefectRowIso S F G hS hg)).mp
    (outgoingCoefficientComposition_head_exact S F G)

/-- **The explicit outgoing row retains the original native monic first map.**

For the same actual one-zero source and coefficients,
\[
 \mathrm{Mono}\bigl(D_R(SF,G)\to D_R(S,F\star G)\bigr).
\]
The native head map is monic and both object-identification factors are isomorphisms.

Source: outgoingCoefficientCompositionSequence endpoint instance. -/
lemma outgoingCoefficientDefectRow_first_mono
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) : Mono (outgoingCoefficientDefectRow S F G hS hg).f := by
  letI : Mono ((outgoingCoefficientCompositionSequence S F G).map' 0 1) :=
    (outgoingCoefficientCompositionSequence_endpoints S F G).1
  change Mono ((outgoingCoefficientCompositionFirstIso S F G).inv ≫
    (outgoingCoefficientCompositionSequence S F G).map' 0 1 ≫
    (outgoingCoefficientCompositionMiddleIso S F G).hom)
  infer_instance

end CategoryTheory.ShortComplex

