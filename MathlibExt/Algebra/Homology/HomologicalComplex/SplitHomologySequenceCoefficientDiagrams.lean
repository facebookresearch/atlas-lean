/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologySequenceRetractions

/-!
# Given coefficient diagrams of actual split homology sequences

For a short complex \(S\) of native shape-\(c\) complexes and a given
diagram \(U:J\to(C\to D)\) of additive coefficients, retain each original
arrow \(U(f)\). The two actual diagrams have terms \(H_i(U_j(S))\) and
\(U_j(H_i(S))\). The original canonical term comparisons assemble into a
natural isomorphism of these diagrams.

If the original homology sequence has an actual native splitting, every
object of both diagrams is short exact. The constructed retractions and
sections commute with every original coefficient arrow, including
noninvertible maps. The statement includes finite coefficient diagrams
without adding an unnecessary finite-index hypothesis to the general API.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uJ vJ w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {J : Type uJ} [Category.{vJ} J] {I : Type w} {c : ComplexShape I}

/-- **The given coefficient diagram of the original homology sequence.**
For abelian \(C,D\), arbitrary \(S,c,i\), category \(J\), and a given
additive-functor diagram \(U\), use the original terms \(U_j(H_i(S))\)
and native short-complex maps induced by \(U(f)\).

Source: derived here. -/
def originalHomologyCoefficientDiagram (S : ShortComplex (HomologicalComplex C c))
    (i : I) (U : J ⥤ C ⥤ D) [∀ j, (U.obj j).Additive] : J ⥤ ShortComplex D where
  obj j := (ordinaryHomologySequence S i).map (U.obj j)
  map f := (ordinaryHomologySequence S i).mapNatTrans (U.map f)
  map_id j := by
    rw [U.map_id]
    apply ShortComplex.hom_ext <;> rfl
  map_comp f g := by
    rw [U.map_comp]
    apply ShortComplex.hom_ext <;> rfl

/-- **The given coefficient diagram of actual mapped homology sequences.**
For the same \(C,D,S,c,i,J,U\), use the original native terms
\(H_i(U_j(S))\) and full homology-sequence maps induced by each given
\(U(f)\). Identity and composition are the established native coefficient-map laws.

Source: derived here. -/
def mappedHomologyCoefficientDiagram (S : ShortComplex (HomologicalComplex C c))
    (i : I) (U : J ⥤ C ⥤ D) [∀ j, (U.obj j).Additive] : J ⥤ ShortComplex D where
  obj j := ordinaryHomologySequence (S.map ((U.obj j).mapHomologicalComplex c)) i
  map {j k} f := ordinaryHomologySequenceCoefficientMap S (U.obj j) (U.obj k) (U.map f) i
  map_id j := by
    rw [U.map_id, ordinaryHomologySequenceCoefficientMap_id]
  map_comp f g := by
    rw [U.map_comp, ordinaryHomologySequenceCoefficientMap_comp]

/-- **The original canonical sequence comparisons give the coefficient diagram iso.**
Let \(S\) have actual term splittings \(s_1,s_2,s_3\) in abelian \(C\).
For arbitrary \(J,c,i\) and a given additive coefficient diagram \(U\),
the original comparisons \(H_i(U_j(S))\cong U_j(H_i(S))\) form a natural
isomorphism. No comparison diagram or inverse coefficient arrow is supplied.

Source: derived here. -/
def homologyCoefficientDiagramIso (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i : I) (U : J ⥤ C ⥤ D) [∀ j, (U.obj j).Additive] :
    mappedHomologyCoefficientDiagram S i U ≅ originalHomologyCoefficientDiagram S i U :=
  NatIso.ofComponents (fun j => ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ (U.obj j) i)
    (by intro j k f; exact ordinaryHomologySequenceCoefficientIso_naturality
      S s₁ s₂ s₃ (U.obj j) (U.obj k) (U.map f) i)

/-- **Every original coefficient-sequence object is actually short exact.**
For abelian \(C,D\), original \(S,c,i\), native splitting \(h\) of
\(H_i(S)\), category \(J\), and a given additive diagram \(U\), each
\(U_j(H_i(S))\) is short exact by mapping the original native splitting.

Source: derived here. -/
theorem originalHomologyCoefficientDiagram_shortExact
    (S : ShortComplex (HomologicalComplex C c)) (i : I)
    (h : (ordinaryHomologySequence S i).Splitting)
    (U : J ⥤ C ⥤ D) [∀ j, (U.obj j).Additive] (j : J) :
    ((originalHomologyCoefficientDiagram S i U).obj j).ShortExact :=
  (h.map (U.obj j)).shortExact

/-- **Every mapped coefficient-sequence object is actually short exact.**
For the same source splitting \(h\), actual term splittings \(s_j\), and
given additive diagram \(U\), each native \(H_i(U_j(S))\) is short exact.
The mapped splitting is transported through the original canonical component iso.

Source: derived here. -/
theorem mappedHomologyCoefficientDiagram_shortExact
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i : I) (h : (ordinaryHomologySequence S i).Splitting)
    (U : J ⥤ C ⥤ D) [∀ j, (U.obj j).Additive] (j : J) :
    ((mappedHomologyCoefficientDiagram S i U).obj j).ShortExact :=
  mappedOrdinaryHomologySequence_shortExact S s₁ s₂ s₃ i h (U.obj j)

/-- **Every given coefficient arrow preserves the derived native retraction.**
For actual \(S,s_j,c,i,h,U\), an original \(f:j\to k\) induces a full
mapped homology-sequence map whose first and second components commute with
the two derived retractions. The given arrow need not be invertible.

Source: derived here. -/
theorem mappedHomologyCoefficientDiagram_retraction
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i : I) (h : (ordinaryHomologySequence S i).Splitting)
    (U : J ⥤ C ⥤ D) [∀ j, (U.obj j).Additive] {j k : J} (f : j ⟶ k) :
    (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h (U.obj j)).r ≫
        ((mappedHomologyCoefficientDiagram S i U).map f).τ₁ =
      ((mappedHomologyCoefficientDiagram S i U).map f).τ₂ ≫
        (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h (U.obj k)).r :=
  mappedOrdinaryHomologySequenceSplitting_r_naturality
    S s₁ s₂ s₃ i h (U.obj j) (U.obj k) (U.map f)

/-- **Every given coefficient arrow preserves the derived native section.**
For the same actual source data and original \(f:j\to k\), the second
and third components of the native mapped homology-sequence map commute
with the two derived sections, including for noninvertible coefficients.

Source: derived here. -/
theorem mappedHomologyCoefficientDiagram_section
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i : I) (h : (ordinaryHomologySequence S i).Splitting)
    (U : J ⥤ C ⥤ D) [∀ j, (U.obj j).Additive] {j k : J} (f : j ⟶ k) :
    (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h (U.obj j)).s ≫
        ((mappedHomologyCoefficientDiagram S i U).map f).τ₂ =
      ((mappedHomologyCoefficientDiagram S i U).map f).τ₃ ≫
        (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h (U.obj k)).s :=
  mappedOrdinaryHomologySequenceSplitting_s_naturality
    S s₁ s₂ s₃ i h (U.obj j) (U.obj k) (U.map f)

end HomologicalComplex
