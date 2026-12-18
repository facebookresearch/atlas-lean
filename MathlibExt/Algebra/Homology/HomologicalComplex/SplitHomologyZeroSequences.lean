/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologySequenceRetractions
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitNativeHomologyCoefficients

/-!
# Actual native homology zero-complex sequences and coefficient transport

For a short complex \(S\) of native shape-\(c\) complexes, retain the existing
native homology zero complexes \(H^0(S.X_j)\) and their original induced maps.
These form the actual homology zero-complex short sequence.

An actual splitting of the original homology sequence in every degree gives
a native splitting of this zero-complex sequence. For actual splittings of
the three source complexes, the published canonical coefficient complex
comparisons give an isomorphism
\(H^0(F(S))\cong F(H^0(S))\). Mapping and transporting the original
zero-complex sequence splitting earns target short exactness. No new zero
complex or coefficient comparison is constructed; the existing factories
are reused on the three original terms.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I}

/-- **The actual native homology zero-complex short sequence.** For abelian
\(C\), arbitrary shape \(c\), and original short complex \(S\) of
complexes, use terms \(H^0(S.X_1),H^0(S.X_2),H^0(S.X_3)\) and the existing
native maps induced by the two original arrows of \(S\).

Source: derived here. -/
def nativeHomologyZeroSequence (S : ShortComplex (HomologicalComplex C c)) :
    ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (homologyZeroComplexMap S.f) (homologyZeroComplexMap S.g) (by
    apply HomologicalComplex.hom_ext
    intro i
    change homologyMap S.f i ≫ homologyMap S.g i = 0
    rw [← homologyMap_comp, S.zero, homologyMap_zero])

/-- **Original degreewise homology splittings give a native zero-sequence splitting.**
Let \(S\) be a short complex of shape-\(c\) complexes in abelian \(C\),
with actual native splittings \(h_i\) of each original \(H_i(S)\). Their
original retractions and sections are complex maps between the existing
zero-differential homology complexes and give a splitting of \(H^0(S)\).

Source: derived here. -/
def nativeHomologyZeroSequenceSplitting (S : ShortComplex (HomologicalComplex C c))
    (h : ∀ i, (ordinaryHomologySequence S i).Splitting) :
    (nativeHomologyZeroSequence S).Splitting where
  r :=
    { f := fun i => (h i).r
      comm' := by intro i j hij; simp [homologyZeroComplex_d] }
  s :=
    { f := fun i => (h i).s
      comm' := by intro i j hij; simp [homologyZeroComplex_d] }
  f_r := by
    apply HomologicalComplex.hom_ext
    intro i
    exact (h i).f_r
  s_g := by
    apply HomologicalComplex.hom_ext
    intro i
    exact (h i).s_g
  id := by
    apply HomologicalComplex.hom_ext
    intro i
    exact (h i).id

/-- **The original degreewise split homology sequence is short exact as zero complexes.**
For abelian \(C\), arbitrary \(S,c\), and actual native source splittings
\(h_i\), the actual zero-complex sequence \(H^0(S)\) is short exact. This
is earned from its original componentwise retractions and sections.

Source: derived here. -/
theorem nativeHomologyZeroSequence_shortExact (S : ShortComplex (HomologicalComplex C c))
    (h : ∀ i, (ordinaryHomologySequence S i).Splitting) :
    (nativeHomologyZeroSequence S).ShortExact :=
  (nativeHomologyZeroSequenceSplitting S h).shortExact

private theorem nativeHomologyComplexCoefficient_inv_source
    {K L : HomologicalComplex C c} (s : Splitting K) (t : Splitting L) (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] :
    (s.nativeHomologyCoefficientComplexIso F).inv ≫
        (F.mapHomologicalComplex c).map (homologyZeroComplexMap φ) =
      homologyZeroComplexMap ((F.mapHomologicalComplex c).map φ) ≫
        (t.nativeHomologyCoefficientComplexIso F).inv := by
  apply (cancel_mono (t.nativeHomologyCoefficientComplexIso F).hom).mp
  rw [Category.assoc, Splitting.nativeHomologyCoefficientComplexIso_source_naturality,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **The published canonical complex comparisons give the native zero-sequence iso.**
For abelian \(C,D\), arbitrary \(S,c\), actual splittings \(s_j\) of the
three original complexes, and additive \(F:C\to D\), the published term
isomorphisms give \(H^0(F(S))\cong F(H^0(S))\) with the two original sequence maps.

Source: derived here. -/
def nativeHomologyZeroSequenceCoefficientIso (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] :
    nativeHomologyZeroSequence (S.map (F.mapHomologicalComplex c)) ≅
      (nativeHomologyZeroSequence S).map (F.mapHomologicalComplex c) :=
  ShortComplex.isoMk (s₁.nativeHomologyCoefficientComplexIso F).symm
    (s₂.nativeHomologyCoefficientComplexIso F).symm (s₃.nativeHomologyCoefficientComplexIso F).symm
    (nativeHomologyComplexCoefficient_inv_source s₁ s₂ S.f F)
    (nativeHomologyComplexCoefficient_inv_source s₂ s₃ S.g F)

/-- **Actual degreewise source splittings earn the mapped native zero-sequence splitting.**
For original \(S,s_j,c\), actual source homology splittings \(h_i\), and
additive \(F:C\to D\), map the original zero-complex sequence splitting
and transport it through the published canonical term comparisons. This gives
the actual native splitting of \(H^0(F(S))\).

Source: derived here. -/
def mappedNativeHomologyZeroSequenceSplitting (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (h : ∀ i, (ordinaryHomologySequence S i).Splitting) (F : C ⥤ D) [F.Additive] :
    (nativeHomologyZeroSequence (S.map (F.mapHomologicalComplex c))).Splitting :=
  ((nativeHomologyZeroSequenceSplitting S h).map (F.mapHomologicalComplex c)).ofIso
    (nativeHomologyZeroSequenceCoefficientIso S s₁ s₂ s₃ F).symm

/-- **Both native zero-complex coefficient sequences are actually short exact.**
With abelian \(C,D\), arbitrary \(S,c\), actual source term splittings
\(s_j\), original homology splittings \(h_i\), and additive \(F\), both
\(F(H^0(S))\) and \(H^0(F(S))\) are short exact. No global \(F\) exactness is assumed.

Source: derived here. -/
theorem nativeHomologyZeroSequence_coefficients_shortExact
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (h : ∀ i, (ordinaryHomologySequence S i).Splitting) (F : C ⥤ D) [F.Additive] :
    ((nativeHomologyZeroSequence S).map (F.mapHomologicalComplex c)).ShortExact ∧
      (nativeHomologyZeroSequence (S.map (F.mapHomologicalComplex c))).ShortExact :=
  ⟨((nativeHomologyZeroSequenceSplitting S h).map (F.mapHomologicalComplex c)).shortExact,
    (mappedNativeHomologyZeroSequenceSplitting S s₁ s₂ s₃ h F).shortExact⟩

end HomologicalComplex
