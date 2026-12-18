/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Actual finite split homology sequences under additive coefficients

For a short complex \(S\) of shape-\(c\) complexes, use its actual ordinary
homology short complex \(H_i(S)\). An original native splitting of \(S\)
maps through the native additive homology functor, so \(H_i(S)\) is split
short exact.

If the three original complexes have actual splittings, the existing
canonical \(\mathrm{mapHomologyIso}\) on their terms gives an isomorphism
\(H_i(F(S))\cong F(H_i(S))\) for any additive \(F:C\to D\) between
abelian categories. The two original arrows commute with the canonical term
comparisons. No proposed exactness of \(F\) or homology-sequence comparison
is supplied as an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I}

/-- **The original ordinary homology short complex.** For abelian \(C\),
shape \(c\), a short complex \(S\) of native complexes, and degree \(i\),
apply the native homology functor to \(S\). Its terms are
\(H_i(S.X_1),H_i(S.X_2),H_i(S.X_3)\), with the original induced homology maps.

Source: derived here. -/
abbrev ordinaryHomologySequence (S : ShortComplex (HomologicalComplex C c)) (i : I) :
    ShortComplex C := S.map (homologyFunctor C c i)

/-- **An actual split complex sequence gives a split homology sequence.** For
abelian \(C\), shape \(c\), short complex \(S\) of complexes, and its
native splitting \(h\), the actual homology sequence in degree \(i\) has
the native mapped splitting. Its retraction and section are the homology maps of \(h\).

Source: derived here. -/
def ordinaryHomologySequenceSplitting {S : ShortComplex (HomologicalComplex C c)}
    (h : S.Splitting) (i : I) : (ordinaryHomologySequence S i).Splitting :=
  h.map (homologyFunctor C c i)

/-- **The original split homology sequence is actually short exact.** Under
the abelian-category, shape, original short complex and native splitting
hypotheses, \(H_i(S)\) is short exact. This is earned from the mapped splitting.

Source: derived here. -/
theorem ordinaryHomologySequence_shortExact {S : ShortComplex (HomologicalComplex C c)}
    (h : S.Splitting) (i : I) : (ordinaryHomologySequence S i).ShortExact :=
  (ordinaryHomologySequenceSplitting h i).shortExact

/-- **The actual native homology-sequence coefficient comparison.** Let
\(S\) be a short complex of shape-\(c\) complexes in abelian \(C\), with
actual term splittings \(s_1,s_2,s_3\). For additive \(F:C\to D\), the
original canonical term isomorphisms give
\(H_i(F(S))\cong F(H_i(S))\), retaining both original sequence arrows.

Source: derived here. -/
def ordinaryHomologySequenceCoefficientIso (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i : I) :
    ordinaryHomologySequence (S.map (F.mapHomologicalComplex c)) i ≅
      (ordinaryHomologySequence S i).map F :=
  ShortComplex.isoMk (s₁.mapHomologyIso F i) (s₂.mapHomologyIso F i)
    (s₃.mapHomologyIso F i)
    (Splitting.mapHomologyIso_naturality s₁ s₂ S.f F i).symm
    (Splitting.mapHomologyIso_naturality s₂ s₃ S.g F i).symm

/-- **The coefficient comparison has its original canonical components.**
For the actual \(S,s_1,s_2,s_3,F,i\) between abelian categories, the three
forward components are exactly the native \(s_j.\mathrm{mapHomologyIso}(F,i)\).

Source: derived here. -/
theorem ordinaryHomologySequenceCoefficientIso_hom_components
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i : I) :
    (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₁ =
        (s₁.mapHomologyIso F i).hom ∧
    (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₂ =
        (s₂.mapHomologyIso F i).hom ∧
    (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₃ =
        (s₃.mapHomologyIso F i).hom := ⟨rfl, rfl, rfl⟩

/-- **The coefficient comparison is independent of all three splitting certificates.**
For an original \(S\) in abelian \(C\), two independent choices of actual
term splittings, additive \(F:C\to D\), and degree \(i\), the two native
sequence comparisons agree. The original canonical comparisons supply the independence.

Source: derived here. -/
theorem ordinaryHomologySequenceCoefficientIso_eq
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ t₁ : Splitting S.X₁) (s₂ t₂ : Splitting S.X₂) (s₃ t₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i : I) :
    ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i =
      ordinaryHomologySequenceCoefficientIso S t₁ t₂ t₃ F i := by
  apply Iso.ext
  apply ShortComplex.hom_ext
  · exact congrArg Iso.hom (Splitting.mapHomologyIso_eq s₁ t₁ F i)
  · exact congrArg Iso.hom (Splitting.mapHomologyIso_eq s₂ t₂ F i)
  · exact congrArg Iso.hom (Splitting.mapHomologyIso_eq s₃ t₃ F i)

/-- **Both actual coefficient homology sequences are short exact.** Let
\(S\) have a native splitting as a sequence of complexes in abelian \(C\).
For additive \(F:C\to D\) and degree \(i\), both \(F(H_i(S))\) and
\(H_i(F(S))\) are short exact, by mapping the original splitting through
the existing native additive functors.

Source: derived here. -/
theorem ordinaryHomologySequence_coefficients_shortExact
    {S : ShortComplex (HomologicalComplex C c)} (h : S.Splitting)
    (F : C ⥤ D) [F.Additive] (i : I) :
    ((ordinaryHomologySequence S i).map F).ShortExact ∧
      (ordinaryHomologySequence (S.map (F.mapHomologicalComplex c)) i).ShortExact :=
  ⟨((ordinaryHomologySequenceSplitting h i).map F).shortExact,
    (ordinaryHomologySequenceSplitting (h.map (F.mapHomologicalComplex c)) i).shortExact⟩

end HomologicalComplex
