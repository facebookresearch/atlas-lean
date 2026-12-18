/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologySequenceTransformations

/-!
# Actual retractions and sections under noninvertible homology coefficients

Let the original ordinary homology sequence \(H_i(S)\) have an actual native
splitting. This is source data independent of a coefficient functor and may
hold without a splitting of \(S\) in the category of complexes.

For additive \(F\), map that original splitting and transport it through the
constructed canonical sequence comparison. The resulting native splitting
of \(H_i(F(S))\) retains its actual retraction and section. Arbitrary
coefficient transformations commute with those two maps, including two-step
noninvertible compositions. Exactness of the mapped sequence is earned from
this source splitting, not assumed as a target conclusion.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I}

/-- **The actual source homology splitting has its mapped native splitting.**
Let \(S\) be a short complex of shape-\(c\) complexes in abelian \(C\), with
actual term splittings \(s_j\), degree \(i\), and a native splitting \(h\)
of \(H_i(S)\). For additive \(F:C\to D\), map \(h\) and transport through
the original canonical sequence iso to obtain a splitting of \(H_i(F(S))\).

Source: derived here. -/
def mappedOrdinaryHomologySequenceSplitting
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i : I) (h : (ordinaryHomologySequence S i).Splitting) (F : C ⥤ D) [F.Additive] :
    (ordinaryHomologySequence (S.map (F.mapHomologicalComplex c)) i).Splitting :=
  (h.map F).ofIso (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).symm

/-- **The mapped source homology splitting earns actual target short exactness.**
For the original \(S,s_j,i,h\) and additive \(F\) between abelian categories,
\(H_i(F(S))\) is short exact. Only the actual original homology splitting is
used; the complex short sequence itself need not be split.

Source: derived here. -/
theorem mappedOrdinaryHomologySequence_shortExact
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i : I) (h : (ordinaryHomologySequence S i).Splitting) (F : C ⥤ D) [F.Additive] :
    (ordinaryHomologySequence (S.map (F.mapHomologicalComplex c)) i).ShortExact :=
  (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h F).shortExact

/-- **The mapped retraction preserves its original canonical components.**
For actual \(S,s_j,i,h,F\), let \(e_F:H_i(F(S))\cong F(H_i(S))\) be the
canonical sequence comparison. The mapped retraction satisfies
\((e_F)_1r_F=F(r_h)(e_F)_2\), with the original native \(r_h\).

Source: derived here. -/
@[reassoc]
theorem mappedOrdinaryHomologySequenceSplitting_r_compare
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i : I) (h : (ordinaryHomologySequence S i).Splitting) (F : C ⥤ D) [F.Additive] :
    (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h F).r ≫
        (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₁ =
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₂ ≫ F.map h.r := by
  change ((ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₂ ≫ F.map h.r ≫
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).inv.τ₁) ≫
        (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₁ = _
  have hi : (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).inv.τ₁ ≫
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₁ = 𝟙 _ := by
    exact congrArg (fun f => f.τ₁)
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).inv_hom_id
  rw [Category.assoc, Category.assoc, hi, Category.comp_id]

/-- **The mapped section preserves its original canonical components.** Under
the original \(S,s_j,i,h,F\) hypotheses, the mapped section satisfies
\((e_F)_2s_F=F(s_h)(e_F)_3\), retaining the actual native source section.

Source: derived here. -/
@[reassoc]
theorem mappedOrdinaryHomologySequenceSplitting_s_compare
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i : I) (h : (ordinaryHomologySequence S i).Splitting) (F : C ⥤ D) [F.Additive] :
    (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h F).s ≫
        (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₂ =
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₃ ≫ F.map h.s := by
  change ((ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₃ ≫ F.map h.s ≫
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).inv.τ₂) ≫
        (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₂ = _
  have hi : (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).inv.τ₂ ≫
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom.τ₂ = 𝟙 _ := by
    exact congrArg (fun f => f.τ₂)
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).inv_hom_id
  rw [Category.assoc, Category.assoc, hi, Category.comp_id]

/-- **Arbitrary noninvertible coefficients preserve the mapped retractions.**
For original \(S,s_j,i,h\), additive \(F,G\) between abelian categories, and
any \(\tau:F\to G\), let \(m_j\) be the three actual homology-sequence
coefficient components. Then \(m_1r_F=r_Gm_2\) for the derived native retractions.

Source: derived here. -/
theorem mappedOrdinaryHomologySequenceSplitting_r_naturality
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i : I) (h : (ordinaryHomologySequence S i).Splitting)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) :
    (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h F).r ≫
        (ordinaryHomologySequenceCoefficientMap S F G τ i).τ₁ =
      (ordinaryHomologySequenceCoefficientMap S F G τ i).τ₂ ≫
        (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h G).r := by
  let eF := ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i
  let eG := ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ G i
  have hn := ordinaryHomologySequenceCoefficientIso_naturality S s₁ s₂ s₃ F G τ i
  have hn₁ := congrArg (fun f => f.τ₁) hn
  have hn₂ := congrArg (fun f => f.τ₂) hn
  apply (cancel_mono eG.hom.τ₁).mp
  rw [Category.assoc, hn₁, ← Category.assoc,
    mappedOrdinaryHomologySequenceSplitting_r_compare, Category.assoc,
    τ.naturality h.r, ← Category.assoc, ← hn₂, Category.assoc, Category.assoc,
    mappedOrdinaryHomologySequenceSplitting_r_compare]

/-- **Arbitrary noninvertible coefficients preserve the mapped sections.**
For actual \(S,s_j,i,h,F,G,\tau\), the homology-sequence components satisfy
\(m_2s_F=s_Gm_3\), retaining the two derived native sections.

Source: derived here. -/
theorem mappedOrdinaryHomologySequenceSplitting_s_naturality
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i : I) (h : (ordinaryHomologySequence S i).Splitting)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) :
    (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h F).s ≫
        (ordinaryHomologySequenceCoefficientMap S F G τ i).τ₂ =
      (ordinaryHomologySequenceCoefficientMap S F G τ i).τ₃ ≫
        (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h G).s := by
  let eG := ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ G i
  have hn := ordinaryHomologySequenceCoefficientIso_naturality S s₁ s₂ s₃ F G τ i
  have hn₂ := congrArg (fun f => f.τ₂) hn
  have hn₃ := congrArg (fun f => f.τ₃) hn
  apply (cancel_mono eG.hom.τ₂).mp
  rw [Category.assoc, hn₂, ← Category.assoc,
    mappedOrdinaryHomologySequenceSplitting_s_compare, Category.assoc,
    τ.naturality h.s, ← Category.assoc, ← hn₃, Category.assoc, Category.assoc,
    mappedOrdinaryHomologySequenceSplitting_s_compare]

/-- **Two noninvertible coefficient steps preserve the actual retractions.**
For original \(S,s_j,i,h\), additive \(F,G,L\), and arbitrary
\(\tau:F\to G\), \(\sigma:G\to L\), the retraction square holds for
the actual composed coefficient \(\sigma\tau\), in its given order.

Source: derived here. -/
theorem mappedOrdinaryHomologySequenceSplitting_r_comp
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i : I) (h : (ordinaryHomologySequence S i).Splitting)
    (F G L : C ⥤ D) [F.Additive] [G.Additive] [L.Additive]
    (τ : F ⟶ G) (σ : G ⟶ L) :
    (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h F).r ≫
        ((ordinaryHomologySequenceCoefficientMap S F G τ i).τ₁ ≫
          (ordinaryHomologySequenceCoefficientMap S G L σ i).τ₁) =
      ((ordinaryHomologySequenceCoefficientMap S F G τ i).τ₂ ≫
        (ordinaryHomologySequenceCoefficientMap S G L σ i).τ₂) ≫
          (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h L).r := by
  rw [← Category.assoc, mappedOrdinaryHomologySequenceSplitting_r_naturality,
    Category.assoc, mappedOrdinaryHomologySequenceSplitting_r_naturality,
    ← Category.assoc]

/-- **Two noninvertible coefficient steps preserve the actual sections.**
With the same source splitting and additive coefficients, the section square
holds for the two actual coefficient maps composed in their given order.

Source: derived here. -/
theorem mappedOrdinaryHomologySequenceSplitting_s_comp
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i : I) (h : (ordinaryHomologySequence S i).Splitting)
    (F G L : C ⥤ D) [F.Additive] [G.Additive] [L.Additive]
    (τ : F ⟶ G) (σ : G ⟶ L) :
    (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h F).s ≫
        ((ordinaryHomologySequenceCoefficientMap S F G τ i).τ₂ ≫
          (ordinaryHomologySequenceCoefficientMap S G L σ i).τ₂) =
      ((ordinaryHomologySequenceCoefficientMap S F G τ i).τ₃ ≫
        (ordinaryHomologySequenceCoefficientMap S G L σ i).τ₃) ≫
          (mappedOrdinaryHomologySequenceSplitting S s₁ s₂ s₃ i h L).s := by
  rw [← Category.assoc, mappedOrdinaryHomologySequenceSplitting_s_naturality,
    Category.assoc, mappedOrdinaryHomologySequenceSplitting_s_naturality,
    ← Category.assoc]

end HomologicalComplex
