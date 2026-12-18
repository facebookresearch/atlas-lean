/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.DegreewiseSplitConnectingExactPairs

/-!
# Given coefficient diagrams of finite exact connecting pairs

For actual degreewise split \(S\), selected split source objects, and a given
diagram \(U:J\to(C\to D)\) of additive coefficients, the actual finite
coefficient homology pairs form diagrams of short complexes. Their maps use
the original \(U(f)\) components on source homology objects.

The connecting readouts and original coefficient homology maps give the
two commuting squares. Every diagram object is exact by the transported
native mapped homology exact pairs. Identity and composition retain the
given coefficient arrows, including noninvertible maps. No supplied exact
diagram or comparison isomorphism is an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uJ vJ w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {J : Type uJ} [Category.{vJ} J] {I : Type w} {c : ComplexShape I}
  {S : ShortComplex (HomologicalComplex C c)}

/-- **The original right connecting pair at an actual coefficient.** For
degreewise split \(S\), term splittings \(s_j\), additive \(F:C\to D\),
and \(c(i,j)\), use the original pair
\(F(H_i(S.X_2))\to F(H_i(S.X_3))\xrightarrow{d_{F,i,j}}F(H_j(S.X_1))\).
Its zero composite is the already-constructed actual coefficient equality.

Source: derived here. -/
abbrev degreewiseSplitRightConnectingPair
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) : ShortComplex D :=
  ShortComplex.mk (F.map (homologyMap S.g i))
    (degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij)
    (degreewiseSplitCoefficientConnecting_right_zero t s₁ s₂ s₃ F i j hij)

/-- **The actual coefficient right connecting pairs form the given diagram.**
For abelian \(C,D\), category \(J\), degreewise split \(S\), term
splittings \(s_j\), \(c(i,j)\), and additive-functor diagram \(U\), the
three original homology coefficient components of \(U(f)\) give the maps.
The native connecting readout is the second arrow of every object.

Source: derived here. -/
def degreewiseSplitRightConnectingDiagram
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i j : I) (hij : c.Rel i j) (U : J ⥤ C ⥤ D) [∀ k, (U.obj k).Additive] :
    J ⥤ ShortComplex D where
  obj k := degreewiseSplitRightConnectingPair t s₁ s₂ s₃ (U.obj k) i j hij
  map {k l} f :=
    { τ₁ := (U.map f).app (S.X₂.homology i)
      τ₂ := (U.map f).app (S.X₃.homology i)
      τ₃ := (U.map f).app (S.X₁.homology j)
      comm₁₂ := ((U.map f).naturality (homologyMap S.g i)).symm
      comm₂₃ := degreewiseSplitCoefficientConnecting_naturality
        t s₁ s₃ (U.obj k) (U.obj l) (U.map f) i j hij }
  map_id k := by
    rw [U.map_id]
    apply ShortComplex.hom_ext <;> rfl
  map_comp f g := by
    rw [U.map_comp]
    apply ShortComplex.hom_ext <;> rfl

/-- **Every actual right connecting-diagram object is exact.** Under the
original abelian-category, degreewise split sequence, selected source-term
splitting and given coefficient-diagram hypotheses, each finite pair is
exact. The original mapped native long-exact sequence earns the result.

Source: derived here. -/
theorem degreewiseSplitRightConnectingDiagram_exact
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i j : I) (hij : c.Rel i j) (U : J ⥤ C ⥤ D) [∀ k, (U.obj k).Additive] (k : J) :
    ((degreewiseSplitRightConnectingDiagram t s₁ s₂ s₃ i j hij U).obj k).Exact :=
  degreewiseSplitCoefficientHomology_right_exact t s₁ s₂ s₃ (U.obj k) i j hij

/-- **The original left connecting pair at an actual coefficient.** For
the same actual \(S,t,s_j,F,c(i,j)\), use the original finite pair
\(F(H_i(S.X_3))\xrightarrow{d_{F,i,j}}F(H_j(S.X_1))\to F(H_j(S.X_2))\).
Its zero composite is the actual native coefficient equality.

Source: derived here. -/
abbrev degreewiseSplitLeftConnectingPair
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) : ShortComplex D :=
  ShortComplex.mk (degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij)
    (F.map (homologyMap S.f j))
    (degreewiseSplitCoefficientConnecting_left_zero t s₁ s₂ s₃ F i j hij)

/-- **The actual coefficient left connecting pairs form the given diagram.**
For actual degreewise split \(S\), selected source-term splittings,
\(c(i,j)\), and given additive diagram \(U\), the original coefficient
components on the three homology objects give a diagram of native left pairs.

Source: derived here. -/
def degreewiseSplitLeftConnectingDiagram
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i j : I) (hij : c.Rel i j) (U : J ⥤ C ⥤ D) [∀ k, (U.obj k).Additive] :
    J ⥤ ShortComplex D where
  obj k := degreewiseSplitLeftConnectingPair t s₁ s₂ s₃ (U.obj k) i j hij
  map {k l} f :=
    { τ₁ := (U.map f).app (S.X₃.homology i)
      τ₂ := (U.map f).app (S.X₁.homology j)
      τ₃ := (U.map f).app (S.X₂.homology j)
      comm₁₂ := degreewiseSplitCoefficientConnecting_naturality
        t s₁ s₃ (U.obj k) (U.obj l) (U.map f) i j hij
      comm₂₃ := ((U.map f).naturality (homologyMap S.f j)).symm }
  map_id k := by
    rw [U.map_id]
    apply ShortComplex.hom_ext <;> rfl
  map_comp f g := by
    rw [U.map_comp]
    apply ShortComplex.hom_ext <;> rfl

/-- **Every actual left connecting-diagram object is exact.** For the same
original split-object, degreewise and coefficient-diagram data, each left
pair is exact. Its connecting map is the actual native readout, not an
assumed coefficient image of the original connecting morphism.

Source: derived here. -/
theorem degreewiseSplitLeftConnectingDiagram_exact
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i j : I) (hij : c.Rel i j) (U : J ⥤ C ⥤ D) [∀ k, (U.obj k).Additive] (k : J) :
    ((degreewiseSplitLeftConnectingDiagram t s₁ s₂ s₃ i j hij U).obj k).Exact :=
  degreewiseSplitCoefficientHomology_left_exact t s₁ s₂ s₃ (U.obj k) i j hij

end HomologicalComplex
