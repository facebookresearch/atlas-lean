/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.DegreewiseSplitConnectingCoefficients

/-!
# Given coefficient diagrams of actual nonzero connecting readouts

Let \(U:J\to(C\to D)\) be a given diagram of additive coefficient functors,
and let an original native complex sequence \(S\) have actual degreewise
splittings. The original coefficient objects \(U_k(H_i(S.X_3))\) and
\(U_k(H_j(S.X_1))\) form the two evaluation diagrams.

The actual native mapped connecting readouts form a natural transformation
between these given diagrams. When the split middle complex has zero original
homology in the two degrees, the transformation is a natural isomorphism,
earned from the actual native connecting-map theorem. Arbitrary noninvertible
coefficient arrows and their original compositions remain the diagram maps.
No equality with a proposed image of an original connecting map is assumed.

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

/-- **The actual connecting readouts form a given coefficient natural transformation.**
For abelian \(C,D\), arbitrary \(J,c,S\), degreewise splittings \(t_k\),
outer splittings \(s_1,s_3\), and \(c(i,j)\), take any additive-functor
diagram \(U\). The actual readouts give
\(U_k(H_i(S.X_3))\to U_k(H_j(S.X_1))\), natural in the original arrows of \(U\).

Source: derived here. -/
def degreewiseSplitConnectingDiagramMap
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₃ : Splitting S.X₃)
    (i j : I) (hij : c.Rel i j) (U : J ⥤ C ⥤ D) [∀ k, (U.obj k).Additive] :
    U ⋙ (evaluation C D).obj (S.X₃.homology i) ⟶
      U ⋙ (evaluation C D).obj (S.X₁.homology j) where
  app k := degreewiseSplitCoefficientConnecting t s₁ s₃ (U.obj k) i j hij
  naturality {k l} f :=
    degreewiseSplitCoefficientConnecting_naturality t s₁ s₃ (U.obj k) (U.obj l) (U.map f) i j hij

/-- **Zero original middle homology makes the actual connecting diagram invertible.**
For actual \(S,t_k,s_1,s_2,s_3,i,j,U\), assume only that the original middle
homology objects \(H_i(S.X_2),H_j(S.X_2)\) are zero. Every actual mapped
connecting readout is invertible, so the given coefficient transformation is a
natural isomorphism. No component comparison is supplied as a premise.

Source: derived here. -/
def degreewiseSplitConnectingDiagramIso
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i j : I) (hij : c.Rel i j)
    (hi : IsZero (S.X₂.homology i)) (hj : IsZero (S.X₂.homology j))
    (U : J ⥤ C ⥤ D) [∀ k, (U.obj k).Additive] :
    U ⋙ (evaluation C D).obj (S.X₃.homology i) ≅
      U ⋙ (evaluation C D).obj (S.X₁.homology j) := by
  let e k : (U.obj k).obj (S.X₃.homology i) ≅ (U.obj k).obj (S.X₁.homology j) := by
    letI := degreewiseSplitCoefficientConnecting_isIso t s₁ s₂ s₃ (U.obj k) i j hij hi hj
    exact asIso (degreewiseSplitCoefficientConnecting t s₁ s₃ (U.obj k) i j hij)
  exact NatIso.ofComponents e (by
    intro k l f
    exact degreewiseSplitCoefficientConnecting_naturality t s₁ s₃
      (U.obj k) (U.obj l) (U.map f) i j hij)

/-- **The invertible diagram retains the actual native connecting components.**
Under the original degreewise split sequence, split-object and middle-zero
hypotheses, the forward map of the natural isomorphism has exactly the
constructed native connecting readout at every coefficient object \(k\).

Source: derived here. -/
theorem degreewiseSplitConnectingDiagramIso_hom_app
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (i j : I) (hij : c.Rel i j)
    (hi : IsZero (S.X₂.homology i)) (hj : IsZero (S.X₂.homology j))
    (U : J ⥤ C ⥤ D) [∀ k, (U.obj k).Additive] (k : J) :
    (degreewiseSplitConnectingDiagramIso t s₁ s₂ s₃ i j hij hi hj U).hom.app k =
      degreewiseSplitCoefficientConnecting t s₁ s₃ (U.obj k) i j hij := rfl

/-- **Two noninvertible coefficient arrows retain the actual connecting readout.**
For the original \(S,t_k,s_1,s_3,c(i,j)\), additive \(F,G,L\), and arbitrary
\(\tau:F\to G\), \(\sigma:G\to L\), the two actual original coefficient
components commute with the native connecting readout in their given order.

Source: derived here. -/
theorem degreewiseSplitCoefficientConnecting_two_coefficients
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₃ : Splitting S.X₃)
    (F G L : C ⥤ D) [F.Additive] [G.Additive] [L.Additive]
    (τ : F ⟶ G) (σ : G ⟶ L) (i j : I) (hij : c.Rel i j) :
    (τ.app (S.X₃.homology i) ≫ σ.app (S.X₃.homology i)) ≫
        degreewiseSplitCoefficientConnecting t s₁ s₃ L i j hij =
      degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij ≫
        (τ.app (S.X₁.homology j) ≫ σ.app (S.X₁.homology j)) := by
  rw [Category.assoc, degreewiseSplitCoefficientConnecting_naturality,
    ← Category.assoc, degreewiseSplitCoefficientConnecting_naturality, Category.assoc]

end HomologicalComplex
