/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.DegreewiseSplitCoefficientSequences
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit

/-!
# Original degreewise connecting cochains under additive coefficients

For a degreewise split short complex \(S\) of cochain complexes, the native
connecting cocycle has component \(r_{n+1}d^B_{n,n+1}s_n\). Apply an
additive \(F:C\to D\) and the actual mapped degreewise splitting. The
native mapped cocycle component is \(F\) of this original component.

Arbitrary noninvertible coefficient transformations preserve these native
components and their two-step compositions. The associated native connecting
chain maps therefore retain the same component squares. This is cochain-level
transport of the given native degreewise data; no comparison with a proposed
\(F(\delta_S)\) is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomComplex

universe uC vC uD vD

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ShortComplex (CochainComplex C ℤ)}

/-- **Additive coefficients preserve the original native connecting cocycle component.**
For abelian \(C,D\), original \(S\), actual degreewise splittings \(t_n\),
additive \(F:C\to D\), and integer \(n\), the native cocycle of the actual
mapped sequence has component \(F(r_{n+1}d_{n,n+1}s_n)\).

Source: derived here. -/
theorem nativeDegreewiseConnectingCocycle_map_component
    (t : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    (cocycleOfDegreewiseSplit (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ)))
        (mappedDegreewiseSequenceSplitting t F)).1.v n (n + 1) rfl =
      F.map ((cocycleOfDegreewiseSplit S t).1.v n (n + 1) rfl) := by
  change (F.map (t n).s ≫ F.map (S.X₂.d n (n + 1)) ≫ F.map (t (n + 1)).r) =
    F.map ((t n).s ≫ S.X₂.d n (n + 1) ≫ (t (n + 1)).r)
  rw [F.map_comp, F.map_comp]

/-- **The actual native mapped connecting-chain component is the original coefficient map.**
For original \(S,t_n\), additive \(F\) between abelian categories, and every
integer \(n\), the native \(S.X_3\to S.X_1[1]\) construction on the mapped
degreewise data has component \(F\) of the original native cocycle component.

Source: derived here. -/
theorem nativeDegreewiseConnectingHom_map_component
    (t : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    (homOfDegreewiseSplit (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ)))
        (mappedDegreewiseSequenceSplitting t F)).f n =
      F.map ((cocycleOfDegreewiseSplit S t).1.v n (n + 1) rfl) := by
  rw [homOfDegreewiseSplit_f, nativeDegreewiseConnectingCocycle_map_component]

/-- **Arbitrary coefficients preserve the original native connecting-chain square.**
For actual \(S,t_n\), additive \(F,G:C\to D\), arbitrary \(\tau:F\to G\),
and integer \(n\), the original \(\tau\) components on \(S.X_3^n\) and
\(S.X_1^{n+1}\) commute with the two actual native mapped connecting-chain components.

Source: derived here. -/
theorem nativeDegreewiseConnectingHom_coefficient_component
    (t : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (n : ℤ) :
    (homOfDegreewiseSplit (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ)))
        (mappedDegreewiseSequenceSplitting t F)).f n ≫ τ.app (S.X₁.X (n + 1)) =
      τ.app (S.X₃.X n) ≫
        (homOfDegreewiseSplit (S.map (G.mapHomologicalComplex (ComplexShape.up ℤ)))
          (mappedDegreewiseSequenceSplitting t G)).f n := by
  rw [nativeDegreewiseConnectingHom_map_component, nativeDegreewiseConnectingHom_map_component]
  exact τ.naturality _

/-- **Two noninvertible coefficient steps preserve the actual native cochain components.**
For original \(S,t_n\), additive \(F,G,L\), arbitrary \(\tau:F\to G\),
\(\sigma:G\to L\), and integer \(n\), the native mapped connecting-chain
components commute with the two original coefficient components composed in their given order.

Source: derived here. -/
theorem nativeDegreewiseConnectingHom_two_coefficients_component
    (t : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (F G L : C ⥤ D) [F.Additive] [G.Additive] [L.Additive]
    (τ : F ⟶ G) (σ : G ⟶ L) (n : ℤ) :
    (homOfDegreewiseSplit (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ)))
        (mappedDegreewiseSequenceSplitting t F)).f n ≫
          (τ.app (S.X₁.X (n + 1)) ≫ σ.app (S.X₁.X (n + 1))) =
      (τ.app (S.X₃.X n) ≫ σ.app (S.X₃.X n)) ≫
        (homOfDegreewiseSplit (S.map (L.mapHomologicalComplex (ComplexShape.up ℤ)))
          (mappedDegreewiseSequenceSplitting t L)).f n := by
  rw [← Category.assoc, nativeDegreewiseConnectingHom_coefficient_component,
    Category.assoc, nativeDegreewiseConnectingHom_coefficient_component, ← Category.assoc]

end CochainComplex
