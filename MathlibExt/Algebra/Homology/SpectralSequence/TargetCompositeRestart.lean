/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetInfinityRestart
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetTransportComposition

/-!
# **Finite restart and successive exact target functors**

Applying two exact target functors preserves the original finite-restart
comparison. The same equation agrees with the canonical comparison for their
composite functor, including the original full spectral-sequence composition
isomorphism at the restarted page.

Source: derived here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uA vA w

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [LocallySmall.{vC} C] [WellPowered.{vC} C] [HasWidePullbacks.{vC} C]
  [HasCoproducts.{vC} C] [HasColimitsOfShape (Discrete ℕ) C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D] [HasColimitsOfShape (Discrete ℕ) D]
  {A : Type uA} [Category.{vA} A] [Abelian A]
  [LocallySmall.{vA} A] [WellPowered.{vA} A] [HasWidePullbacks.{vA} A]
  [HasCoproducts.{vA} A] [HasColimitsOfShape (Discrete ℕ) A]
  (F : C ⥤ D) (G : D ⥤ A)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesLimitsOfSize.{0, 0} F] [PreservesColimitsOfSize.{0, 0} F]
  [PreservesLimitsOfSize.{0, 0} G] [PreservesColimitsOfSize.{0, 0} G]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- **Successive exact target comparisons preserve the finite-restart diagram**

Let \(C,D,A\) be abelian categories with the intersections and unions defining infinity
stages. Both \(F:C\to D\) and \(G:D\to A\) preserve zero morphisms, homology, finite limits
and colimits, and all limits and colimits of diagrams with object and morphism types in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\) and \(N\in\mathbf N\),
and put \(R_NE=E|_{r_0+N}\). Write \(\rho\) for infinity restart, \(\alpha\) for target
transport, and \(\Phi_{F,G,E}:G_*F_*E\cong(G\circ F)_*E\) for the whole-page composition
comparison. Composition \(a;b\) means first \(a\), then \(b\).

\[
G(F(\rho_{E,N})); G(\alpha_{F,R_NE}); \alpha_{G,F_*R_NE} = G(\alpha_{F,E}); \alpha_{G,F_*E};
\rho_{G_*F_*E,N}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetInfinityRestrictStartIso_two_functors
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    G.map (F.map (nativeInfinityRestrictStartIso E pq N).hom) ≫
        G.map (nativeTargetInfinityIso F
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom ≫
          (nativeTargetInfinityIso G
            (F.mapSpectralSequence (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)))
            pq).hom =
      G.map (nativeTargetInfinityIso F E pq).hom ≫
        (nativeTargetInfinityIso G (F.mapSpectralSequence E) pq).hom ≫
          (nativeInfinityRestrictStartIso
            (G.mapSpectralSequence (F.mapSpectralSequence E)) pq N).hom := by
  let R := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  calc
    _ = G.map (nativeTargetInfinityIso F E pq).hom ≫
        G.map (nativeInfinityRestrictStartIso (F.mapSpectralSequence E) pq N).hom ≫
          (nativeTargetInfinityIso G (F.mapSpectralSequence R) pq).hom := by
      simpa only [G.map_comp, Category.assoc] using congrArg
        (fun f => G.map f ≫ (nativeTargetInfinityIso G (F.mapSpectralSequence R) pq).hom)
        (nativeTargetInfinityRestrictStartIso F E pq N)
    _ = _ := by
      rw [nativeTargetInfinityRestrictStartIso G (F.mapSpectralSequence E) pq N]

/-- **Successive-target restart diagram agrees with the canonical composite-functor diagram**

Let \(C,D,A\) be abelian categories with the intersections and unions defining infinity
stages. Both \(F:C\to D\) and \(G:D\to A\) preserve zero morphisms, homology, finite limits
and colimits, and all limits and colimits of diagrams with object and morphism types in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\) and \(N\in\mathbf N\),
and put \(R_NE=E|_{r_0+N}\). Write \(\rho\) for infinity restart, \(\alpha\) for target
transport, and \(\Phi_{F,G,E}:G_*F_*E\cong(G\circ F)_*E\) for the whole-page composition
comparison. Composition \(a;b\) means first \(a\), then \(b\).

\[
G(F(\rho_{E,N}));G(\alpha_{F,R_NE});\alpha_{G,F_*R_NE};(\Phi_{F,G,R_NE})_\infty=\alpha_{G\circ
F,E};\rho_{(G\circ F)_*E,N}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetInfinityRestrictStartIso_composite_functor
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    G.map (F.map (nativeInfinityRestrictStartIso E pq N).hom) ≫
        G.map (nativeTargetInfinityIso F
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom ≫
          (nativeTargetInfinityIso G
            (F.mapSpectralSequence (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)))
            pq).hom ≫
            nativeInfinityMap (Functor.mapSpectralSequenceCompIso F G
              (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))).hom pq =
      (nativeTargetInfinityIso (F ⋙ G) E pq).hom ≫
        (nativeInfinityRestrictStartIso ((F ⋙ G).mapSpectralSequence E) pq N).hom := by
  rw [nativeTargetInfinityIso_comp_hom]
  exact nativeTargetInfinityRestrictStartIso (F ⋙ G) E pq N

/-- **Full mapped-complex composition comparison retains the same finite start restriction**

Let \(C,D,A\) be abelian categories with the intersections and unions defining infinity
stages. Both \(F:C\to D\) and \(G:D\to A\) preserve zero morphisms, homology, finite limits
and colimits, and all limits and colimits of diagrams with object and morphism types in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\) and \(N\in\mathbf N\),
and put \(R_NE=E|_{r_0+N}\). Write \(\rho\) for infinity restart, \(\alpha\) for target
transport, and \(\Phi_{F,G,E}:G_*F_*E\cong(G\circ F)_*E\) for the whole-page composition
comparison. Composition \(a;b\) means first \(a\), then \(b\).

\[
R_N(\Phi_{F,G,E})=\Phi_{F,G,R_NE}.
\]

Source: derived here.
-/
theorem nativeTargetComposition_restrictStart
    (E : SpectralSequence C c r₀) (N : ℕ) :
    restrictStartMap (Functor.mapSpectralSequenceCompIso F G E).hom
        (r₁ := r₀ + (N : ℤ)) (by omega) =
      (Functor.mapSpectralSequenceCompIso F G
        (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))).hom := by
  apply hom_ext
  intro r hr
  apply HomologicalComplex.hom_ext
  intro pq
  rfl

end CategoryTheory.SpectralSequence
