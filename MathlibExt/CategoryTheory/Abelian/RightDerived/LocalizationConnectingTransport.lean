/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.FaithfulShortExactTransport
public import MathlibExt.CategoryTheory.Abelian.RightDerived.LocalizationShortExactNaturality

/-!
# Observing the obstruction maps of the derived localization unit

Invertible endpoints observed by a faithful target functor give an isomorphism
of the kernel/coimage short exact sequence of the ordinary derived adjunction
unit. The same coefficient map transports all ordinary left- and
right-derived boundaries, with the inverse of its coimage component.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uE vE uD vD uB vB uA vA

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {B : Type uB} [Category.{vB} B]
  {L : E ⥤ D} {R : D ⥤ E} [L.Additive] [R.Additive] (adj : L ⊣ R)
  (F F' : C ⥤ E) [F.Additive] [F'.Additive] (α : F ⟶ F')
  (G : E ⥤ B) [G.Faithful]

include adj

variable {A : Type uA} [Category.{vA} A] [Abelian A] (T : E ⥤ A) [T.Additive]

/-- If a faithful observer sees invertible kernel and coimage coefficient maps,
their native short exact sequence isomorphism conjugates every right-derived
boundary. The first endpoint is the original kernel coefficient map. -/
theorem rightDerivedLocalizationKernelConnecting_transport [HasInjectiveResolutions E]
    (n q : ℕ) (X : C)
    (hk : IsIso (G.map (adj.rightDerivedLocalizationKernelMap F F' α n X)))
    (hc : IsIso (G.map (adj.rightDerivedLocalizationCoimageMap F F' α n X))) :
    let φ := adj.rightDerivedLocalizationKernelSequenceMap F F' α n X
    letI : IsIso φ := (ShortComplex.isIso_iff_of_faithful_endpoints G φ).mpr ⟨hk, hc⟩
    (Functor.rightDerivedConnecting T q).app
        (adj.rightDerivedLocalizationKernelSequence F' n X) =
      (T.rightDerived q).map (asIso φ).inv.hom.τ₃ ≫
        (Functor.rightDerivedConnecting T q).app
          (adj.rightDerivedLocalizationKernelSequence F n X) ≫
        (T.rightDerived (q + 1)).map
          (adj.rightDerivedLocalizationKernelMap F F' α n X) := by
  let φ := adj.rightDerivedLocalizationKernelSequenceMap F F' α n X
  letI : IsIso φ := (ShortComplex.isIso_iff_of_faithful_endpoints G φ).mpr ⟨hk, hc⟩
  exact ShortComplex.rightDerivedConnecting_conjugate T (asIso φ) q

/-- The same observed kernel/coimage endpoints conjugate every left-derived
boundary on the original short exact sequence, with outer degrees `q+1,q`. -/
theorem rightDerivedLocalizationKernelLeftConnecting_transport [HasProjectiveResolutions E]
    (n q : ℕ) (X : C)
    (hk : IsIso (G.map (adj.rightDerivedLocalizationKernelMap F F' α n X)))
    (hc : IsIso (G.map (adj.rightDerivedLocalizationCoimageMap F F' α n X))) :
    let φ := adj.rightDerivedLocalizationKernelSequenceMap F F' α n X
    letI : IsIso φ := (ShortComplex.isIso_iff_of_faithful_endpoints G φ).mpr ⟨hk, hc⟩
    LeftDerivedDelta.LDdelta T q
        (adj.rightDerivedLocalizationKernelSequence F' n X).obj
        (adj.rightDerivedLocalizationKernelSequence F' n X).property =
      (T.leftDerived (q + 1)).map (asIso φ).inv.hom.τ₃ ≫
        LeftDerivedDelta.LDdelta T q
          (adj.rightDerivedLocalizationKernelSequence F n X).obj
          (adj.rightDerivedLocalizationKernelSequence F n X).property ≫
        (T.leftDerived q).map (adj.rightDerivedLocalizationKernelMap F F' α n X) := by
  let φ := adj.rightDerivedLocalizationKernelSequenceMap F F' α n X
  letI : IsIso φ := (ShortComplex.isIso_iff_of_faithful_endpoints G φ).mpr ⟨hk, hc⟩
  exact ShortComplex.leftDerivedConnecting_conjugate T (asIso φ) q

end CategoryTheory.Adjunction
