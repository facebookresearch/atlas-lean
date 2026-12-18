/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorRetractSectionReflection

/-!
# Actual two-stage return normalization and original extension-class reflection

Two actual natural functor retractions descend a section through two coefficient
functors in the original order. The expanded return formula normalizes to the
two native section steps. For exact additive coefficients, the native original
extension class reflects through their direct composite; no Ext structure on
the intermediate category is needed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD uE vE wC wE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ C) (H : D ⥤ E) (K : E ⥤ D)
  (η : 𝟭 C ⟶ F ⋙ G) (ρ : F ⋙ G ⟶ 𝟭 C)
  (θ : 𝟭 D ⟶ H ⋙ K) (σ : H ⋙ K ⟶ 𝟭 D)
  (w₁ : η ≫ ρ = 𝟙 (𝟭 C)) (w₂ : θ ≫ σ = 𝟙 (𝟭 D))

include w₁ w₂ in
/-- **The expanded actual two-stage return formula is an original section.**
Fix abelian $C,D,E$ with six independent category worlds, functors
$F:C\to D$, $G:D\to C$, $H:D\to E$, $K:E\to D$ and actual natural retractions
$\eta;\rho=\mathrm{id}$ through $FG$, $\theta;\sigma=\mathrm{id}$ through $HK$.
For an original $p:X\to Y$ and actual section
$s:H(FY)\to H(FX)$ with $s;H(Fp)=\mathrm{id}$, the displayed return
$\eta_Y;G(\theta_{FY});G(Ks);G(\sigma_{FX});\rho_X:Y\to X$
composes with $p$ to $\mathrm{id}_Y$.
The two proved section descents and native functor composition earn this formula.
No fullness, exactness of the return functors or expected section is assumed.

Source: derived here. -/
lemma two_stage_section_return {X Y : C} (p : X ⟶ Y)
    (s : H.obj (F.obj Y) ⟶ H.obj (F.obj X))
    (hs : s ≫ H.map (F.map p) = 𝟙 (H.obj (F.obj Y))) :
    (η.app Y ≫ G.map (θ.app (F.obj Y)) ≫ G.map (K.map s) ≫
      G.map (σ.app (F.obj X)) ≫ ρ.app X) ≫ p = 𝟙 Y := by
  have ht := section_descend_of_functor_retract H K θ σ w₂ (F.map p) s hs
  have hu := section_descend_of_functor_retract F G η ρ w₁ p
    (θ.app (F.obj Y) ≫ K.map s ≫ σ.app (F.obj X)) ht
  simpa only [Functor.map_comp, Category.assoc] using hu

include w₁ w₂ in
/-- **The original section criterion reflects through two actual coefficient-return stages.**
Fix abelian $C,D,E$ with independent worlds, coefficient functors $F:C\to D$,
$H:D\to E$, arbitrary returns $G:D\to C$, $K:E\to D$, and actual natural
retractions $\eta;\rho=\mathrm{id}$, $\theta;\sigma=\mathrm{id}$.
For any original $p:X\to Y$, existence of an original section is equivalent to
existence of a section of $H(Fp)$.
The forward section is $H(Fs)$; the reverse section is the proved expanded
two-stage return. No intermediate Ext comparison or fullness is required.

Source: derived here. -/
lemma exists_section_iff_two_stage_map {X Y : C} (p : X ⟶ Y) :
    (∃ s : Y ⟶ X, s ≫ p = 𝟙 Y) ↔
      ∃ t : H.obj (F.obj Y) ⟶ H.obj (F.obj X),
        t ≫ H.map (F.map p) = 𝟙 (H.obj (F.obj Y)) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨H.map (F.map s), ?_⟩
    rw [← Functor.map_comp, ← Functor.map_comp, hs, Functor.map_id, Functor.map_id]
  · rintro ⟨t, ht⟩
    exact ⟨η.app Y ≫ G.map (θ.app (F.obj Y)) ≫ G.map (K.map t) ≫
      G.map (σ.app (F.obj X)) ≫ ρ.app X,
        two_stage_section_return F G H K η ρ θ σ w₁ w₂ p t ht⟩

variable [HasExt.{wC} C] [HasExt.{wE} E] [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

include w₁ w₂ in
/-- **The actual direct coefficient composite reflects an original native extension class.**
Fix abelian $C,D,E$ with six independent category worlds, native
$\mathrm{HasExt}^{w_C}(C)$ and $\mathrm{HasExt}^{w_E}(E)$, exact additive
$F:C\to D$, $H:D\to E$, arbitrary returns $G:D\to C$, $K:E\to D$, and
actual natural retractions $\eta;\rho=\mathrm{id}$ and $\theta;\sigma=\mathrm{id}$.
For an original short exact $S$ with witness $h_S$,
$\operatorname{Ext}(FH)([S])=0\iff[S]=0$.
The native direct-composite class characteristic and the actual two-stage
section criterion prove reflection. No Ext structure on $D$, fullness of either
coefficient, exactness of either return or expected model isomorphism is assumed.

Source: derived here. -/
lemma extClass_two_stage_map_zero_iff {S : ShortComplex C} (hS : S.ShortExact) :
    (hS.extClass.mapExactFunctor (F ⋙ H) :
      Ext.{wE} (H.obj (F.obj S.X₃)) (H.obj (F.obj S.X₁)) 1) = 0 ↔
        hS.extClass = (0 : Ext.{wC} S.X₃ S.X₁ 1) := by
  rw [Ext.mapExactFunctor_extClass,
    extClass_eq_zero_iff_exists_section (hS.map_of_exact (F ⋙ H)),
    extClass_eq_zero_iff_exists_section hS]
  exact (exists_section_iff_two_stage_map F G H K η ρ θ σ w₁ w₂ S.g).symm

end CategoryTheory.ShortComplex.ShortExact
