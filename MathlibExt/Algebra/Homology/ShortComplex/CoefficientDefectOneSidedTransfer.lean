/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectMorphismTests
public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectHomology
public import MathlibExt.Algebra.Homology.ShortComplex.OneZeroCoefficientExactness

/-!
# Actual one-sided exactness and primitive-preservation transfer between coefficients

Let C,D be abelian, F,G : C ⥤ D preserve zero morphisms, τ : F ⟶ G and
S : ShortComplex C be actually exact. For S.f=0, a monic component at S.X₂
gives a monic native mapped-arrow kernel map and therefore a monic incoming
defect map. If S.map G is exact, the source incoming defect is zero as well.

For S.g=0, an epic component at S.X₂ gives an epic mapped-arrow cokernel map
and an epic outgoing defect map. If S.map F is exact, the target outgoing
defect is zero. The same laws transfer preservation of the actual source
kernel/cokernel diagrams, without global functor exactness or expected defect-map inputs.

Source: native kernel/cokernel characteristics and actual one-zero defect exactness tests.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **A monic middle coefficient component makes the actual incoming-defect map monic.**

For C,D,F,G,τ,S with actual S.Exact,S.f=0 and Mono(τ.app S.X₂),
\[
 \mathrm{Mono}(D_L(\tau)).
\]
No condition is placed on the right coefficient component or the source kernel diagram.

Source: native kernel.lift_ι, mono_of_mono_fac and actual incoming-defect tests. -/
lemma incomingCoefficientDefectMap_mono_of_component
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0) [Mono (τ.app S.X₂)] :
    Mono (incomingCoefficientDefectMap S τ) := by
  let k := kernel.map (F.map S.g) (G.map S.g)
    (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
  letI : Mono k := mono_of_mono_fac (show k ≫ kernel.ι (G.map S.g) =
    kernel.ι (F.map S.g) ≫ τ.app S.X₂ from kernel.lift_ι _ _ _)
  exact (incomingCoefficientDefectMap_native_tests S τ hS hf).2.1.mpr inferInstance

/-- **An epic middle coefficient component makes the actual outgoing-defect map epic.**

For the same categories and coefficients, with actual S.Exact,S.g=0 and Epi(τ.app S.X₂),
\[
 \mathrm{Epi}(D_R(\tau)).
\]
No condition is placed on the left coefficient component or the source cokernel diagram.

Source: native cokernel.π_desc, epi_of_epi_fac and actual outgoing-defect tests. -/
lemma outgoingCoefficientDefectMap_epi_of_component
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0) [Epi (τ.app S.X₂)] :
    Epi (outgoingCoefficientDefectMap S τ) := by
  let q := cokernel.map (F.map S.f) (G.map S.f)
    (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
  letI : Epi q := epi_of_epi_fac (show cokernel.π (F.map S.f) ≫ q =
    τ.app S.X₂ ≫ cokernel.π (G.map S.f) from cokernel.π_desc _ _ _)
  exact (outgoingCoefficientDefectMap_native_tests S τ hS hg).2.2.1.mpr inferInstance

/-- **A monic middle coefficient component reflects actual incoming-zero mapped exactness.**

For actual incoming-zero exact S and Mono(τ.app S.X₂),
\[
 (S\mathrm{map}G).\mathrm{Exact}\Longrightarrow(S\mathrm{map}F).\mathrm{Exact}.
\]
The target's zero incoming defect forces the actual source defect to be zero.

Source: actual incoming-defect monomorphism and native defect-homology exactness. -/
lemma map_exact_reflected_by_incoming_component_mono
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0) [Mono (τ.app S.X₂)]
    (hG : (S.map G).Exact) : (S.map F).Exact := by
  letI := incomingCoefficientDefectMap_mono_of_component S τ hS hf
  have hz := (map_exact_iff_incomingCoefficientDefect_isZero S G hS hf).mp hG
  apply (map_exact_iff_incomingCoefficientDefect_isZero S F hS hf).mpr
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (incomingCoefficientDefectMap S τ)).1
  rw [Category.id_comp, CategoryTheory.Limits.zero_comp]
  exact hz.eq_of_tgt _ _

/-- **An epic middle coefficient component preserves actual outgoing-zero mapped exactness.**

For actual outgoing-zero exact S and Epi(τ.app S.X₂),
\[
 (S\mathrm{map}F).\mathrm{Exact}\Longrightarrow(S\mathrm{map}G).\mathrm{Exact}.
\]
The source's zero outgoing defect forces the actual target defect to be zero.

Source: actual outgoing-defect epimorphism and native defect-homology exactness. -/
lemma map_exact_preserved_by_outgoing_component_epi
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0) [Epi (τ.app S.X₂)]
    (hF : (S.map F).Exact) : (S.map G).Exact := by
  letI := outgoingCoefficientDefectMap_epi_of_component S τ hS hg
  have hz := (map_exact_iff_outgoingCoefficientDefect_isZero S F hS hg).mp hF
  apply (map_exact_iff_outgoingCoefficientDefect_isZero S G hS hg).mpr
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (outgoingCoefficientDefectMap S τ)).1
  rw [Category.comp_id, CategoryTheory.Limits.comp_zero]
  exact hz.eq_of_src _ _

/-- **A monic middle component reflects preservation of the actual source kernel.**

For actual S.Exact,S.f=0 and Mono(τ.app S.X₂), if G preserves parallelPair(S.g,0),
\[
 F\text{ preserves }\ker(S.g).
\]
The primitive source kernel, not a global limit property, is the transferred diagram.

Source: one-zero primitive exactness criterion and actual monic-component reflection. -/
lemma preservesKernel_reflected_by_coefficient_component_mono
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0) [Mono (τ.app S.X₂)]
    [PreservesLimit (parallelPair S.g 0) G] : PreservesLimit (parallelPair S.g 0) F :=
  (map_exact_iff_preservesKernel_of_f_zero S F hS hf).mp
    (map_exact_reflected_by_incoming_component_mono S τ hS hf
      ((map_exact_iff_preservesKernel_of_f_zero S G hS hf).mpr inferInstance))

/-- **An epic middle component preserves preservation of the actual source cokernel.**

For actual S.Exact,S.g=0 and Epi(τ.app S.X₂), if F preserves parallelPair(S.f,0),
\[
 G\text{ preserves }\operatorname{coker}(S.f).
\]
No global colimit preservation or coefficient exactness is assumed.

Source: one-zero primitive exactness criterion and actual epic-component preservation. -/
lemma preservesCokernel_preserved_by_coefficient_component_epi
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0) [Epi (τ.app S.X₂)]
    [PreservesColimit (parallelPair S.f 0) F] : PreservesColimit (parallelPair S.f 0) G :=
  (map_exact_iff_preservesCokernel_of_g_zero S G hS hg).mp
    (map_exact_preserved_by_outgoing_component_epi S τ hS hg
      ((map_exact_iff_preservesCokernel_of_g_zero S F hS hg).mpr inferInstance))

end CategoryTheory.ShortComplex

