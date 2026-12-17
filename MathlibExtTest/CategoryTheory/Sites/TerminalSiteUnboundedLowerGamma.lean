/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactVanishing

public import MathlibExt.CategoryTheory.Sites.TotalDerivedSectionsUpperAmplitude
public import MathlibExt.CategoryTheory.Sites.ConstantSheafGammaPoint
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Point.Presheaf
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Exact global sections on a genuinely unbounded lower input

The site is the discrete singleton with the bottom topology, with integer
modules as coefficients. Native sheafification is transported to its small
model. Bottom-topology sheaves are presheaves, and native global sections
on the terminal object are evaluation. This earns exactness of Γ and
uniform vanishing of its ordinary right-derived functors above zero.

The native point attached to the single site object also retracts the original
constant-sheaf/global-sections unit. The integer three survives that actual
unit, and the constant-sheaf functor distinguishes doubling from the identity
by the general point-detection API.

The input complex has the constant integer sheaf in every degree at most
zero, zero in positive degrees, and zero differentials. Its homology is
nonzero in every nonpositive degree. Its derived class is therefore bounded
above by zero and has no lower cohomological bound. The actual unbounded
total-derived Γ has upper bound zero by the canonical upper-amplitude theorem.
No output comparison or K-injective model is supplied as a hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SmallSiteDerivedSections
open scoped ZeroObject

namespace MathlibExtTest.TerminalSiteUnboundedLowerGamma

universe uC

private abbrev C : Type uC := Discrete PUnit
/-- **The original integer coefficient category.**
Use $\mathrm{ModuleCat}_0(\mathbb Z)$ for the same terminal-site client.

Source: derived here. -/
abbrev A := ModuleCat.{0} ℤ
private abbrev J : GrothendieckTopology C.{uC} := ⊥
/-- **The same terminal bottom-topology sheaf category in the retained site universe.**
For $u_C$, use the original $\mathrm{Discrete}(\mathrm{PUnit}_{u_C})$ with bottom
Grothendieck topology and the original integer coefficient category $A$.

Source: derived here. -/
abbrev S := Sheaf (⊥ : GrothendieckTopology (Discrete (PUnit : Type uC))) A
private def t : C.{uC} := ⟨PUnit.unit⟩

private instance (X : C.{uC}) : Nonempty (X ⟶ t.{uC}) :=
  ⟨eqToHom (Subsingleton.elim X t.{uC})⟩

private instance : HasTerminal C.{uC} := hasTerminal_of_unique t.{uC}

/-- The original bottom-topology sheafification is transported along the actual small-model
equivalence, rather than assumed for the model. -/
private instance modelHasSheafify :
    HasSheafify ((equivSmallModel.{0} C.{uC}).inverse.inducedTopology J.{uC}) A := by
  let e := equivSmallModel.{0} C.{uC}
  let T := e.inverse.inducedTopology J.{uC}
  letI : e.functor.IsDenseSubsite J.{uC} T := by
    change e.functor.IsDenseSubsite J.{uC} (e.inverse.inducedTopology J.{uC})
    infer_instance
  exact e.symm.hasSheafify T J.{uC} A

private instance : (sheafToPresheaf J.{uC} A).IsEquivalence :=
  inferInstanceAs ((sheafBotEquivalence (C := C.{uC}) A).functor.IsEquivalence)

/-- This is the native right-adjoint uniqueness comparison of Γ with terminal evaluation. -/
private def gammaEvaluation : globalSections J.{uC} A ≅
    sheafToPresheaf J.{uC} A ⋙ (evaluation C.{uC}ᵒᵖ A).obj (Opposite.op (⊤_ C.{uC})) :=
  Sheaf.ΓNatIsoSheafSections J.{uC} A terminalIsTerminal ≪≫
    sheafSectionsNatIsoEvaluation J.{uC} A

private instance gammaFiniteColimits : PreservesFiniteColimits (globalSections J.{uC} A) := by
  exact preservesFiniteColimits_of_natIso gammaEvaluation.{uC}.symm

private instance gammaHomology : (globalSections J.{uC} A).PreservesHomology := by
  infer_instance

/-- Exactness of the actual Γ earns the CD-zero input of the unbounded upper-amplitude API. -/
private lemma gamma_cd_zero :
    FunctorFamily.VanishesAbove (globalSections J.{uC} A).rightDerived 0 := by
  exact (globalSections J.{uC} A).rightDerived_vanishesAbove_zero_of_exact

private def integerSheaf : S.{uC} :=
  (sheafBotEquivalence (C := C.{uC}) A).inverse.obj
    ((Functor.const C.{uC}ᵒᵖ).obj (ModuleCat.of ℤ ℤ))

private lemma integerSheaf_nonzero : ¬ IsZero integerSheaf.{uC} := by
  intro h
  let e : (globalSections J.{uC} A).obj integerSheaf.{uC} ≅ ModuleCat.of ℤ ℤ :=
    gammaEvaluation.{uC}.app integerSheaf.{uC}
  have hz : IsZero (ModuleCat.of ℤ ℤ) := e.isZero_iff.mp
    ((globalSections J.{uC} A).map_isZero h)
  have hv := ConcreteCategory.congr_hom
    (hz.eq_of_src (𝟙 (ModuleCat.of ℤ ℤ)) 0) (1 : ℤ)
  change (1 : ℤ) = 0 at hv
  norm_num at hv

private abbrev point : GrothendieckTopology.Point.{0} J.{uC} := GrothendieckTopology.pointBot t.{uC}
private abbrev integerModule : A := ModuleCat.of ℤ ℤ
private abbrev originalUnit := (constantSheafΓAdj J.{uC} A).unit.app integerModule

/-- The original unit has the native point retraction and retains the actual integer value three. -/
example : ∃ (r : (Sheaf.Γ J.{uC} A).obj ((constantSheaf J.{uC} A).obj integerModule) ⟶
    integerModule),
    originalUnit.{uC} ≫ r = 𝟙 integerModule ∧ r.hom (originalUnit.{uC}.hom (3 : ℤ)) = 3 ∧
      IsSplitMono originalUnit.{uC} := by
  obtain ⟨r, hr⟩ := GrothendieckTopology.Point.constantSheafGammaUnit_has_retraction
    J.{uC} A point.{uC} integerModule
  have hv := ConcreteCategory.congr_hom hr (3 : ℤ)
  change r.hom (originalUnit.{uC}.hom (3 : ℤ)) = 3 at hv
  exact ⟨r, hr, hv,
    GrothendieckTopology.Point.constantSheafGammaUnit_isSplitMono J.{uC} A point.{uC} integerModule⟩

example : originalUnit.{uC}.hom (3 : ℤ) ≠ 0 := by
  obtain ⟨r, hr⟩ := GrothendieckTopology.Point.constantSheafGammaUnit_has_retraction
    J.{uC} A point.{uC} integerModule
  have hv := ConcreteCategory.congr_hom hr (3 : ℤ)
  change r.hom (originalUnit.{uC}.hom (3 : ℤ)) = 3 at hv
  intro h
  rw [h, map_zero] at hv
  norm_num at hv

private def twice : integerModule ⟶ integerModule :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- Point detection makes the actual constant-sheaf maps of doubling and identity distinct. -/
example : (constantSheaf J.{uC} A).map twice ≠ (constantSheaf J.{uC} A).map (𝟙 integerModule) := by
  letI : (constantSheaf J.{uC} A).Faithful :=
    GrothendieckTopology.Point.constantSheaf_faithful_of_point J.{uC} A point.{uC}
  intro h
  have hf := (constantSheaf J.{uC} A).map_injective h
  have hv := ConcreteCategory.congr_hom hf (1 : ℤ)
  change (2 : ℤ) = 1 at hv
  norm_num at hv

/-- The negative half-line is an actual integer-indexed cochain complex of native sheaves. -/
private def K : CochainComplex S.{uC} ℤ where
  X n := if n ≤ 0 then integerSheaf.{uC} else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- Native cycle and homology maps identify each degree with its actual zero-differential term. -/
private def homologyTermIso (n : ℤ) : K.{uC}.homology n ≅ K.{uC}.X n :=
  (K.{uC}.isoHomologyπ (n - 1) n
    ((ComplexShape.up ℤ).prev_eq' (by change (n - 1) + 1 = n; omega)) rfl).symm ≪≫
    K.{uC}.iCyclesIso n (n + 1) ((ComplexShape.up ℤ).next_eq' (by rfl)) rfl

private lemma negative_homology_nonzero (n : ℤ) (hn : n ≤ 0) : ¬ IsZero (K.{uC}.homology n) := by
  intro h
  have ht := (homologyTermIso.{uC} n).isZero_iff.mp h
  have hc : IsZero integerSheaf.{uC} := by
    simpa only [K.{uC}, if_pos hn] using ht
  exact integerSheaf_nonzero.{uC} hc

private lemma upper_zero : K.{uC}.IsLE 0 := by
  apply (CochainComplex.isLE_iff K.{uC} 0).2
  intro n hn
  have ht : IsZero (K.{uC}.X n) := by
    change IsZero (if n ≤ 0 then integerSheaf.{uC} else (0 : S.{uC}))
    rw [if_neg (not_le_of_gt hn)]
    exact isZero_zero S.{uC}
  exact ShortComplex.exact_of_isZero_X₂ (K.{uC}.sc n) ht

variable [HasDerivedCategory.{1} S.{uC}] [HasDerivedCategory.{1} A]

private lemma derived_upper_zero : (DerivedCategory.Q.obj K.{uC}).IsLE 0 :=
  (DerivedCategory.isLE_Q_obj_iff K.{uC} 0).2 upper_zero.{uC}

/-- Nonzero homology in arbitrarily negative degrees rules out every derived lower bound. -/
private lemma no_derived_lower_bound (a : ℤ) : ¬ (DerivedCategory.Q.obj K.{uC}).IsGE a := by
  intro h
  have hK : K.{uC}.IsGE a := (DerivedCategory.isGE_Q_obj_iff K.{uC} a).1 h
  let n : ℤ := min (a - 1) 0
  have hn : n ≤ 0 := min_le_right _ _
  have hna : n < a := by
    have hle : n ≤ a - 1 := min_le_left _ _
    omega
  have hz : IsZero (K.{uC}.homology n) :=
    ((CochainComplex.isGE_iff K.{uC} a).1 hK n hna).isZero_homology
  exact negative_homology_nonzero.{uC} n hn hz

/-- The actual total-derived sections functor has upper bound zero on this unbounded lower input. -/
private lemma total_gamma_upper_zero :
    ((totalDerivedSections J.{uC} A).obj (DerivedCategory.Q.obj K.{uC})).IsLE 0 := by
  simpa only [Nat.cast_zero, add_zero] using
    totalDerivedSections_isLE_of_vanishesAbove J.{uC} A 0 gamma_cd_zero.{uC}
      (DerivedCategory.Q.obj K.{uC}) 0 derived_upper_zero.{uC}

example : FunctorFamily.VanishesAbove (globalSections J.{uC} A).rightDerived 0 := gamma_cd_zero.{uC}

example (n : ℤ) (hn : n ≤ 0) : ¬ IsZero (K.{uC}.homology n) := negative_homology_nonzero.{uC} n hn

example : (DerivedCategory.Q.obj K.{uC}).IsLE 0 ∧
    ∀ a : ℤ, ¬ (DerivedCategory.Q.obj K.{uC}).IsGE a :=
  ⟨derived_upper_zero.{uC}, no_derived_lower_bound.{uC}⟩

example : ((totalDerivedSections J.{uC} A).obj (DerivedCategory.Q.obj K.{uC})).IsLE 0 :=
  total_gamma_upper_zero.{uC}

end MathlibExtTest.TerminalSiteUnboundedLowerGamma
