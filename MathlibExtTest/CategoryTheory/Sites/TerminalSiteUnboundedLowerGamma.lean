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
public import Mathlib.CategoryTheory.DiscreteCategory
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

private abbrev C := Discrete PUnit
private abbrev A := ModuleCat.{0} ℤ
private abbrev J : GrothendieckTopology C := ⊥
private abbrev S := Sheaf J A
private def t : C := ⟨PUnit.unit⟩

private instance (X : C) : Nonempty (X ⟶ t) :=
  ⟨eqToHom (Subsingleton.elim X t)⟩

private instance : HasTerminal C := hasTerminal_of_unique t

/-- The original bottom-topology sheafification is transported along the actual small-model
equivalence, rather than assumed for the model. -/
private instance modelHasSheafify :
    HasSheafify ((equivSmallModel.{0} C).inverse.inducedTopology J) A := by
  let e := equivSmallModel.{0} C
  let T := e.inverse.inducedTopology J
  letI : e.functor.IsContinuous J T :=
    (e.functor.le_inducedTopology_iff (J := J) T).1 bot_le
  exact e.symm.hasSheafify T J A

private instance : (sheafToPresheaf J A).IsEquivalence :=
  inferInstanceAs ((sheafBotEquivalence (C := C) A).functor.IsEquivalence)

/-- This is the native right-adjoint uniqueness comparison of Γ with terminal evaluation. -/
private def gammaEvaluation : globalSections J A ≅
    sheafToPresheaf J A ⋙ (evaluation Cᵒᵖ A).obj (Opposite.op (⊤_ C)) :=
  Sheaf.ΓNatIsoSheafSections J A terminalIsTerminal ≪≫
    sheafSectionsNatIsoEvaluation J A

private instance gammaFiniteColimits : PreservesFiniteColimits (globalSections J A) := by
  exact preservesFiniteColimits_of_natIso gammaEvaluation.symm

private instance gammaHomology : (globalSections J A).PreservesHomology := by
  infer_instance

/-- Exactness of the actual Γ earns the CD-zero input of the unbounded upper-amplitude API. -/
private lemma gamma_cd_zero :
    FunctorFamily.VanishesAbove (globalSections J A).rightDerived 0 := by
  exact (globalSections J A).rightDerived_vanishesAbove_zero_of_exact

private def integerSheaf : S :=
  (sheafBotEquivalence (C := C) A).inverse.obj
    ((Functor.const Cᵒᵖ).obj (ModuleCat.of ℤ ℤ))

private lemma integerSheaf_nonzero : ¬ IsZero integerSheaf := by
  intro h
  let e : (globalSections J A).obj integerSheaf ≅ ModuleCat.of ℤ ℤ :=
    gammaEvaluation.app integerSheaf
  have hz : IsZero (ModuleCat.of ℤ ℤ) := e.isZero_iff.mp
    ((globalSections J A).map_isZero h)
  have hv := ConcreteCategory.congr_hom
    (hz.eq_of_src (𝟙 (ModuleCat.of ℤ ℤ)) 0) (1 : ℤ)
  change (1 : ℤ) = 0 at hv
  norm_num at hv

private abbrev point : GrothendieckTopology.Point.{0} J := GrothendieckTopology.pointBot t
private abbrev integerModule : A := ModuleCat.of ℤ ℤ
private abbrev originalUnit := (constantSheafΓAdj J A).unit.app integerModule

/-- The original unit has the native point retraction and retains the actual integer value three. -/
example : ∃ (r : (Sheaf.Γ J A).obj ((constantSheaf J A).obj integerModule) ⟶ integerModule),
    originalUnit ≫ r = 𝟙 integerModule ∧ r.hom (originalUnit.hom (3 : ℤ)) = 3 ∧
      IsSplitMono originalUnit := by
  obtain ⟨r, hr⟩ := GrothendieckTopology.Point.constantSheafGammaUnit_has_retraction
    J A point integerModule
  have hv := ConcreteCategory.congr_hom hr (3 : ℤ)
  change r.hom (originalUnit.hom (3 : ℤ)) = 3 at hv
  exact ⟨r, hr, hv,
    GrothendieckTopology.Point.constantSheafGammaUnit_isSplitMono J A point integerModule⟩

example : originalUnit.hom (3 : ℤ) ≠ 0 := by
  obtain ⟨r, hr⟩ := GrothendieckTopology.Point.constantSheafGammaUnit_has_retraction
    J A point integerModule
  have hv := ConcreteCategory.congr_hom hr (3 : ℤ)
  change r.hom (originalUnit.hom (3 : ℤ)) = 3 at hv
  intro h
  rw [h, map_zero] at hv
  norm_num at hv

private def twice : integerModule ⟶ integerModule :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- Point detection makes the actual constant-sheaf maps of doubling and identity distinct. -/
example : (constantSheaf J A).map twice ≠ (constantSheaf J A).map (𝟙 integerModule) := by
  letI : (constantSheaf J A).Faithful :=
    GrothendieckTopology.Point.constantSheaf_faithful_of_point J A point
  intro h
  have hf := (constantSheaf J A).map_injective h
  have hv := ConcreteCategory.congr_hom hf (1 : ℤ)
  change (2 : ℤ) = 1 at hv
  norm_num at hv

/-- The negative half-line is an actual integer-indexed cochain complex of native sheaves. -/
private def K : CochainComplex S ℤ where
  X n := if n ≤ 0 then integerSheaf else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- Native cycle and homology maps identify each degree with its actual zero-differential term. -/
private def homologyTermIso (n : ℤ) : K.homology n ≅ K.X n :=
  (K.isoHomologyπ (n - 1) n
    ((ComplexShape.up ℤ).prev_eq' (by change (n - 1) + 1 = n; omega)) rfl).symm ≪≫
    K.iCyclesIso n (n + 1) ((ComplexShape.up ℤ).next_eq' (by rfl)) rfl

private lemma negative_homology_nonzero (n : ℤ) (hn : n ≤ 0) : ¬ IsZero (K.homology n) := by
  intro h
  have ht := (homologyTermIso n).isZero_iff.mp h
  have hc : IsZero integerSheaf := by
    simpa only [K, if_pos hn] using ht
  exact integerSheaf_nonzero hc

private lemma upper_zero : K.IsLE 0 := by
  apply (CochainComplex.isLE_iff K 0).2
  intro n hn
  have ht : IsZero (K.X n) := by
    change IsZero (if n ≤ 0 then integerSheaf else (0 : S))
    rw [if_neg (not_le_of_gt hn)]
    exact isZero_zero S
  exact ShortComplex.exact_of_isZero_X₂ (K.sc n) ht

variable [HasDerivedCategory.{1} S] [HasDerivedCategory.{1} A]

private lemma derived_upper_zero : (DerivedCategory.Q.obj K).IsLE 0 :=
  (DerivedCategory.isLE_Q_obj_iff K 0).2 upper_zero

/-- Nonzero homology in arbitrarily negative degrees rules out every derived lower bound. -/
private lemma no_derived_lower_bound (a : ℤ) : ¬ (DerivedCategory.Q.obj K).IsGE a := by
  intro h
  have hK : K.IsGE a := (DerivedCategory.isGE_Q_obj_iff K a).1 h
  let n : ℤ := min (a - 1) 0
  have hn : n ≤ 0 := min_le_right _ _
  have hna : n < a := by
    have hle : n ≤ a - 1 := min_le_left _ _
    omega
  have hz : IsZero (K.homology n) :=
    ((CochainComplex.isGE_iff K a).1 hK n hna).isZero_homology
  exact negative_homology_nonzero n hn hz

/-- The actual total-derived sections functor has upper bound zero on this unbounded lower input. -/
private lemma total_gamma_upper_zero :
    ((totalDerivedSections J A).obj (DerivedCategory.Q.obj K)).IsLE 0 := by
  simpa only [Nat.cast_zero, add_zero] using
    totalDerivedSections_isLE_of_vanishesAbove J A 0 gamma_cd_zero
      (DerivedCategory.Q.obj K) 0 derived_upper_zero

example : FunctorFamily.VanishesAbove (globalSections J A).rightDerived 0 := gamma_cd_zero

example (n : ℤ) (hn : n ≤ 0) : ¬ IsZero (K.homology n) := negative_homology_nonzero n hn

example : (DerivedCategory.Q.obj K).IsLE 0 ∧
    ∀ a : ℤ, ¬ (DerivedCategory.Q.obj K).IsGE a :=
  ⟨derived_upper_zero, no_derived_lower_bound⟩

example : ((totalDerivedSections J A).obj (DerivedCategory.Q.obj K)).IsLE 0 :=
  total_gamma_upper_zero

end MathlibExtTest.TerminalSiteUnboundedLowerGamma
