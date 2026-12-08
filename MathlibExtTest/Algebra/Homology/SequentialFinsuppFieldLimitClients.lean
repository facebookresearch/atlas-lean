/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialFinsuppDerivedDiagonal
public import MathlibExt.Algebra.Category.ModuleCat.SequentialFinsuppMonicLimits
public import Mathlib.Data.ZMod.Basic

/-!
# Actual F2 finitely supported coefficient-limit controls

The finite-prefix diagonal has literal coefficient one at every matching
new coordinate. Its native ordinary and unbounded derived cohomology
cokernel classes are nonzero, so the actual exact coefficient functor
fails countable product preservation and derived-limit commutation.

On the original constant tower the same coefficient-limit map is
invertible by the monomorphic-bond criterion. A fixed single coefficient
has its original explicit native limit preimage. These importing controls
distinguish uniform finite support from growing stagewise finite support;
no result chart, class or model is supplied as a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite CochainComplex

namespace SequentialFinsuppFieldLimitClients

abbrev k := ZMod 2
abbrev C := ModuleCat k
abbrev M : C := ModuleCat.of k k
abbrev F := ModuleCat.SequentialFinsuppCoefficient.functor k
abbrev A := ModuleCat.SequentialPrefixModules.tower M
abbrev mapped := ModuleCat.SequentialFinsuppLimitComparison.mapped A

local instance : HasDerivedCategory C := HasDerivedCategory.standard
local instance : HasDerivedCategory (ℕᵒᵖ ⥤ C) := HasDerivedCategory.standard

theorem diagonal_last (n : ℕ) :
    ((limit.π mapped (op n)).hom (ModuleCat.SequentialFinsuppDiagonalLimit.diagonal M (1 : k)))
      n (Fin.last n) = 1 := by
  rw [ModuleCat.SequentialFinsuppDiagonalLimit.diagonal_projection,
    ModuleCat.SequentialFinsuppDiagonalLimit.stage_apply, if_pos rfl]

theorem ordinary_diagonalClass_ne_zero :
    ModuleCat.SequentialFinsuppLimitCokernel.diagonalClass M (1 : k) ≠ 0 :=
  ModuleCat.SequentialFinsuppLimitCokernel.diagonalClass_ne_zero M 1 one_ne_zero

theorem derived_diagonalClass_ne_zero (q : ℤ) :
    SequentialFinsuppDerivedDiagonal.obstructionClass M (1 : k) q ≠ 0 :=
  SequentialFinsuppDerivedDiagonal.obstructionClass_ne_zero M 1 one_ne_zero q

theorem actual_derived_comparison_not_isIso :
    ¬ IsIso (SequentialFinsuppDerivedDiagonal.comparison M) :=
  SequentialFinsuppDerivedDiagonal.comparison_not_isIso M 1 one_ne_zero

theorem exact_coefficient_not_preservesCountableProducts :
    ¬ (∀ (J : Type) [Countable J], PreservesLimitsOfShape (Discrete J) F) :=
  SequentialFinsuppDerivedDiagonal.not_preservesCountableProducts M 1 one_ne_zero

/-- The actual coefficient-zero system map kills the embedded nonzero
cohomology obstruction class through its original native derived map. -/
theorem zero_coefficient_kills_class (q : ℤ) :
    (SequentialFinsuppDerivedDiagonal.obstructionMap (0 : M ⟶ M) q).hom
      (SequentialFinsuppDerivedDiagonal.obstructionClass M (1 : k) q) = 0 := by
  have h := congrArg (fun g => g.hom (1 : k))
    (SequentialFinsuppDerivedDiagonal.diagonalMap_naturality (0 : M ⟶ M) q)
  change (SequentialFinsuppDerivedDiagonal.obstructionMap (0 : M ⟶ M) q).hom
      (SequentialFinsuppDerivedDiagonal.obstructionClass M (1 : k) q) =
    (SequentialFinsuppDerivedDiagonal.diagonalMap M q).hom 0 at h
  exact h.trans (map_zero _)

theorem identity_coefficient_retains_class (q : ℤ) :
    (SequentialFinsuppDerivedDiagonal.obstructionMap (𝟙 M) q).hom
        (SequentialFinsuppDerivedDiagonal.obstructionClass M (1 : k) q) =
      SequentialFinsuppDerivedDiagonal.obstructionClass M (1 : k) q := by
  have h := congrArg (fun g => g.hom (1 : k))
    (SequentialFinsuppDerivedDiagonal.diagonalMap_naturality (𝟙 M) q)
  exact h

abbrev B : ℕᵒᵖ ⥤ C := (Functor.const ℕᵒᵖ).obj M

local instance stageZero_mono (n : ℕ) :
    Mono (B.map (ModuleCat.SequentialFinsuppMonicLimits.zeroArrow n)) := by
  change Mono (𝟙 M)
  infer_instance

example : IsIso (ModuleCat.SequentialFinsuppLimitComparison.comparison B) :=
  ModuleCat.SequentialFinsuppMonicLimits.comparison_isIso B

def oneLimit : limit B :=
  ModuleCat.SequentialElementLimits.lift B (fun _ => (1 : k)) (fun _ => rfl)

def fixedCoefficient (i : ℕ) : F.obj (limit B) := Finsupp.single i oneLimit

/-- The original native coefficient map sends the explicit fixed
single-column preimage to exactly the same singleton in every stage. -/
theorem fixedCoefficient_projection (i : ℕ) (n : ℕᵒᵖ) :
    (limit.π (ModuleCat.SequentialFinsuppLimitComparison.mapped B) n).hom
        ((ModuleCat.SequentialFinsuppLimitComparison.comparison B).hom (fixedCoefficient i)) =
      Finsupp.single i (1 : k) := by
  ext j
  rw [ModuleCat.SequentialFinsuppLimitComparison.projection_coefficient]
  simp only [fixedCoefficient, Finsupp.single_apply]
  split_ifs
  · exact ModuleCat.SequentialElementLimits.lift_projection _ _ _ _
  · exact map_zero _

theorem fixedCoefficient_uniformSupport (i : ℕ) :
    ModuleCat.SequentialFinsuppLimitComparison.UniformSupport B
      ((ModuleCat.SequentialFinsuppLimitComparison.comparison B).hom (fixedCoefficient i)) :=
  ⟨(fixedCoefficient i).support,
    ModuleCat.SequentialFinsuppLimitComparison.comparison_support B (fixedCoefficient i)⟩

example : IsIso (AbelianInverseSystemDerivedLimit.unit
    (SequentialFinsuppDerivedDiagonal.I M)) := by
  exact SequentialSplitRlimUnits.unit_isIso (SequentialFinsuppDerivedDiagonal.I M)
    (SequentialFinsuppZeroSystemValues.sections A (ModuleCat.SequentialPrefixModules.section_ M))
    (SequentialFinsuppZeroSystemValues.sections_id A (ModuleCat.SequentialPrefixModules.section_ M)
      (ModuleCat.SequentialPrefixModules.section_step M))

end SequentialFinsuppFieldLimitClients
