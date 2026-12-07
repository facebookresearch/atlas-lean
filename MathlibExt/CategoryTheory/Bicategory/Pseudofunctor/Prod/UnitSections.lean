/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import Batteries.Tactic.Lint

public import MathlibExt.CategoryTheory.Bicategory.Unit
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod

/-!
# Complete fixed sections of canonical point pseudofunctors

The full normal unit pseudofunctor followed by either product section gives
its corresponding original fixed-object section. Both identity comparisons
and composition comparisons are retained; at the right boundary the actual
left and right unitors at the identity are compared by the bicategory law.
No tricategory coherence laws or arbitrary-unit normalization theorem are
asserted here.
-/

@[expose] public section

namespace CategoryTheory.Gurski.UnitBicategory

open Category Bicategory Pseudofunctor

universe wC vC uC wD vD uD

variable {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

/-- Fixing the source unit and applying the normal unit functor gives the
original full left-fixed section, with its right-unitor compositor. -/
theorem normalFunctor_sectR (I : C) :
    (Bicategory.Prod.sectR star D).toPseudofunctor.comp
        (Pseudofunctor.prodMap (normalFunctor I) (Pseudofunctor.id D)) =
      (Bicategory.Prod.sectR I D).toPseudofunctor := by
  refine Pseudofunctor.ext' rfl
    (fun d => heq_of_eq (Iso.ext ?_))
    (fun f g => heq_of_eq (Iso.ext ?_))
  · apply Prod.ext
    · change 𝟙 (𝟙 I) ≫ (𝟙 (𝟙 I) ≫ 𝟙 (𝟙 I)) = 𝟙 (𝟙 I)
      simp only [Category.id_comp]
    · change 𝟙 (𝟙 d) ≫ 𝟙 (𝟙 d) = 𝟙 (𝟙 d)
      exact Category.id_comp _
  · apply Prod.ext
    · change 𝟙 (𝟙 I) ≫ ((ρ_ (𝟙 I)).inv ≫ 𝟙 _) = (ρ_ (𝟙 I)).inv
      simp only [Category.id_comp, Category.comp_id]
    · change 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) = 𝟙 (f ≫ g)
      exact Category.comp_id _

/-- The other fixed section retains the normal unit's right-unitor
compositor and compares it to the original left-unitor compositor. -/
theorem normalFunctor_sectL (I : C) :
    (Bicategory.Prod.sectL D star).toPseudofunctor.comp
        (Pseudofunctor.prodMap (Pseudofunctor.id D) (normalFunctor I)) =
      (Bicategory.Prod.sectL D I).toPseudofunctor := by
  refine Pseudofunctor.ext' rfl
    (fun d => heq_of_eq (Iso.ext ?_))
    (fun f g => heq_of_eq (Iso.ext ?_))
  · apply Prod.ext
    · change 𝟙 (𝟙 d) ≫ 𝟙 (𝟙 d) = 𝟙 (𝟙 d)
      exact Category.id_comp _
    · change 𝟙 (𝟙 I) ≫ (𝟙 (𝟙 I) ≫ 𝟙 (𝟙 I)) = 𝟙 (𝟙 I)
      simp only [Category.id_comp]
  · apply Prod.ext
    · change 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) = 𝟙 (f ≫ g)
      exact Category.comp_id _
    · change 𝟙 (𝟙 I) ≫ ((ρ_ (𝟙 I)).inv ≫ 𝟙 _) = (λ_ (𝟙 I)).inv
      simp only [Category.id_comp, Category.comp_id]
      exact (Bicategory.unitors_inv_equal (a := I)).symm

end CategoryTheory.Gurski.UnitBicategory

#print axioms CategoryTheory.Gurski.UnitBicategory.normalFunctor_sectR
#print axioms CategoryTheory.Gurski.UnitBicategory.normalFunctor_sectL

run_cmd Lean.Elab.Command.liftCoreM do
  let targets := #[
    (``CategoryTheory.Gurski.UnitBicategory.normalFunctor_sectR, false),
    (``CategoryTheory.Gurski.UnitBicategory.normalFunctor_sectL, false)
  ]
  let env ← Lean.getEnv
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "co-located source owner selected count"
  for (target, isDefinition) in targets do
    let info ← Lean.getConstInfo target
    if Lean.isPrivateName target || info.isUnsafe || info.isPartial || info.type.hasSorry then
      throwError "co-located source owner invalid type {target}"
    match info with
    | .defnInfo value =>
        if !isDefinition || value.value.hasSorry then
          throwError "co-located source owner invalid actual definition {target}"
    | .thmInfo value =>
        if isDefinition || value.value.hasSorry then
          throwError "co-located source owner invalid actual theorem {target}"
    | _ => throwError "co-located source owner actual body unavailable {target}"
    if env.isAutoDecl target || env.isProjectionFn target ||
        Lean.Linter.isDeprecated env target ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments target) then
      throwError "co-located source owner skipped {target}"
    for ax in (← Lean.collectAxioms target) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError "co-located source owner axiom {target}: {ax}"
    let results ← Batteries.Tactic.Lint.lintCore #[target] checks
    if results.size != 1 then throwError "co-located source owner returned count {target}"
    for (check, findings) in results do
      if check.name != `unusedArguments || !findings.isEmpty then
        throwError "co-located source owner unused arguments {target}"
    Lean.logInfo m!"co-located source owner {target}: actual body+type/Std3/noSkip/unused0"
