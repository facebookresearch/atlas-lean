/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

public meta section


/-!
# Attributes driving the conjugate normalizer

The `conjugate` tactic normalizes expressions of the form
`conjugateEquiv adjT adjS φ` by pushing the conjugation through the
structure of `φ`. Knowledge about how conjugation interacts with specific
constructors is declarative and stored in two scoped environments.

* `@[conjugate]` marks a push-through lemma whose statement after
  introducing binders has shape

    conjugateEquiv A B Φ = Ψ

  where `Ψ` may itself contain `conjugateEquiv` applied to strict
  subterms of `Φ`. The normalizer matches `Φ`, rewrites with the lemma,
  then recurses into those subterms. The attribute validator checks only
  that the left-hand side has shape `conjugateEquiv _ _ _` and is an
  equation; it does not enforce strict decrease. Ensuring recursive
  occurrences are on strict subterms is the rule author's obligation.

* `@[conjugate_adj]` marks a definition producing an adjunction
  `f ⊣ g`. These supply the intermediate adjunction required when
  splitting a composite `β ≫ α`; no rewriting can synthesize that
  piece of data.

Both databases are small arrays scanned linearly. Discrimination by head
symbol happens at use site; a discrimination tree would save little.
-/

open Lean Meta Elab

namespace CategoryTheory.Bicategory.Conjugate

/-- Environment extension holding names tagged `@[conjugate]`. -/
initialize conjugateRuleExt :
    SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun arr nm => if arr.contains nm then arr else arr.push nm
  }

/-- Environment extension holding names tagged `@[conjugate_adj]`. -/
initialize conjugateAdjExt :
    SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun arr nm => if arr.contains nm then arr else arr.push nm
  }

/-- Validate that a declaration has shape suitable for `@[conjugate]`.
This is a same-file helper for the attribute handler; its strict-decrease
obligation is the rule author's responsibility and is not enforced here. -/
private def checkConjugateRule (declName : Name) : MetaM Unit := do
  let info ← getConstInfo declName
  let (_, _, typeStripped) ← forallMetaTelescope info.type
  let typeStripped ← whnfR typeStripped
  unless typeStripped.isAppOfArity ``Eq 3 do
    throwError "@[conjugate] {declName} must be an equation"
  let lhs := typeStripped.getArg! 1
  unless lhs.isAppOfArity ``DFunLike.coe 6 do
    throwError "@[conjugate] left hand side of {declName} is not `conjugateEquiv _ _ _`"
  let fn := lhs.getArg! 4
  unless fn.isAppOf ``conjugateEquiv do
    throwError "@[conjugate] left hand side of {declName} is not an application of `conjugateEquiv`"

/-- Validate that a declaration has shape suitable for `@[conjugate_adj]`.
Same-file helper; not part of the public API. -/
private def checkConjugateAdj (declName : Name) : MetaM Unit := do
  let info ← getConstInfo declName
  let (_, _, typeStripped) ← forallMetaTelescope info.type
  let typeStripped ← whnfR typeStripped
  unless typeStripped.isAppOfArity ``Adjunction 6 do
    throwError "@[conjugate_adj] {declName} does not have type `f ⊣ g`"

initialize registerBuiltinAttribute {
  name := `conjugate
  descr := "push-through rule for conjugate normalizer: left hand side is `conjugateEquiv A B Φ`"
  add := fun decl _ kind => do
    MetaM.run' (checkConjugateRule decl)
    conjugateRuleExt.add decl kind
}

initialize registerBuiltinAttribute {
  name := `conjugate_adj
  descr := "canonical adjunction constructor for conjugate normalizer intermediate synthesis"
  add := fun decl _ kind => do
    MetaM.run' (checkConjugateAdj decl)
    conjugateAdjExt.add decl kind
}

/-- Retrieve registered `@[conjugate]` rules in order of registration. -/
def getConjugateRules : CoreM (Array Name) := do
  return conjugateRuleExt.getState (← getEnv)

/-- Retrieve registered `@[conjugate_adj]` declarations. -/
def getConjugateAdjs : CoreM (Array Name) := do
  return conjugateAdjExt.getState (← getEnv)

end CategoryTheory.Bicategory.Conjugate

end
