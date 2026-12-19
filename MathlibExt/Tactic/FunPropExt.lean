/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/Tactic/FunPropExt.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the numeral leaf rule into the
namespace `MathlibExt.FunPropExt`; made the `fun_prop` attributes scoped and dropped those for
`Summable`, `HasSum` and `Integrable`.
-/

module
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Tactic.FunProp

/-!
# `fun_prop` extensions for `MDifferentiable`

Scoped `fun_prop` closure lemmas for `MDifferentiable` (identity, constants, numerals,
composition, sums, differences, negation, products, powers and constant multiples), enabled by
`open scoped MathlibExt.FunPropExt`. They are scoped so that they do not change `fun_prop` for
files that do not ask for them.
-/

open scoped Manifold

namespace MathlibExt.FunPropExt

section MDifferentiablePow

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedRing E'] [NormedAlgebra 𝕜 E']

/-- Numerals, as constant functions, are `MDifferentiable`. This is a `fun_prop` leaf rule:
without it, `fun_prop` gets stuck on goals like `MDifferentiable ... fun x => 3 x`, whose head
symbol is `OfNat.ofNat` (for the `OfNat (M → E') 3` instance). -/
public theorem mdifferentiable_ofNat (n : ℕ) :
    MDifferentiable I 𝓘(𝕜, E') (OfNat.ofNat (α := M → E') n) :=
  mdifferentiable_const (c := (OfNat.ofNat (α := E') n))

end MDifferentiablePow

attribute [scoped fun_prop] MDifferentiable mdifferentiable_id mdifferentiable_const
  MDifferentiable.comp MDifferentiable.add MDifferentiable.sub MDifferentiable.neg
  MDifferentiable.mul MDifferentiable.const_smul mdifferentiable_ofNat MDifferentiable.pow

end MathlibExt.FunPropExt
