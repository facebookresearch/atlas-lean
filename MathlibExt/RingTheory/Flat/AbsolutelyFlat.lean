/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Absolutely flat commutative rings

A commutative ring is absolutely flat when every module over it is flat.

## Main definitions

* `IsAbsolutelyFlat`: every module over `R` in the universe of `R` is flat.

## Basic properties

* `IsAbsolutelyFlat.flat`: over an absolutely flat ring, every module, in any universe, is flat.

## Implementation notes

The class quantifies over the modules in the universe of `R`, the universe in which `Module.Flat`
takes its test modules. `IsAbsolutelyFlat.flat` shows that nothing is lost: a relation among
finitely many elements of a module already holds in the submodule they span, which is finitely
generated and so has a copy in the universe of `R`, and the equational criterion for flatness
passes from these submodules to the whole module.

`Algebra.WeaklyEtale`, whose docstring also calls it absolutely flat, is the notion for ring maps
in the same definition of the Stacks project. It is a different notion: every ring is weakly étale
over itself, while `ℤ` is not absolutely flat; see the tests.

## References

* [The Stacks project authors, *The Stacks Project* (Tag 092B)][stacks-project]
* [A. Altman and S. Kleiman, *A Term of Commutative Algebra* (Exercise (10.9))][altman2013term]
-/

@[expose] public section

universe u v

/-- **Absolutely flat commutative ring.** For a commutative ring $R$, absolute flatness asks that
every $R$-module $M$ be flat: tensoring over $R$ with $M$ preserves injective linear maps. The
modules quantified over are those in the universe of $R$; by `IsAbsolutelyFlat.flat`, modules in
every universe are then flat.

Source: [The Stacks project authors, *The Stacks Project* (Tag 092B, Definition 15.106.1, for a
ring)][stacks-project]; [A. Altman and S. Kleiman, *A Term of Commutative Algebra* (Exercise
(10.9)(1), p. 61)][altman2013term]. -/
@[mk_iff]
class IsAbsolutelyFlat (R : Type u) [CommRing R] : Prop where
  /-- Every module over `R` in the universe of `R` is flat. -/
  out (M : Type u) [AddCommGroup M] [Module R M] : Module.Flat R M

namespace IsAbsolutelyFlat

variable {R : Type u} [CommRing R] [IsAbsolutelyFlat R]

-- Modules in any universe are flat: a relation `∑ i, f i • x i = 0` already holds in the span of
-- the `x i`, which is finitely generated, so has a flat copy in the universe of `R`; by the
-- equational criterion the relation is trivial there, hence in the whole module.
theorem flat (M : Type v) [AddCommGroup M] [Module R M] : Module.Flat R M := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx => ?_
  let N : Submodule R M := Submodule.span R (Set.range x)
  have : Module.Finite R N := Module.Finite.span_of_finite R (Set.finite_range x)
  have : Small.{u} N := Module.Finite.small R N
  have : Module.Flat R (Shrink.{u} N) := IsAbsolutelyFlat.out _
  have : Module.Flat R N := Module.Flat.of_shrink
  let x' : Fin l → N := fun i => ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hx' : ∑ i, f i • x' i = 0 := by
    apply Subtype.ext
    simpa [x'] using hfx
  obtain ⟨k, a, y, hxy, hfa⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hx'
  refine ⟨k, a, fun j => (y j : M), fun i => ?_, hfa⟩
  simpa [x'] using congrArg Subtype.val (hxy i)

end IsAbsolutelyFlat
