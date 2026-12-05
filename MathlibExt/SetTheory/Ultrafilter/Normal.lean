/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Normal ultrafilters

Normality concerns functions that are regressive on a set in the ultrafilter. It does not by
itself require nonprincipality or completeness.
-/

@[expose] public section

namespace Ultrafilter

/-- An ultrafilter on a cardinal is *normal* if every function which strictly decreases its
argument on a set in the ultrafilter has a fiber in the ultrafilter. For a cardinal `κ`, take
`ι = κ.ord.ToType`, the initial ordinal of cardinality `κ` with its ordinal order. The same
predicate makes sense on any type equipped with a strict comparison.

Source: P. Koepke, *Set Theory*, winter semester 2018/19, §21, Definition 175. -/
def IsNormal {ι : Type*} [LT ι] (U : Ultrafilter ι) : Prop :=
  ∀ h : ι → ι, {i | h i < i} ∈ U → ∃ γ : ι, {i | h i = γ} ∈ U

/-- A principal ultrafilter is normal: every function is constant on its generating singleton. -/
@[simp] theorem isNormal_pure {ι : Type*} [LT ι] (a : ι) : (pure a : Ultrafilter ι).IsNormal :=
  fun h _ ↦ ⟨h a, mem_pure.mpr rfl⟩

end Ultrafilter
