/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.Density

/-!
# Density tests

An initial `true` can be prepended to an arbitrary word, but cannot be removed to
make a prefix beginning in `false`. A final `true` can be appended to any word.
-/

namespace Cslib.Language

private def startsTrue : Language Bool := {w | w.head? = some true}
private def endsTrue : Language Bool := {w | w.getLast? = some true}

-- Compute the extension witnesses without using the density API.
private theorem prepend_true (w : List Bool) : [true] ++ w ∈ startsTrue := rfl

private theorem append_true (w : List Bool) : w ++ [true] ∈ endsTrue := by
  change (w ++ [true]).getLast? = some true
  simp

private theorem not_startsTrue (w : List Bool) : [false] ++ w ∉ startsTrue := by
  change some false ≠ some true
  decide

example : IsDenseUnder suffixClosure startsTrue :=
  isDenseUnder_iff.mpr fun w => mem_suffixClosure_iff.mpr ⟨[true], prepend_true w⟩

example : IsDenseUnder infixClosure startsTrue :=
  isDenseUnder_iff.mpr fun w => mem_infixClosure_iff.mpr ⟨[true], [], by simpa using prepend_true w⟩

example : ¬ IsDenseUnder (fun L => rightQuotientLang L ⊤) startsTrue := by
  intro h
  obtain ⟨w, _, hw⟩ := mem_rightQuotientLang.mp (isDenseUnder_iff.mp h [false])
  exact not_startsTrue w hw

example : IsDenseUnder (fun L => rightQuotientLang L ⊤) endsTrue :=
  isDenseUnder_iff.mpr fun w => mem_rightQuotientLang.mpr ⟨[true], trivial, append_true w⟩

example : IsPrefixDense endsTrue :=
  isDenseUnder_iff.mpr fun w =>
    mem_rightQuotientLang_top_iff_prefix.mpr ⟨_, append_true w, List.prefix_append w [true]⟩

example : IsSuffixDense startsTrue :=
  isDenseUnder_iff.mpr fun w => mem_suffixClosure_iff.mpr ⟨[true], prepend_true w⟩

example : IsInfixDense endsTrue :=
  isDenseUnder_iff.mpr fun w => mem_infixClosure_iff.mpr ⟨[], [true], append_true w⟩

example : ¬ IsDenseUnder id endsTrue := by
  intro h
  have hnil := isDenseUnder_iff.mp h []
  change none = some true at hnil
  contradiction

example : IsDenseUnder id (⊤ : Language Bool) :=
  isDenseUnder_iff.mpr fun _ => trivial

-- Even over the empty alphabet, the empty language misses `[]`.
example : ¬ IsDenseUnder infixClosure (⊥ : Language Empty) := by
  intro h
  obtain ⟨_, _, hmem⟩ := mem_infixClosure_iff.mp (isDenseUnder_iff.mp h [])
  exact hmem

example : ([] : List Bool) ∈ rightQuotientLang ({[true]} : Language Bool) ⊤ :=
  mem_rightQuotientLang_top_iff_prefix.mpr ⟨[true], rfl, List.nil_prefix⟩

example : ([] : List Bool) ∈ suffixClosure ({[true]} : Language Bool) :=
  mem_suffixClosure_iff.mpr ⟨[true], rfl⟩

example : [false] ∉ infixClosure ({[]} : Language Bool) := by
  intro h
  obtain ⟨x, y, hxy⟩ := mem_infixClosure_iff.mp h
  have hl := congrArg List.length (_root_.Language.mem_singleton _ _ |>.mp hxy)
  simp at hl

end Cslib.Language
