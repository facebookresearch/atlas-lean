/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Logic.PositiveRelevant.Separation

/-!
# Tests for the strict chain of positive relevant calculi

Each step of the chain is due to the schemes the larger calculus adds: some instance of
contraction is no C⁺ theorem, some instance of one of the two E schemes is no T⁺ theorem, and
some instance of assertion is no E⁺ theorem. With `Frame.twj_ssubset_c`, the five calculi have
pairwise distinct theorem sets.
-/

namespace MathlibExt.Logic.PositiveRelevant.Tests

-- If `L` derives every instance of each scheme of `M`, every theorem of `M` is one of `L`.
private theorem logic_subset_of_derives {L M : System}
    (h : ∀ s, M.includes s → ∀ a b c, Derives L (s.form a b c)) : M.logic ⊆ L.logic := by
  intro x hx
  induction hx with
  | ax s hs a b c => exact h s hs a b c
  | mp _ _ ha hab => exact .mp ha hab
  | adj _ _ ha hb => exact .adj ha hb

example : ¬ ∀ a b c, Scheme.contract.form a b c ∈ System.c.logic := fun h =>
  proper_extensions.1.2 <| logic_subset_of_derives fun s hs a b c => by
    by_cases hc : System.c.includes s
    · exact .ax s hc a b c
    · obtain rfl : s = .contract := by cases s <;> simp_all [System.includes]
      exact h a b c

example : ¬ ∀ a b c, Scheme.elimE.form a b c ∈ System.t.logic ∧
    Scheme.meetE.form a b c ∈ System.t.logic := fun h =>
  proper_extensions.2.1.2 <| logic_subset_of_derives fun s hs a b c => by
    by_cases ht : System.t.includes s
    · exact .ax s ht a b c
    · obtain rfl | rfl : s = .elimE ∨ s = .meetE := by cases s <;> simp_all [System.includes]
      · exact (h a b c).1
      · exact (h a b c).2

example : ¬ ∀ a b c, Scheme.assertion.form a b c ∈ System.e.logic := fun h =>
  proper_extensions.2.2.2 <| logic_subset_of_derives fun s hs a b c => by
    by_cases he : System.e.includes s
    · exact .ax s he a b c
    · obtain rfl : s = .assertion := by cases s <;> simp_all [System.includes]
      exact h a b c

example : System.twj.logic ⊂ System.r.logic :=
  Frame.twj_ssubset_c.trans <| proper_extensions.1.trans <|
    proper_extensions.2.1.trans proper_extensions.2.2

example : Function.Injective System.logic := by
  obtain ⟨hct, hte, her⟩ := proper_extensions
  have hwc := Frame.twj_ssubset_c
  have hwt := hwc.trans hct
  have hwe := hwt.trans hte
  have hwr := hwe.trans her
  have hce := hct.trans hte
  have hcr := hce.trans her
  have htr := hte.trans her
  intro L M h
  cases L <;> cases M <;> first
    | rfl
    | exact absurd h (ne_of_ssubset ‹_›)
    | exact absurd h.symm (ne_of_ssubset ‹_›)

end MathlibExt.Logic.PositiveRelevant.Tests
