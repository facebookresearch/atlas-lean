/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SessionTypes.Multiparty.RecursiveLTS

/-!
# Synchronous LTS of guarded recursive global types: statement-stage fixtures

Kernel-checked constructor derivations and `cases` refutations over four roles, two payload
sorts and two labels: a repeating loop steps by its message back to itself and not to its
one-step unfolding; a later interaction of a prefix's sender does not step before the prefix,
with or without recursion; choice congruence needs the same label in every branch; an empty
choice has no step; and the loop has a three-step trace.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SessionTypes
namespace RecursiveLTSTests

/-- Roles for examples. -/
inductive Role where
  | p : Role
  | q : Role
  | r : Role
  | s : Role
deriving DecidableEq

/-- Payload sorts for examples. -/
inductive Pay where
  | U : Pay
  | V : Pay
deriving DecidableEq

/-- Labels for examples. -/
inductive Lab where
  | a : Lab
  | b : Lab
deriving DecidableEq

/-- Global types of the examples. -/
abbrev Glob := RecGlobalType Role Pay Lab

/-- Global labels of the examples. -/
abbrev Lbl := GlobalType.Label Role Pay Lab

/-- `μt.p→q:U.t`. -/
def loop : Glob := .mu (.msg .p .q .U (.var 0))

/-- `p→q:U.p→r:V.end`. -/
def twoMsg : Glob := .msg .p .q .U (.msg .p .r .V .end)

/-- `μt.p→q:U.p→r:V.t`. -/
def twoMsgLoop : Glob := .mu (.msg .p .q .U (.msg .p .r .V (.var 0)))

/-- `r→s{a:p→q:U.end, b:p→q:V.end}`. -/
def unequal : Glob :=
  .choice .r .s (.cons .a (.msg .p .q .U .end) (.cons .b (.msg .p .q .V .end) .nil))

/-- `r→s{a:p→q:U.end, b:p→q:U.end}`. -/
def equal : Glob :=
  .choice .r .s (.cons .a (.msg .p .q .U .end) (.cons .b (.msg .p .q .U .end) .nil))

/-- `p→q{}`. -/
def empty : Glob := .choice .p .q .nil

/-! ## T24b: a recursion binder has no label of its own -/

/-- T24b: the loop steps by `p→q:U` to itself, and not to its one-step unfolding
`p→q:U.loop`. -/
example : RecGlobalType.Step loop (.msg .p .q .U) loop ∧
    ¬ RecGlobalType.Step loop (.msg .p .q .U) (.msg .p .q .U loop) := by
  refine ⟨.mu .msg, fun h => ?_⟩
  cases h with
  | mu h =>
    cases h
    contradiction

/-! ## T26: a prefix's sender cannot act ahead of the prefix -/

/-- T26a: in `p→q:U.p→r:V.end` the prefix steps, then `p→r:V`; `p→r:V` shares the sender `p`
with the prefix and has no first step. -/
example : RecGlobalType.Step twoMsg (.msg .p .q .U) (.msg .p .r .V .end) ∧
    RecGlobalType.Step (.msg .p .r .V .end : Glob) (.msg .p .r .V) .end ∧
    ¬ ∃ G', RecGlobalType.Step twoMsg (.msg .p .r .V) G' := by
  refine ⟨.msg, .msg, ?_⟩
  rintro ⟨G', h⟩
  cases h
  contradiction

/-- T26b: the same under recursion: `μt.p→q:U.p→r:V.t` steps by `p→q:U` and has no first
`p→r:V` step. -/
example : RecGlobalType.Step twoMsgLoop (.msg .p .q .U) (.msg .p .r .V twoMsgLoop) ∧
    ¬ ∃ G', RecGlobalType.Step twoMsgLoop (.msg .p .r .V) G' := by
  refine ⟨.mu .msg, ?_⟩
  rintro ⟨G', h⟩
  cases h with
  | mu h =>
    cases h
    contradiction

/-! ## T27: choice congruence -/

/-- T27a: choice congruence needs the same label in every branch: `r→s{a:p→q:U.end,
b:p→q:V.end}` has no `p→q:U` step, while `r→s{a:p→q:U.end, b:p→q:U.end}` has one. -/
example : RecGlobalType.Step equal (.msg .p .q .U)
      (.choice .r .s (.cons .a .end (.cons .b .end .nil))) ∧
    ¬ ∃ G', RecGlobalType.Step unequal (.msg .p .q .U) G' := by
  refine ⟨?_, ?_⟩
  · apply RecGlobalType.Step.choiceCongr
    all_goals first | decide | exact .cons .msg (.cons .msg .nil)
  · rintro ⟨G', h⟩
    cases h with
    | choiceCongr hb =>
      cases hb with
      | cons _ hb =>
        cases hb with
        | cons h =>
          cases h with
          | msgCongr h => cases h

/-- T27b: the empty choice `p→q{}` has no step, for any label. -/
example : ¬ ∃ (ℓ : Lbl) (G' : Glob), RecGlobalType.Step empty ℓ G' := by
  rintro ⟨ℓ, G', h⟩
  cases h with
  | choice h => cases h
  | choiceCongr => contradiction

/-! ## T28a: a three-step trace -/

/-- T28a: the loop has a three-step trace by `p→q:U` back to itself. -/
example : RecGlobalType.lts.MTr loop [.msg .p .q .U, .msg .p .q .U, .msg .p .q .U] loop := by
  have h : RecGlobalType.lts.Tr loop (.msg .p .q .U) loop := .mu .msg
  exact .stepL h (.stepL h (.stepL h .refl))

end RecursiveLTSTests
end Cslib.SessionTypes
