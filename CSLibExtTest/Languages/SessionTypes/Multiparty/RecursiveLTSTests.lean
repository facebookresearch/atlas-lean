/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SessionTypes.Multiparty.RecursiveLTS

/-!
# Synchronous LTS of guarded recursive global types: fixtures

Kernel-checked constructor derivations and `cases` refutations over four roles, two payload
sorts and two labels: a repeating loop steps by its message back to itself and not to its
one-step unfolding; a later interaction of a prefix's sender does not step before the prefix,
with or without recursion; choice congruence needs the same label in every branch; an empty
choice has no step; and the loop has a three-step trace. Further fixtures use each theorem.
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

/-! ## A recursion binder has no label of its own -/

/-- The loop steps by `p→q:U` to itself, and not to its one-step unfolding
`p→q:U.loop`. -/
example : RecGlobalType.Step loop (.msg .p .q .U) loop ∧
    ¬ RecGlobalType.Step loop (.msg .p .q .U) (.msg .p .q .U loop) := by
  refine ⟨.mu .msg, fun h => ?_⟩
  cases h with
  | mu h =>
    cases h
    contradiction

/-! ## A prefix's sender cannot act ahead of the prefix -/

/-- In `p→q:U.p→r:V.end` the prefix steps, then `p→r:V`; `p→r:V` shares the sender `p`
with the prefix and has no first step. -/
example : RecGlobalType.Step twoMsg (.msg .p .q .U) (.msg .p .r .V .end) ∧
    RecGlobalType.Step (.msg .p .r .V .end : Glob) (.msg .p .r .V) .end ∧
    ¬ ∃ G', RecGlobalType.Step twoMsg (.msg .p .r .V) G' := by
  refine ⟨.msg, .msg, ?_⟩
  rintro ⟨G', h⟩
  cases h
  contradiction

/-- The same under recursion: `μt.p→q:U.p→r:V.t` steps by `p→q:U` and has no first
`p→r:V` step. -/
example : RecGlobalType.Step twoMsgLoop (.msg .p .q .U) (.msg .p .r .V twoMsgLoop) ∧
    ¬ ∃ G', RecGlobalType.Step twoMsgLoop (.msg .p .r .V) G' := by
  refine ⟨.mu .msg, ?_⟩
  rintro ⟨G', h⟩
  cases h with
  | mu h =>
    cases h
    contradiction

/-! ## Choice congruence -/

/-- Choice congruence needs the same label in every branch: `r→s{a:p→q:U.end,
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

/-- The empty choice `p→q{}` has no step, for any label. -/
example : ¬ ∃ (ℓ : Lbl) (G' : Glob), RecGlobalType.Step empty ℓ G' := by
  rintro ⟨ℓ, G', h⟩
  cases h with
  | choice h => cases h
  | choiceCongr => contradiction

/-! ## A three-step trace -/

/-- The loop has a three-step trace by `p→q:U` back to itself. -/
example : RecGlobalType.lts.MTr loop [.msg .p .q .U, .msg .p .q .U, .msg .p .q .U] loop := by
  have h : RecGlobalType.lts.Tr loop (.msg .p .q .U) loop := .mu .msg
  exact .stepL h (.stepL h (.stepL h .refl))

/-! ## Fixtures for the theorems

Fixtures that use the theorems, one or more for each: no step, by induction on derivations; a
prefix's receiver acting ahead; traces of every length; transport along regular-tree
equality; local determinism and uniqueness; projection soundness on the loop, for a given
projection, and on a three-party loop; preservation of well-formedness; and agreement with
finite steps on the native two-buyer protocol. -/

/-- Local types of the examples. -/
abbrev Loc := RecLocalType Role Pay Lab

/-- `E = μt.p→q{a:t, b:r→s:U.end}`. -/
def E : Glob := .mu (.choice .p .q (.cons .a (.var 0) (.cons .b (.msg .r .s .U .end) .nil)))

/-- `E` has no `r→s:U` step. Branch `b` can take that step on its own, but the enclosing
choice takes it only if branch `a`, which is `E` again, takes it too, and derivations are
finite. -/
example : ¬ ∃ G', RecGlobalType.Step E (.msg .r .s .U) G' := by
  rintro ⟨G', h⟩
  refine RecGlobalType.Step.rec
    (motive_1 := fun X ℓ _ _ => (X = E ∨
      X = .choice .p .q (.cons .a E (.cons .b (.msg .r .s .U .end) .nil))) →
        ℓ = .msg .r .s .U → False)
    (motive_2 := fun bs ℓ _ _ => bs = .cons .a E (.cons .b (.msg .r .s .U .end) .nil) →
      ℓ = .msg .r .s .U → False) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h (Or.inl rfl) rfl
  · rintro _ _ _ _ (h | h) <;> cases h
  · rintro _ _ _ _ _ _ _ h
    cases h
  · rintro _ _ _ _ _ _ _ _ _ _ _ _ (h | h) <;> cases h
  · rintro _ _ _ _ _ _ _ _ _ _ _ ih (h | h) hl
    · cases h
    · cases h
      exact ih rfl hl
  · rintro _ _ _ _ ih (h | h) hl
    · cases h
      exact ih (Or.inr rfl) hl
    · cases h
  · rintro _ h
    cases h
  · rintro _ _ _ _ _ _ _ _ ih _ h hl
    cases h
    exact ih (Or.inl rfl) hl

/-- The unguarded binder `μt.t` has no step: its only rule, the recursion rule, needs a
step of its one-step unfolding, which is itself. -/
example : ¬ ∃ (ℓ : Lbl) (G' : Glob), RecGlobalType.Step (.mu (.var 0)) ℓ G' := by
  rintro ⟨ℓ, G', h⟩
  refine RecGlobalType.Step.rec (motive_1 := fun X _ _ _ => X = (.mu (.var 0) : Glob) → False)
    (motive_2 := fun _ _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h rfl
  · rintro _ _ _ _ h
    cases h
  · rintro _ _ _ _ _ _ h
    cases h
  · rintro _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · rintro _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h
  · rintro _ _ _ _ ih h
    cases h
    exact ih rfl
  · intros
    trivial
  · intros
    trivial

/-- A prefix's receiver cannot act ahead of the prefix either: `p→q:U.q→r:V.end` has no
first `q→r:V` step. -/
example : ¬ ∃ G', RecGlobalType.Step (.msg .p .q .U (.msg .q .r .V .end) : Glob)
    (.msg .q .r .V) G' := by
  rintro ⟨G', h⟩
  cases h
  contradiction

/-- The loop has a `p→q:U` trace of every length back to itself. -/
example : ∀ n, RecGlobalType.lts.MTr loop (List.replicate n (.msg .p .q .U)) loop := by
  intro n
  induction n with
  | zero => exact .refl
  | succ n ih => exact .stepL (.mu .msg) ih

/-- Transport along `loop ≃ p→q:U.loop`: the loop's step is matched by its one-step
unfolding, with tree-equal targets. -/
example : ∃ H', RecGlobalType.Step (.msg .p .q .U loop : Glob) (.msg .p .q .U) H' ∧
    loop.TreeEq H' :=
  RecGlobalType.Step.treeEq_transport (G := loop) (by decide) (by decide)
    ((RecGlobalType.labelsCheck_iff loop).1 (by decide))
    ((RecGlobalType.labelsCheck_iff _).1 (by decide))
    (RecGlobalType.treeEq_unfold (by decide) (by decide)) (.mu .msg)

/-- `μX.q!U;X`. -/
def loopP : Loc := .mu (.send .q .U (.var 0))

/-- Local transport along `loopP ≃ q!U;loopP`. -/
example : ∃ T', RecLocalType.Step (.send .q .U loopP : Loc) (.send .q .U) T' ∧
    loopP.TreeEq T' :=
  RecLocalType.Step.treeEq_transport (T := loopP) (by decide) (by decide)
    ((RecLocalType.labelsCheck_iff loopP).1 (by decide))
    (RecLocalType.treeEq_unfold (by decide) (by decide)) (.mu .send)

/-- `q⊕{a:loopP, b:end}`. -/
def selP : Loc := .select .q (.cons .a loopP (.cons .b .end .nil))

/-- Local uniqueness: every `q⊕a` step of `selP` reaches a type tree-equal to `loopP`. -/
example (T : Loc) (h : RecLocalType.Step selP (.select .q .a) T) : T.TreeEq loopP :=
  RecLocalType.Step.treeEq_unique ((RecLocalType.labelsCheck_iff selP).1 (by decide)) h
    (.select (by simp [RecType.Branches.entries]))

/-- Local determinism: every `q⊕a` step of `selP` reaches `loopP` itself. -/
example (T : Loc) (h : RecLocalType.Step selP (.select .q .a) T) : T = loopP :=
  RecLocalType.Step.deterministic ((RecLocalType.labelsCheck_iff selP).1 (by decide)) h
    (.select (by simp [RecType.Branches.entries]))

/-- Projection soundness on the loop: `p`'s projection steps by `q!U` up to tree
equality, and the bystander `r` keeps its projection. -/
example : (∃ T T', RecGlobalType.Projects .p loop T ∧ RecGlobalType.Projects .p loop T' ∧
      ∃ T'', T.Step (.send .q .U) T'' ∧ T''.TreeEq T') ∧
    ∃ T T', RecGlobalType.Projects .r loop T ∧ RecGlobalType.Projects .r loop T' ∧
      T.TreeEq T' := by
  obtain ⟨-, h⟩ := RecGlobalType.project_step_sound (by decide)
    (.mu .msg : RecGlobalType.Step loop (.msg .p .q .U) loop)
  obtain ⟨T, T', h1, h2, h3, -, -⟩ := h .p
  obtain ⟨X, X', g1, g2, -, -, g3⟩ := h .r
  exact ⟨⟨T, T', h1, h2, h3 rfl⟩, X, X', g1, g2, g3 (by decide) (by decide)⟩

/-- Projection soundness for a given projection: the computed projection of the loop onto `p`
steps by `q!U` to a type tree-equal to a projection of the loop after its step. -/
example : ∃ T T', loop.project? .p = some T ∧ RecGlobalType.Projects .p loop T' ∧
    ∃ T'', T.Step (.send .q .U) T'' ∧ T''.TreeEq T' := by
  obtain ⟨T, hT⟩ : ∃ T, loop.project? .p = some T := Option.isSome_iff_exists.1 (by decide)
  obtain ⟨g1, g2, g3⟩ := RecGlobalType.project?_closed_guarded_labelsValid hT
  obtain ⟨T', -, -, -, hT', h1, -, -⟩ := RecGlobalType.Projects.step_sound (by decide)
    (.mu .msg : RecGlobalType.Step loop (.msg .p .q .U) loop) (RecGlobalType.project?_sound hT)
    g1 g2 g3
  exact ⟨T, T', hT, hT', h1 rfl⟩

/-- Payload sorts of the three-party loop. -/
inductive Pay3 where
  | U : Pay3
  | V : Pay3
  | W : Pay3
deriving DecidableEq

/-- Global types of the three-party loop. -/
abbrev Glob3 := RecGlobalType Role Pay3 Lab

/-- `three = μt.p→q:U.q→r:V.r→p:W.t`. -/
def three : Glob3 := .mu (.msg .p .q .U (.msg .q .r .V (.msg .r .p .W (.var 0))))

/-- `q→r:V.r→p:W.three`, the three-party loop after its first step. -/
def threeAfter : Glob3 := .msg .q .r .V (.msg .r .p .W three)

/-- Projection soundness on the three-party loop: after `p→q:U`, `q`'s projection steps
by `p?U` up to tree equality, and the bystander `r` keeps its projection. -/
example : (∃ T T', RecGlobalType.Projects .q three T ∧
      RecGlobalType.Projects .q threeAfter T' ∧ ∃ T'', T.Step (.recv .p .U) T'' ∧ T''.TreeEq T') ∧
    ∃ T T', RecGlobalType.Projects .r three T ∧ RecGlobalType.Projects .r threeAfter T' ∧
      T.TreeEq T' := by
  obtain ⟨-, h⟩ := RecGlobalType.project_step_sound (by decide)
    (.mu .msg : RecGlobalType.Step three (.msg .p .q .U) threeAfter)
  obtain ⟨T, T', h1, h2, -, h3, -⟩ := h .q
  obtain ⟨X, X', g1, g2, -, -, g3⟩ := h .r
  exact ⟨⟨T, T', h1, h2, h3 rfl⟩, X, X', g1, g2, g3 (by decide) (by decide)⟩

/-- The three-party loop stays well-formed after its first step. -/
example : threeAfter.WellFormed :=
  RecGlobalType.WellFormed.step (G := three) (by decide) (.mu .msg)

/-- Roles of the two-buyer protocol. -/
inductive TBRole where
  | buyer1 : TBRole
  | buyer2 : TBRole
  | seller : TBRole
deriving DecidableEq

/-- Payload sorts of the two-buyer protocol. -/
inductive TBSort where
  | str : TBSort
  | int : TBSort
  | date : TBSort
deriving DecidableEq

/-- Choice labels of the two-buyer protocol. -/
inductive TBLabel where
  | ok : TBLabel
  | quit : TBLabel
deriving DecidableEq

/-- The native two-buyer global type. -/
def twoBuyer : GlobalType TBRole TBSort TBLabel :=
  .msg .buyer1 .seller .str
    (.msg .seller .buyer1 .int
      (.msg .seller .buyer2 .int
        (.msg .buyer1 .buyer2 .int
          (.choice .buyer2 .seller
            (.cons .ok
              (.msg .buyer2 .seller .str
                (.msg .seller .buyer2 .date .end))
              (.cons .quit .end .nil))))))

/-- The two-buyer global type after its first message. -/
def twoBuyerAfter : GlobalType TBRole TBSort TBLabel :=
  .msg .seller .buyer1 .int
    (.msg .seller .buyer2 .int
      (.msg .buyer1 .buyer2 .int
        (.choice .buyer2 .seller
          (.cons .ok
            (.msg .buyer2 .seller .str
              (.msg .seller .buyer2 .date .end))
            (.cons .quit .end .nil)))))

/-- The two-buyer protocol's first message steps in the embedding. -/
example : twoBuyer.toRec.Step (.msg .buyer1 .seller .str) twoBuyerAfter.toRec :=
  GlobalType.step_toRec_iff.1 .msg

/-- Every embedded step of the two-buyer protocol by its first message lands in the image
of the embedding, at the embedding of `twoBuyerAfter`. -/
example (X : RecGlobalType TBRole TBSort TBLabel)
    (h : twoBuyer.toRec.Step (.msg .buyer1 .seller .str) X) : X = twoBuyerAfter.toRec := by
  obtain ⟨G', rfl⟩ := GlobalType.step_toRec_image h
  cases GlobalType.step_toRec_iff.2 h with
  | msg => rfl
  | msgCongr _ h1 => exact absurd rfl h1

/-- The seller cannot answer before the request, natively or in the embedding. -/
example : ¬ ∃ X, twoBuyer.toRec.Step (.msg .seller .buyer1 .int) X := by
  rintro ⟨X, h⟩
  obtain ⟨G', rfl⟩ := GlobalType.step_toRec_image h
  cases GlobalType.step_toRec_iff.2 h with
  | msgCongr _ _ h2 => exact h2 rfl

end RecursiveLTSTests
end Cslib.SessionTypes
