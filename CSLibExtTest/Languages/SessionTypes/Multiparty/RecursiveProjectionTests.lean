/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SessionTypes.Multiparty.RecursiveProjection

/-!
# Projection of guarded recursive global types: fixtures

Kernel `decide` fixtures over five roles, three payload sorts and nine labels, on `project?`,
`treeEqB`, `dormantB`, `productiveB` and `decidableWellFormed`: repeating communication and a
branch loop with stop, a role leaving before a dormant loop, an outer binder referenced
through a vacuous inner binder, two presentations of one tree, unequal and equal bystander
branches, branch order, principal self-interaction, empty and duplicate labels, the
closedness and guardedness gate, outsiders, the active silent cycle, a dormant branch against
an active one, a role-silent cycle that Definition 4.1 of Honda, Yoshida and Carbone (2016)
also rejects, a protocol that dormant anchoring accepts and that definition rejects, binder
shadowing, a three-party loop, and the finite raw-branch caveat.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SessionTypes
namespace RecursiveProjectionTests

/-- Roles for examples. -/
inductive Role where
  | p : Role
  | q : Role
  | r : Role
  | s : Role
  | o : Role
deriving DecidableEq

/-- Payload sorts for examples. -/
inductive Pay where
  | U : Pay
  | V : Pay
  | W : Pay
deriving DecidableEq

/-- Labels for examples. -/
inductive Lab where
  | a : Lab
  | b : Lab
  | again : Lab
  | stop : Lab
  | exit : Lab
  | idle : Lab
  | act : Lab
  | x : Lab
  | y : Lab
deriving DecidableEq

/-- Global types of the examples. -/
abbrev Glob := RecGlobalType Role Pay Lab

/-- Local types of the examples. -/
abbrev Loc := RecLocalType Role Pay Lab

/-- The computed projection of `G` onto `role` is defined and tree-equal to `T`. -/
def projEq (G : Glob) (role : Role) (T : Loc) : Bool :=
  match G.project? role with
  | some T' => T'.treeEqB T
  | none => false

/-- The computed projections of `G` and `G'` onto `role` are defined and tree-equal. -/
def projSame (G G' : Glob) (role : Role) : Bool :=
  match G.project? role, G'.project? role with
  | some T, some T' => T.treeEqB T'
  | _, _ => false

/-- `μt.end`. -/
def muEnd : Glob := .mu .end

/-- `μt.p→q:U.t`. -/
def loop : Glob := .mu (.msg .p .q .U (.var 0))

/-- `H = μt.p→q{again:t, stop:end}`. -/
def H : Glob := .mu (.choice .p .q (.cons .again (.var 0) (.cons .stop .end .nil)))

/-- `r→p:U.H`. -/
def rH : Glob := .msg .r .p .U H

/-- `μt.p→q:U.μu.t`. -/
def outer : Glob := .mu (.msg .p .q .U (.mu (.var 1)))

/-- `G1 = μt.r→s:U.p→q{a:t, b:μu.r→s:U.p→q{a:u,b:u}}`. -/
def G1 : Glob :=
  .mu (.msg .r .s .U (.choice .p .q (.cons .a (.var 0) (.cons .b
    (.mu (.msg .r .s .U (.choice .p .q (.cons .a (.var 0) (.cons .b (.var 0) .nil))))) .nil))))

/-- `G2 = μt.r→s:U.p→q{a:t,b:t}`. -/
def G2 : Glob := .mu (.msg .r .s .U (.choice .p .q (.cons .a (.var 0) (.cons .b (.var 0) .nil))))

/-- `μt.p→q{a:r→s:U.t, b:r→s:V.t}`. -/
def uneq : Glob :=
  .mu (.choice .p .q (.cons .a (.msg .r .s .U (.var 0)) (.cons .b (.msg .r .s .V (.var 0)) .nil)))

/-- `p→q{a:r→s:U.μt.r→s:U.t, b:μt.r→s:U.t}`. -/
def unfoldEq : Glob :=
  .choice .p .q (.cons .a (.msg .r .s .U (.mu (.msg .r .s .U (.var 0))))
    (.cons .b (.mu (.msg .r .s .U (.var 0))) .nil))

/-- `p→q{a:r→s{x:end,y:end}, b:r→s{y:end,x:end}}`. -/
def order : Glob :=
  .choice .p .q (.cons .a (.choice .r .s (.cons .x .end (.cons .y .end .nil)))
    (.cons .b (.choice .r .s (.cons .y .end (.cons .x .end .nil))) .nil))

/-- `p→p:U.end`. -/
def self1 : Glob := .msg .p .p .U .end

/-- `μt.p→p:U.t`. -/
def self2 : Glob := .mu (.msg .p .p .U (.var 0))

/-- `p→q{}`. -/
def empty : Glob := .choice .p .q .nil

/-- `p→q{a:end, a:end}`. -/
def dup : Glob := .choice .p .q (.cons .a .end (.cons .a .end .nil))

/-- `E = μt.p→q{again:t, exit:r→s:U.end}`. -/
def E : Glob :=
  .mu (.choice .p .q (.cons .again (.var 0) (.cons .exit (.msg .r .s .U .end) .nil)))

/-- `p→q{idle:μt.p→q:U.t, act:r→s:U.end}`. -/
def idle : Glob :=
  .choice .p .q (.cons .idle (.mu (.msg .p .q .U (.var 0))) (.cons .act (.msg .r .s .U .end) .nil))

/-- `μt.p→s{again:t, exit:r→s:U.end}`. -/
def cost : Glob :=
  .mu (.choice .p .s (.cons .again (.var 0) (.cons .exit (.msg .r .s .U .end) .nil)))

/-- `r→p:U.p→q{a:μt.p→q:U.t, b:end}`. -/
def anchor : Glob :=
  .msg .r .p .U (.choice .p .q (.cons .a (.mu (.msg .p .q .U (.var 0))) (.cons .b .end .nil)))

/-- `μt.p→q:U.μt.r→s:V.t`, the last `t` bound by the inner binder. -/
def shadow : Glob := .mu (.msg .p .q .U (.mu (.msg .r .s .V (.var 0))))

/-- `μt.p→q:U.q→r:V.r→p:W.t`. -/
def three : Glob := .mu (.msg .p .q .U (.msg .q .r .V (.msg .r .p .W (.var 0))))

/-- `μX.q!U;X`. -/
def loopP : Loc := .mu (.send .q .U (.var 0))

/-- `μX.p?U;X`. -/
def loopQ : Loc := .mu (.recv .p .U (.var 0))

/-- `μX.q⊕{again:X, stop:end}`. -/
def hP : Loc := .mu (.select .q (.cons .again (.var 0) (.cons .stop .end .nil)))

/-- `μX.p&{again:X, stop:end}`. -/
def hQ : Loc := .mu (.branch .p (.cons .again (.var 0) (.cons .stop .end .nil)))

/-- `μX.s!U;X`. -/
def rLoop : Loc := .mu (.send .s .U (.var 0))

/-! ## A vacuous binder -/

/-- Every role projects `μt.end` to `end`. -/
example : muEnd.project? .p = some .end ∧ muEnd.project? .q = some .end ∧
    muEnd.project? .r = some .end ∧ muEnd.project? .s = some .end ∧
    muEnd.project? .o = some .end := by decide

/-! ## Loops, leaving, outer references -/

/-- The loop is well formed; `p` and `q` get the repeating send and receive. -/
example : loop.WellFormed := by decide

/-- Projections of the loop. -/
example : projEq loop .p loopP = true ∧ projEq loop .q loopQ = true ∧
    loop.project? .r = some .end ∧ loop.project? .o = some .end := by decide

/-- The branch loop with stop is well formed. -/
example : H.WellFormed := by decide

/-- In the branch loop, principals select and branch; bystanders are dormant and get `end`. -/
example : projEq H .p hP = true ∧ projEq H .q hQ = true ∧ H.project? .r = some .end ∧
    H.project? .s = some .end ∧ H.project? .o = some .end ∧ H.dormantB .r = true ∧
    H.dormantB .p = false := by decide

/-- `r` leaves before a dormant loop; `p` starts by receiving from `r`. -/
example : projEq rH .r (.send .p .U .end) = true ∧ projEq rH .p (.recv .r .U hP) = true := by
  decide

/-- The outer active binder is kept through the vacuous inner binder. -/
example : projEq outer .p loopP = true ∧ projEq outer .q loopQ = true := by decide

/-! ## Merging -/

/-- Both presentations `G1` and `G2` are well formed. -/
example : G1.WellFormed ∧ G2.WellFormed := by decide

/-- Every role's projections of the two presentations are tree-equal. -/
example : projSame G1 G2 .p = true ∧ projSame G1 G2 .q = true ∧ projSame G1 G2 .r = true ∧
    projSame G1 G2 .s = true ∧ projSame G1 G2 .o = true ∧ projEq G1 .r rLoop = true ∧
    projEq G2 .r rLoop = true := by decide

/-- Genuinely unequal bystander branches do not merge. -/
example : uneq.project? .r = none ∧ ¬ uneq.WellFormed := by decide

/-- Equal trees with unequal text merge. -/
example : (unfoldEq.project? .r).isSome = true ∧ projEq unfoldEq .r (.send .s .U rLoop) = true := by
  decide

/-- Branch order is irrelevant to merging. -/
example : (order.project? .r).isSome = true ∧ (order.project? .s).isSome = true := by decide

/-! ## Self-interaction, ill-formed input, outsiders -/

/-- A principal self-interaction has no projection onto its principal. -/
example : self1.project? .p = none ∧ self1.project? .q = some .end ∧
    self1.project? .r = some .end ∧ self1.project? .o = some .end ∧ ¬ self1.WellFormed := by
  decide

/-- Under recursion, a principal self-interaction has no projection onto its principal
either. -/
example : self2.project? .p = none ∧ self2.project? .q = some .end ∧
    self2.project? .s = some .end ∧ ¬ self2.WellFormed := by decide

/-- An empty choice is not well formed and no role projects it. -/
example : ¬ empty.WellFormed ∧ empty.project? .p = none ∧ empty.project? .q = none ∧
    empty.project? .r = none ∧ empty.project? .o = none := by decide

/-- A duplicate label is not well formed and no role projects it. -/
example : ¬ dup.WellFormed ∧ dup.project? .p = none ∧ dup.project? .q = none ∧
    dup.project? .r = none ∧ dup.project? .o = none := by decide

/-- The closedness and guardedness gate: a free variable and the unguarded `μt.t` have no
computed projection, and `μt.t` is not well formed. -/
example : (.var 0 : Glob).project? .p = none ∧ (.mu (.var 0) : Glob).project? .p = none ∧
    ¬ (.mu (.var 0) : Glob).WellFormed := by decide

/-- The outsider gets `end` on every well-formed example. -/
example : muEnd.project? .o = some .end ∧ loop.project? .o = some .end ∧
    H.project? .o = some .end ∧ rH.project? .o = some .end ∧ outer.project? .o = some .end ∧
    G1.project? .o = some .end ∧ G2.project? .o = some .end ∧
    unfoldEq.project? .o = some .end ∧ order.project? .o = some .end ∧
    shadow.project? .o = some .end ∧ three.project? .o = some .end := by decide

/-! ## Productivity and dormant anchoring -/

/-- The active silent cycle rejects `r` and `s`; the principals project. -/
example : E.project? .r = none ∧ E.project? .s = none ∧ (E.project? .p).isSome = true ∧
    (E.project? .q).isSome = true ∧ ¬ E.WellFormed ∧ E.productiveB .r = false ∧
    E.productiveB .p = true := by decide

/-- A dormant branch does not merge with an active one. -/
example : idle.project? .r = none ∧ idle.productiveB .r = true := by decide

/-- A silent cycle for `r` that can still reach an action of `r`: `r` is rejected, and `s` and
`p` project. Definition 4.1 of Honda, Yoshida and Carbone rejects `r` too; a purely coinductive
reading of the silent part would accept it with `s!U.end`. -/
example : cost.project? .r = none ∧ (cost.project? .s).isSome = true ∧
    (cost.project? .p).isSome = true ∧ cost.productiveB .r = false := by decide

/-- Dormant anchoring: `r` is dormant after its send, so it projects to `p!U.end`, and the
protocol is well formed. Definition 4.1 of Honda, Yoshida and Carbone leaves its projection
onto `r` undefined, since it projects the two branches onto `r` to `μt.t` and to `end`. -/
example : anchor.WellFormed ∧ projEq anchor .r (.send .p .U .end) = true := by decide

/-! ## Binders and a three-party loop -/

/-- The inner binder is the one the last variable refers to. -/
example : projEq shadow .p (.send .q .U .end) = true ∧
    projEq shadow .r (.mu (.send .s .V (.var 0))) = true := by decide

/-- The three-party loop is well formed. -/
example : three.WellFormed := by decide

/-- Projections of the three-party loop. -/
example : projEq three .p (.mu (.send .q .U (.recv .r .W (.var 0)))) = true ∧
    projEq three .q (.mu (.recv .p .U (.send .r .V (.var 0)))) = true ∧
    projEq three .r (.mu (.recv .q .V (.send .p .W (.var 0)))) = true := by decide

/-! ## The finite raw-branch caveat -/

/-- The finite principal projection of an empty choice is unchanged, while its
embedding is not well formed. -/
example : (GlobalType.choice Role.p Role.q .nil : GlobalType Role Pay Lab).project .p =
      some (.select .q .nil) ∧
    ¬ (GlobalType.choice Role.p Role.q .nil : GlobalType Role Pay Lab).toRec.WellFormed := by
  decide

end RecursiveProjectionTests
end Cslib.SessionTypes
