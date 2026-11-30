/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SessionTypes.Multiparty.RecursiveTypes

/-!
# Guarded recursive multiparty types: statement-stage fixtures

Kernel `decide` fixtures over five roles, three payload sorts and four labels: own-binder
guard failures, closedness, label-valid and repeating types, regular-tree equality of
different presentations (the two presentations `G1` and `G2` of one tree), the distinction
of a finite unrolling from the loop it approximates, binder resolution under shadowing,
observation discrimination, deep binder chains, and kernel-reduction controls for the
derived decidable equality, the binding graphs and substitution under binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SessionTypes
namespace RecursiveTypesTests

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
  | x : Lab
  | y : Lab
deriving DecidableEq

/-- Global types of the examples. -/
abbrev Glob := RecGlobalType Role Pay Lab

/-- Local types of the examples. -/
abbrev Loc := RecLocalType Role Pay Lab

/-- `mu t. p -> q : U. t`. -/
def loop : Glob := .mu (.msg .p .q .U (.var 0))

/-- `k` messages `p -> q : U` ending in `end`. -/
def unroll : Nat → Glob
  | 0 => .end
  | k + 1 => .msg .p .q .U (unroll k)

/-- `k` binders around a type. -/
def binders : Nat → Glob → Glob
  | 0, G => G
  | k + 1, G => .mu (binders k G)

/-- `G1 = mu t. r -> s : U. p -> q {a : t, b : mu u. r -> s : U. p -> q {a : u, b : u}}`. -/
def G1 : Glob :=
  .mu (.msg .r .s .U (.choice .p .q (.cons .a (.var 0) (.cons .b
    (.mu (.msg .r .s .U (.choice .p .q (.cons .a (.var 0) (.cons .b (.var 0) .nil))))) .nil))))

/-- `G2 = mu t. r -> s : U. p -> q {a : t, b : t}`. -/
def G2 : Glob :=
  .mu (.msg .r .s .U (.choice .p .q (.cons .a (.var 0) (.cons .b (.var 0) .nil))))

/-- `mu t. p -> q : U. mu t. r -> s : V. t`, where the last `t` is the inner binder. -/
def shadow : Glob := .mu (.msg .p .q .U (.mu (.msg .r .s .V (.var 0))))

/-- The same text read with the last `t` bound by the outer binder. -/
def wrongBind : Glob := .mu (.msg .p .q .U (.mu (.msg .r .s .V (.var 1))))

/-! ## T1-T4: own-binder guard failures and a free variable -/

/-- T1: `mu t. t` is not guarded. -/
example : ¬ (RecGlobalType.mu (.var 0) : Glob).Guarded := by decide

/-- T2: `mu t. mu u. t` is not guarded (a binder does not guard). -/
example : ¬ (RecGlobalType.mu (.mu (.var 1)) : Glob).Guarded := by decide

/-- T3: `p -> q : U. mu t. t` is not guarded (a prefix outside the binder does not guard). -/
example : ¬ (RecGlobalType.msg .p .q .U (.mu (.var 0)) : Glob).Guarded := by decide

/-- T4: a free variable is not closed. -/
example : ¬ (RecGlobalType.var 0 : Glob).Closed := by decide

/-- Local analog of T1 and T3. -/
example : ¬ (RecLocalType.mu (.var 0) : Loc).Guarded ∧
    ¬ (RecLocalType.send .q .U (.mu (.var 0)) : Loc).Guarded := by decide

/-! ## T5a: a vacuous binder -/

/-- T5a: `mu t. end` is closed, guarded, label-valid and tree-equal to `end`. -/
example : (RecGlobalType.mu .end : Glob).Closed ∧ (RecGlobalType.mu .end : Glob).Guarded ∧
    (RecGlobalType.mu .end : Glob).labelsCheck = true ∧
    (RecGlobalType.mu .end : Glob).treeEqB .end = true := by decide

/-- The loop and both presentations are closed, guarded and label-valid. -/
example : loop.Closed ∧ loop.Guarded ∧ G1.Closed ∧ G1.Guarded ∧ G2.Closed ∧ G2.Guarded ∧
    G1.labelsCheck = true ∧ G2.labelsCheck = true ∧ shadow.Guarded ∧ wrongBind.Guarded := by
  decide

/-- Label validity rejects empty and duplicate-label choices. -/
example : (RecGlobalType.choice .p .q .nil : Glob).labelsCheck = false ∧
    (RecGlobalType.choice .p .q (.cons .a .end (.cons .a .end .nil)) : Glob).labelsCheck =
      false := by
  decide

/-! ## T10a: two presentations of one tree -/

/-- T10a: `G1` and `G2` are tree-equal. -/
example : G1.treeEqB G2 = true := by decide

/-- T10a, symmetric. -/
example : G2.treeEqB G1 = true := by decide

/-! ## T13a: branch order -/

/-- T13a: `select q {x : end, y : end}` and `select q {y : end, x : end}` are tree-equal. -/
example : (RecLocalType.select .q (.cons .x .end (.cons .y .end .nil)) : Loc).treeEqB
    (.select .q (.cons .y .end (.cons .x .end .nil))) = true := by decide

/-! ## T20a: a finite unrolling is not the loop -/

/-- T20a: three unrollings followed by `end` are not tree-equal to the loop. -/
example : (unroll 3).treeEqB loop = false := by decide

/-- One unrolling of the loop is tree-equal to the loop. -/
example : (RecGlobalType.msg .p .q .U loop : Glob).treeEqB loop = true := by decide

/-! ## T21a: binder resolution under shadowing -/

/-- T21a: the inner-binder reading and the outer-binder reading are different trees. -/
example : shadow.treeEqB wrongBind = false := by decide

/-! ## T23: a deep binder chain -/

/-- T23: `mu^41. p -> q : U. var 40` is closed and guarded. -/
example : (binders 41 (.msg .p .q .U (.var 40))).Closed ∧
    (binders 41 (.msg .p .q .U (.var 40))).Guarded := by decide

/-! ## T24a: equi-recursion -/

/-- T24a: the loop is tree-equal to its unfolding and to one prefix before it. -/
example : loop.treeEqB loop.unfold = true ∧
    loop.treeEqB (.msg .p .q .U loop) = true := by decide

/-- The loop unfolds to one message before itself. -/
example : loop.unfold = .msg .p .q .U loop ∧ loop.hnf = .msg .p .q .U loop := by decide

/-! ## T29: observation discrimination -/

/-- T29a: `end` is not an empty select. -/
example : (RecLocalType.end : Loc).treeEqB (.select .q .nil) = false := by decide

/-- T29b-d: send versus receive, the peer, and the payload are observed. -/
example : (RecLocalType.send .q .U .end : Loc).treeEqB (.recv .q .U .end) = false ∧
    (RecLocalType.send .q .U .end : Loc).treeEqB (.send .r .U .end) = false ∧
    (RecLocalType.send .q .U .end : Loc).treeEqB (.send .q .V .end) = false := by decide

/-- T29e: label sets are observed (`{a}` is not `{a, b}`). -/
example : (RecLocalType.select .q (.cons .a .end .nil) : Loc).treeEqB
    (.select .q (.cons .a .end (.cons .b .end .nil))) = false := by decide

/-- T29f: select is not branch, also for empty lists, and the peer of a head is observed. -/
example : (RecLocalType.select .q (.cons .a .end .nil) : Loc).treeEqB
      (.branch .q (.cons .a .end .nil)) = false ∧
    (RecLocalType.select .q .nil : Loc).treeEqB (.branch .q .nil) = false ∧
    (RecLocalType.select .q .nil : Loc).treeEqB (.select .r .nil) = false := by decide

/-- T29g: branch order is irrelevant, with distinguishable continuations. -/
example : (RecLocalType.select .q (.cons .x .end (.cons .y (.send .r .U .end) .nil)) :
    Loc).treeEqB (.select .q (.cons .y (.send .r .U .end) (.cons .x .end .nil))) = true ∧
    (RecLocalType.select .q (.cons .x .end (.cons .y (.send .r .U .end) .nil)) :
    Loc).treeEqB (.select .q (.cons .x (.send .r .U .end) (.cons .y .end .nil))) = false := by
  decide

/-- T29, global analogs: completion, direction, payload, label sets, choice heads, order. -/
example : (RecGlobalType.end : Glob).treeEqB (.choice .p .q .nil) = false ∧
    (RecGlobalType.msg .p .q .U .end : Glob).treeEqB (.msg .q .p .U .end) = false ∧
    (RecGlobalType.msg .p .q .U .end : Glob).treeEqB (.msg .p .q .V .end) = false ∧
    (RecGlobalType.choice .p .q (.cons .a .end .nil) : Glob).treeEqB
      (.choice .p .q (.cons .a .end (.cons .b .end .nil))) = false ∧
    (RecGlobalType.choice .p .q .nil : Glob).treeEqB (.choice .q .p .nil) = false ∧
    (RecGlobalType.choice .p .q (.cons .a .end (.cons .b (.msg .r .s .U .end) .nil)) :
      Glob).treeEqB (.choice .p .q (.cons .b (.msg .r .s .U .end) (.cons .a .end .nil))) =
      true := by
  decide

/-- T29h: completion is observed, so `end` is not a stuck (unguarded) type. -/
example : (RecGlobalType.end : Glob).treeEqB (.mu (.var 0)) = false ∧
    (RecLocalType.end : Loc).treeEqB (.mu (.var 0)) = false := by decide

/-! ## T30: kernel-reduction controls -/

/-- T30: the derived decidable equality reduces on both carriers. -/
example : loop ≠ unroll 3 ∧ G1 ≠ G2 ∧ shadow ≠ wrongBind ∧
    (RecLocalType.mu (.send .q .U (.var 0)) : Loc) ≠ .mu (.recv .q .U (.var 0)) := by decide

/-- T30: substitution lifts the value under a binder (no capture). -/
example : (RecGlobalType.mu (.msg .p .q .U (.var 1)) : Glob).substAt 0 (.var 0) =
    .mu (.msg .p .q .U (.var 1)) := by decide

/-- T30: the binding graphs have one node per syntactic position. -/
example : G1.resolve.size = 9 ∧ G2.resolve.size = 5 ∧ loop.resolve.size = 3 ∧
    shadow.resolve.size = 5 := by decide

/-- T30: resolution follows the actual binder. -/
example : (shadow.resolve.head ⟨4, by decide⟩).map (RecGlobalType.Node.map Fin.val) =
      some (.msg .r .s .V 4) ∧
    (wrongBind.resolve.head ⟨4, by decide⟩).map (RecGlobalType.Node.map Fin.val) =
      some (.msg .p .q .U 2) := by
  decide

end RecursiveTypesTests
end Cslib.SessionTypes
