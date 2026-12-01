/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SessionTypes.Multiparty.RecursiveTypes

/-!
# Guarded recursive multiparty types: fixtures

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

/-- Finite global types of the examples. -/
abbrev FinGlob := GlobalType Role Pay Lab

/-- Finite local types of the examples. -/
abbrev FinLoc := LocalType Role Pay Lab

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

/-- A finite global choice with distinguishable continuations, `x` then `y`. -/
def finChoiceXY : FinGlob :=
  .choice .p .q (.cons .x .end (.cons .y (.msg .r .s .U .end) .nil))

/-- A finite local select with distinguishable continuations, `x` then `y`. -/
def finSelXY : FinLoc :=
  .select .q (.cons .x .end (.cons .y (.send .r .U .end) .nil))

/-- The same finite local select with its branches in the other order. -/
def finSelYX : FinLoc :=
  .select .q (.cons .y (.send .r .U .end) (.cons .x .end .nil))

/-- The finite local select with the two continuations exchanged. -/
def finSelWrong : FinLoc :=
  .select .q (.cons .x (.send .r .U .end) (.cons .y .end .nil))

/-! ## Own-binder guard failures and a free variable -/

/-- `mu t. t` is not guarded. -/
example : ¬ (RecGlobalType.mu (.var 0) : Glob).Guarded := by decide

/-- `mu t. mu u. t` is not guarded (a binder does not guard). -/
example : ¬ (RecGlobalType.mu (.mu (.var 1)) : Glob).Guarded := by decide

/-- `p -> q : U. mu t. t` is not guarded (a prefix outside the binder does not guard). -/
example : ¬ (RecGlobalType.msg .p .q .U (.mu (.var 0)) : Glob).Guarded := by decide

/-- A free variable is not closed. -/
example : ¬ (RecGlobalType.var 0 : Glob).Closed := by decide

/-- The local unguarded-binder examples. -/
example : ¬ (RecLocalType.mu (.var 0) : Loc).Guarded ∧
    ¬ (RecLocalType.send .q .U (.mu (.var 0)) : Loc).Guarded := by decide

/-! ## A vacuous binder -/

/-- `mu t. end` is closed, guarded, label-valid and tree-equal to `end`. -/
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

/-! ## Two presentations of one tree -/

/-- `G1` and `G2` are tree-equal. -/
example : G1.treeEqB G2 = true := by decide

/-- The two presentations are tree-equal in the symmetric direction. -/
example : G2.treeEqB G1 = true := by decide

/-! ## Branch order -/

/-- `select q {x : end, y : end}` and `select q {y : end, x : end}` are tree-equal. -/
example : (RecLocalType.select .q (.cons .x .end (.cons .y .end .nil)) : Loc).treeEqB
    (.select .q (.cons .y .end (.cons .x .end .nil))) = true := by decide

/-! ## A finite unrolling is not the loop -/

/-- Three unrollings followed by `end` are not tree-equal to the loop. -/
example : (unroll 3).treeEqB loop = false := by decide

/-- One unrolling of the loop is tree-equal to the loop. -/
example : (RecGlobalType.msg .p .q .U loop : Glob).treeEqB loop = true := by decide

/-! ## Binder resolution under shadowing -/

/-- The inner-binder reading and the outer-binder reading are different trees. -/
example : shadow.treeEqB wrongBind = false := by decide

/-! ## A deep binder chain -/

/-- `mu^41. p -> q : U. var 40` is closed and guarded. -/
example : (binders 41 (.msg .p .q .U (.var 40))).Closed ∧
    (binders 41 (.msg .p .q .U (.var 40))).Guarded := by decide

/-! ## Equi-recursion -/

/-- The loop is tree-equal to its unfolding and to one prefix before it. -/
example : loop.treeEqB loop.unfold = true ∧
    loop.treeEqB (.msg .p .q .U loop) = true := by decide

/-- The loop unfolds to one message before itself. -/
example : loop.unfold = .msg .p .q .U loop ∧ loop.hnf = .msg .p .q .U loop := by decide

/-! ## Observation discrimination -/

/-- `end` is not an empty select. -/
example : (RecLocalType.end : Loc).treeEqB (.select .q .nil) = false := by decide

/-- Send versus receive, the peer, and the payload are observed. -/
example : (RecLocalType.send .q .U .end : Loc).treeEqB (.recv .q .U .end) = false ∧
    (RecLocalType.send .q .U .end : Loc).treeEqB (.send .r .U .end) = false ∧
    (RecLocalType.send .q .U .end : Loc).treeEqB (.send .q .V .end) = false := by decide

/-- Label sets are observed (`{a}` is not `{a, b}`). -/
example : (RecLocalType.select .q (.cons .a .end .nil) : Loc).treeEqB
    (.select .q (.cons .a .end (.cons .b .end .nil))) = false := by decide

/-- Select is not branch, also for empty lists, and the peer of a head is observed. -/
example : (RecLocalType.select .q (.cons .a .end .nil) : Loc).treeEqB
      (.branch .q (.cons .a .end .nil)) = false ∧
    (RecLocalType.select .q .nil : Loc).treeEqB (.branch .q .nil) = false ∧
    (RecLocalType.select .q .nil : Loc).treeEqB (.select .r .nil) = false := by decide

/-- Branch order is irrelevant, with distinguishable continuations. -/
example : (RecLocalType.select .q (.cons .x .end (.cons .y (.send .r .U .end) .nil)) :
    Loc).treeEqB (.select .q (.cons .y (.send .r .U .end) (.cons .x .end .nil))) = true ∧
    (RecLocalType.select .q (.cons .x .end (.cons .y (.send .r .U .end) .nil)) :
    Loc).treeEqB (.select .q (.cons .x (.send .r .U .end) (.cons .y .end .nil))) = false := by
  decide

/-- Global analogs: completion, direction, payload, label sets, choice heads, order. -/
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

/-- Completion is observed, so `end` is not a stuck (unguarded) type. -/
example : (RecGlobalType.end : Glob).treeEqB (.mu (.var 0)) = false ∧
    (RecLocalType.end : Loc).treeEqB (.mu (.var 0)) = false := by decide

/-! ## Kernel-reduction controls -/

/-- The derived decidable equality reduces on both carriers. -/
example : loop ≠ unroll 3 ∧ G1 ≠ G2 ∧ shadow ≠ wrongBind ∧
    (RecLocalType.mu (.send .q .U (.var 0)) : Loc) ≠ .mu (.recv .q .U (.var 0)) := by decide

/-- Substitution lifts the value under a binder (no capture). -/
example : (RecGlobalType.mu (.msg .p .q .U (.var 1)) : Glob).substAt 0 (.var 0) =
    .mu (.msg .p .q .U (.var 1)) := by decide

/-- The binding graphs have one node per syntactic position. -/
example : G1.resolve.size = 9 ∧ G2.resolve.size = 5 ∧ loop.resolve.size = 3 ∧
    shadow.resolve.size = 5 := by decide

/-- Resolution follows the actual binder. -/
example : (shadow.resolve.head ⟨4, by decide⟩).map (RecGlobalType.Node.map Fin.val) =
      some (.msg .r .s .V 4) ∧
    (wrongBind.resolve.head ⟨4, by decide⟩).map (RecGlobalType.Node.map Fin.val) =
      some (.msg .p .q .U 2) := by
  decide

/-! ## Embeddings of the finite types and repeated labels -/

/-- The embeddings map finite constructors to the corresponding recursive constructors. -/
example : (GlobalType.msg .p .q .U .end : FinGlob).toRec = .msg .p .q .U .end ∧
    (LocalType.send .q .U .end : FinLoc).toRec = .send .q .U .end ∧
    finChoiceXY.toRec = .choice .p .q (.cons .x .end (.cons .y (.msg .r .s .U .end) .nil)) ∧
    finSelXY.toRec = .select .q (.cons .x .end (.cons .y (.send .r .U .end) .nil)) := by
  decide

/-- Label validity of an embedded finite choice, through `labelsValid_toRec_iff`. -/
example : finChoiceXY.toRec.LabelsValid ∧ finChoiceXY.LabelsWellFormed := by
  have hcheck : finChoiceXY.labelsCheck = true := by decide
  have hwf : finChoiceXY.LabelsWellFormed := (GlobalType.labelsCheck_iff finChoiceXY).1 hcheck
  exact ⟨(GlobalType.labelsValid_toRec_iff finChoiceXY).2 hwf, hwf⟩

/-- A repeated finite label is not label-valid after embedding. -/
example : ¬ (GlobalType.choice .p .q (.cons .a .end (.cons .a .end .nil)) :
    FinGlob).toRec.LabelsValid := by
  intro h
  have hcheck := (RecGlobalType.labelsCheck_iff _).2 h
  revert hcheck
  decide

/-- The finite selects in either branch order are well formed. -/
private theorem finSelXY_wellFormed : finSelXY.WellFormed := by
  show LocalType.WellFormed (.select .q (.cons .x .end (.cons .y (.send .r .U .end) .nil)) : FinLoc)
  exact .select (.cons (by decide) .end (.cons (by decide) (.send .end) .nil))

/-- The finite selects in either branch order are well formed. -/
private theorem finSelYX_wellFormed : finSelYX.WellFormed := by
  show LocalType.WellFormed (.select .q (.cons .y (.send .r .U .end) (.cons .x .end .nil)) : FinLoc)
  exact .select (.cons (by decide) (.send .end) (.cons (by decide) .end .nil))

/-- The finite select with exchanged continuations is well formed. -/
private theorem finSelWrong_wellFormed : finSelWrong.WellFormed := by
  show LocalType.WellFormed (.select .q (.cons .x (.send .r .U .end) (.cons .y .end .nil)) : FinLoc)
  exact .select (.cons (by decide) (.send .end) (.cons (by decide) .end .nil))

/-- Branch order after embedding: `treeEqB` and brace equality both accept. -/
example : finSelXY.toRec.treeEqB finSelYX.toRec = true ∧
    finSelXY.braceEq finSelYX = true ∧ finSelXY.toRec.TreeEq finSelYX.toRec := by
  refine ⟨by decide, by decide, ?_⟩
  exact (LocalType.treeEq_toRec_iff_braceEq finSelXY_wellFormed finSelYX_wellFormed).2
    (by decide)

/-- Exchanged continuations after embedding: `treeEqB`, brace equality and `TreeEq` reject. -/
example : finSelXY.toRec.treeEqB finSelWrong.toRec = false ∧
    finSelXY.braceEq finSelWrong = false ∧ ¬ finSelXY.toRec.TreeEq finSelWrong.toRec := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have hb := (LocalType.treeEq_toRec_iff_braceEq finSelXY_wellFormed
    finSelWrong_wellFormed).1 h
  rw [show finSelXY.braceEq finSelWrong = false from by decide] at hb
  cases hb

/-- Tree equality can be derived from the Boolean procedure through `treeEqB_iff`. -/
example : G1.TreeEq G2 := by
  exact (RecGlobalType.treeEqB_iff (G := G1) (G' := G2) (by decide) (by decide)
    (by decide) (by decide)).1 (by decide)

/-- On a repeated label, the raw observation sees the first entry: a second `a` branch with
a different continuation is ignored in one order and observed first in the other. -/
example : (RecGlobalType.choice .p .q
      (.cons .a .end (.cons .a (.msg .r .s .U .end) .nil)) : Glob).treeEqB
      (.choice .p .q (.cons .a .end .nil)) = true ∧
    (RecGlobalType.choice .p .q
      (.cons .a (.msg .r .s .U .end) (.cons .a .end .nil)) : Glob).treeEqB
      (.choice .p .q (.cons .a .end .nil)) = false := by
  decide

end RecursiveTypesTests
end Cslib.SessionTypes
