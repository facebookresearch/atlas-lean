/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSizeTrial
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSizeKRoot

@[expose] public section

/-! # Using the concrete root constructor in one lazy size trial -/

namespace Cslib.Complexity.ClosestSizeTrial

open Turing Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open PermutationConsensus.ClosestSearch

set_option autoImplicit false

/- The canonical shared context fields recovered for the mathematical root contract. -/
structure SharedFields where
  /- Canonical target family word. -/
  target : List Bool
  /- Real degree. -/
  degree : ℕ
  /- Search radius. -/
  radius : ℕ

/- A mathematical projection used in the specification, not during machine execution. -/
def sharedFields (bits : List Bool) : Option SharedFields := do
  let (target, rest) ← undelimit bits
  let (degree, rest) ← undelimit rest
  let (_, rest) ← undelimit rest
  let (radius, _) ← undelimit rest
  pure ⟨target, decodeNat degree, radius.length⟩

/- Exact projection on the intended context wire. -/
theorem sharedFields_exact (target : List Bool) (n rad : ℕ) :
    sharedFields (ClosestSizeKRoot.sharedContext target n rad) = some ⟨target, n, rad⟩ := by
  have h : undelimit (delimit (List.replicate rad true)) = some (List.replicate rad true, []) :=
    by simpa only [List.append_nil] using undelimit_delimit (List.replicate rad true) []
  simp [sharedFields, ClosestSizeKRoot.sharedContext, List.append_assoc, h]

/- The opaque leaf context derived by the concrete root maker. -/
def concreteCtx (bits : List Bool) (k : ℕ) : List Bool :=
  ((sharedFields bits).map fun f =>
    ClosestSizeKRoot.leafContext f.target f.degree k f.radius).getD []

/- Charged root-builder time for the concrete context. -/
def concreteCost (bits : List Bool) (k : ℕ) : ℕ :=
  ((sharedFields bits).map fun f => ClosestSizeKRoot.clock f.target f.degree k f.radius).getD 0

/- On the root, all slots are the marker `k`, in exactly `k` positions. -/
theorem packed_root (k : ℕ) : packedSlots (rootNode k).2 = List.replicate k k := by
  apply List.ext_getElem
  · simp [packedSlots, rootNode]
  · intro i hi hj
    simp [packedSlots, rootNode]

/- The sibling's exact singleton frame is definitionally the enumerator's root format,
up to the encoding theorem for the all-unassigned initial row. -/
theorem concrete_root_eq (target : List Bool) (n k rad : ℕ) :
    ClosestSizeKRoot.root target n k rad =
      rootWord (ClosestSizeKRoot.leafContext target n k rad) k := by
  simp [ClosestSizeKRoot.root, ClosestSizeKRoot.body, rootWord, ClosestLazyEnum.wire,
    ClosestLazyEnum.context, List.append_assoc, cnt, packed_root]
  rfl

private theorem concrete_input (ctx : List Bool) (k : ℕ) (o : List Bool) :
    ClosestSizeKRoot.initial ctx k o =
      update (inputs ClosestSizeKRoot.sharedStack ClosestSizeKRoot.binaryStack
        ClosestSizeKRoot.unaryStack ctx k) ClosestSizeKRoot.outputStack o := by
  funext j
  cases j with
  | wire j => cases j <;> rfl
  | _ => rfl

/- The concrete checked root machine, with its output borrowed as the enumeration pending tape. -/
def concretePrep : RootPrep ClosestSizeKRoot.K ClosestSizeKRoot.Lab where
  context := ClosestSizeKRoot.sharedStack
  binary := ClosestSizeKRoot.binaryStack
  unary := ClosestSizeKRoot.unaryStack
  root := ClosestSizeKRoot.outputStack
  cb := by decide
  cu := by decide
  bu := by decide
  rc := by decide
  rb := by decide
  ru := by decide
  entry := ClosestSizeKRoot.start
  exit := .done
  initial := false
  prog := ClosestSizeKRoot.prog
  halt_exit := rfl
  domain bits _ := ∃ target n rad, bits = ClosestSizeKRoot.sharedContext target n rad
  leafCtx := concreteCtx
  cost := concreteCost
  runs bits k h := by
    obtain ⟨target, n, rad, rfl⟩ := h
    obtain ⟨v, hr⟩ := ClosestSizeKRoot.run target n k rad [] false
    have hi : update (inputs ClosestSizeKRoot.sharedStack ClosestSizeKRoot.binaryStack
        ClosestSizeKRoot.unaryStack (ClosestSizeKRoot.sharedContext target n rad) k)
        ClosestSizeKRoot.outputStack [] =
      inputs ClosestSizeKRoot.sharedStack ClosestSizeKRoot.binaryStack ClosestSizeKRoot.unaryStack
        (ClosestSizeKRoot.sharedContext target n rad) k := by
      exact update_eq_self _ _
    refine ⟨v, ?_⟩
    simpa only [concreteCost, concreteCtx, sharedFields_exact, Option.map_some, Option.getD_some,
      List.append_nil, concrete_input, hi, concrete_root_eq] using hr

variable {I B : Type} [DecidableEq I] [DecidableEq B] [Fintype I] [Fintype B]
  (P : ClosestLazyEnum.CompleteLeaf I B)

/- One concrete-root trial with a timed complete-leaf plug-in. -/
theorem concrete_run (target : List Bool) (n k rad U : ℕ) (leaf : Partial k k → Bool)
    (spec : ClosestLazyEnum.Correct P k (ClosestSizeKRoot.leafContext target n k rad) leaf U) :
    let T := trial concretePrep P
    let ctx := ClosestSizeKRoot.sharedContext target n rad
    let answer := enumSearch leaf k (rootNode k).2
    RunLe T.prog
      (ClosestSizeKRoot.clock target n k rad +
        dfsTime P (ClosestSizeKRoot.leafContext target n k rad) k U + 3)
      ⟨some T.entry, T.initial, T.input ctx k⟩
      ⟨some (T.exit answer), false, T.input ctx k⟩ := by
  let ctx := ClosestSizeKRoot.sharedContext target n rad
  have he : concretePrep.leafCtx ctx k = ClosestSizeKRoot.leafContext target n k rad := by
    simp [concretePrep, concreteCtx, ctx, sharedFields_exact]
  have hc : concretePrep.cost ctx k = ClosestSizeKRoot.clock target n k rad := by
    simp [concretePrep, concreteCost, ctx, sharedFields_exact]
  have h := run concretePrep P ctx k U ⟨target, n, rad, rfl⟩ leaf (he.symm ▸ spec)
  simpa only [he, hc] using h

end Cslib.Complexity.ClosestSizeTrial
