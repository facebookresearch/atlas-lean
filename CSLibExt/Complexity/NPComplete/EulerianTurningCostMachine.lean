/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Host
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
public import MathlibExt.Computability.Complexity

/-!
# A callable binary counter for the turning-cost encoder

The graph encoder numbers only vertices and edges that it emits. This finite-control routine
increments a little-endian counter and restores the scratch stack. Its runtime is bounded in
terms of the length of the counter word, not its numeric value. The public reduction host
connects the standalone routine to the canonical bitstring encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Turing Function Computability
open MetaMathlibExt.TM2Program
open Cslib.Complexity.ClosestBinarySucc

/-- The two active labels of the increment routine are the carry loop (`false`) and the scratch
restoration loop (`true`). The `Unit` branch is the external exit. -/
def binaryCounterProgram {K : Type} (a tmp : K) :
    Bool ⊕ Unit → TM2.Stmt (fun _ : K => Bool) (Bool ⊕ Unit) Bool
  | .inl false => carry a tmp (.inl false) (.inl true)
  | .inl true => moveB tmp a some id (.inl true) (.inr ())
  | .inr _ => .halt

/-- Running the binary counter from its entry label changes only the counter stack and restores
the empty scratch, within twice the bit length plus two steps. -/
theorem binaryCounterProgram_run {K : Type} [DecidableEq K] {a tmp : K} (hne : a ≠ tmp)
    (S : K → List Bool) (v : Bool) (h : S tmp = []) :
    ∃ v', RunLe (binaryCounterProgram a tmp) (2 * (S a).length + 2)
      ⟨some (.inl false), v, S⟩ ⟨some (.inr ()), v', update S a (incBits (S a))⟩ :=
  run_bits (M := binaryCounterProgram a tmp) (self := .inl false) (back := .inl true)
    (next := .inr ()) rfl rfl hne S v h

private def counterComponent : Cslib.Complexity.Host.Comp where
  K := Bool
  Γ := fun _ => Bool
  L := Bool ⊕ Unit
  prog := binaryCounterProgram false true
  ks := [false, true]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

/-- Binary-word successor is computable in canonical polynomial time. This is independent of
canonicality of the word; on an encoded natural number it is the usual successor. -/
theorem isPolyTime_incBits : MetaMathlibExt.ComplexityTheory.IsPolyTime incBits := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := counterComponent)
    (cX := false) (cO := false) (gX := id) (start := .inl false) (done := .inr ())
    (Equiv.refl Bool) incBits (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) rfl
  intro x
  let S : Bool → List Bool := update (fun _ => []) false x
  have htmp : S true = [] := rfl
  have hx : S false = x := rfl
  obtain ⟨v, hv⟩ := binaryCounterProgram_run (a := false) (tmp := true) (by decide) S false htmp
  refine ⟨v, update S false (incBits (S false)), ?_, ?_⟩
  · change RunLe (binaryCounterProgram false true)
      ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval x.length)
      ⟨some (.inl false), false, update (fun _ : Bool => []) false (x.map id)⟩
      ⟨some (.inr ()), v, update S false (incBits (S false))⟩
    simpa only [List.map_id, S, update_self, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] using hv
  · change (update S false (incBits (S false))) false = (incBits x).map id
    rw [update_self, hx, List.map_id]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
