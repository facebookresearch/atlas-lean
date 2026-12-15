/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostDecoder
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostPrepareWithNames
public import CSLibExt.Computability.Complexity.Karp.Sat3Then

/-!
# Dispatching marked 3SAT input to the graph emitter

On a width-checked input, pop the success marker and run the preparation and name-table
machine. The next stage receives the exact prepared formula and both tables. On the width
rejection branch the output remains empty. Malformed source bitstrings are handled by the
verified tokenizer before this program is run.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp Cslib.Complexity.Karp.SatTokenWords Cslib.Complexity.SatVerifier
open Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open ClausePreparation StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The tables passed to graph generation, obtained from the exactly initialized formula store. -/
def graphInputStore (l : Fin 17 ↪ K) (φ : CNF) : Store K :=
  setTwo (update (fun _ => []) (l 15) (bitEncode (prepareFormula φ)))
    (l 11) (l 12) (bitEncode (formulaNameList (prepareFormula φ)))
      (bitEncode (occurringVars (prepareFormula φ)))

/-- Dispatch to graph generation only on the marked branch. -/
noncomputable def fromMarked (l : Fin 17 ↪ K) (graph : Program K Unit) : Program K Unit :=
  bind (pop (l 0)) fun tag =>
    if tag = some true then bind (prepareWithNames l) (fun _ => graph) else pure ()

/-- Run the marker dispatch and preparation on an actual width-emitter output. `B` is the
remaining bound for the graph generation itself, not a hypothesis about the initial machine. -/
theorem fromMarked_run (l : Fin 17 ↪ K) (out : K) (graph : Program K Unit)
    (g : CNF → List Bool) (B : ℕ → ℕ)
    (hGraph : ∀ φ : CNF, is3 φ = true → ∃ T,
      Works graph (B (toks φ).length) (graphInputStore l φ) (some ((), T)) ∧ T out = g φ)
    (φ : CNF) :
    (fromMarked l graph).Runs
      (1 + prepareWithNamesBound (12 * (toks φ).length) (1200 * (12 * (toks φ).length)) +
        B (toks φ).length) (update (fun _ => []) (l 0) (widthOut φ))
      (fun _ S => S out = if is3 φ then g φ else []) := by
  let n := (toks φ).length
  let N := 12 * n
  let W : Store K := update (fun _ => []) (l 0) (widthOut φ)
  let next (tag : Option Bool) : Program K Unit :=
    if tag = some true then bind (prepareWithNames l) (fun _ => graph) else pure ()
  have hW : W (l 0) = widthOut φ := update_self _ _ _
  have hPop := pop_run (l 0) W
  rw [hW] at hPop
  have hOut {S T : Store K} {C : ℕ} (h : Works (fromMarked l graph) C S (some ((), T))) :
      (fromMarked l graph).Runs C S (fun _ U => U = T) := by
    refine h.weaken le_rfl (fun tag U hu => ?_)
    cases tag with
    | none => cases hu
    | some tag => exact congrArg Prod.snd (Option.some.inj hu)
  by_cases hw : is3 φ = true
  · rw [widthOut, ite_eq_left hw] at hPop
    let S : Store K := update (fun _ => []) (l 0) (bitEncode φ)
    have hRead : Works (pop (l 0)) 1 W (some (some true, S)) := by
      simpa only [List.head?_cons, List.tail_cons, S, W, update_idem] using hPop
    have hs : S (l 0) = bitEncode φ := update_self _ _ _
    have hne {i : Fin 17} (h : i ≠ 0) : l i ≠ l 0 := fun e => h (l.injective e)
    have hf (i : Fin 17) (hi : i ≠ 0) : S (l i) = [] := update_of_ne (hne hi) _ _
    have hPrep := prepareWithNames_run l S φ N hs (hs ▸ framed_length_le φ) (width_of_is3 hw) hf
    have hS : update S (l 0) [] = (fun _ => []) := by
      dsimp only [S]
      rw [update_idem]
      exact update_eq_self _ _
    have hPrepOut : Works (prepareWithNames l) (prepareWithNamesBound N (1200 * N)) S
        (some ((), graphInputStore l φ)) := by
      simpa only [setTwo, graphInputStore, hS] using hPrep
    obtain ⟨T, ht, hout⟩ := hGraph φ hw
    have hNext : Works (next (some true)) (prepareWithNamesBound N (1200 * N) + B n) S
        (some ((), T)) := bind_some (q := fun _ => graph) hPrepOut ht
    have h := hOut (bind_some (q := next) hRead hNext)
    refine h.weaken (le_of_eq (Nat.add_assoc 1 _ _).symm) (fun _ U hu => ?_)
    rw [hu, hout, ite_eq_left hw]
  · rw [widthOut, ite_eq_right hw] at hPop
    have hInit : W = (fun _ => []) := by
      have h : widthOut φ = [] := ite_eq_right hw
      dsimp only [W]
      rw [h]
      exact update_eq_self _ _
    have hRead : Works (pop (l 0)) 1 W (some (none, W)) := by
      simpa only [List.head?_nil, List.tail_nil, hInit, update_eq_self] using hPop
    have hNext : Works (next none) 1 W (some ((), W)) := pure_run () W
    have h := hOut (bind_some (q := next) hRead hNext)
    refine h.weaken ?_ (fun _ U hu => by rw [hu, hInit, ite_eq_right hw])
    change 2 ≤ 1 + prepareWithNamesBound N (1200 * N) + B n
    dsimp only [prepareWithNamesBound]
    omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
