/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgramHost

/-!
# Closing a stack program as a verifier on canonical bitstrings

The host separates the raw instance and witness words before calling the
component. The component's finite Boolean exit becomes the host's answer;
a failed partial computation rejects. The theorem requires an actual bounded
TM2 run on every pair of raw words.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackProgram

open Turing Function MetaMathlibExt.TM2Program
open Code

variable {K : Type} [DecidableEq K]

/-- **Close a partial test with accepting and rejecting exits.**

Source: derived here. -/
def closeTest (p : Partial (fun _ : K => Bool) Bool) : p.Lab ⊕ Bool →
    TM2.Stmt (fun _ : K => Bool) (p.Lab ⊕ Bool) Bool
  | .inl l => p.prog Sum.inl (fun a => .inr (a.getD false)) l
  | .inr _ => .halt

/-- **The actual component for the canonical verifier host.**

Source: derived here. -/
noncomputable def verifierHost [Fintype K] (p : Partial (fun _ : K => Bool) Bool)
    (ks : List K) (hnd : ks.Nodup) (hk : ∀ k, k ∈ ks) : Host.Comp := by
  classical
  exact {
    K := K
    Γ := fun _ => Bool
    L := p.Lab ⊕ Bool
    prog := closeTest p
    ks := ks
    ks_nodup := hnd
    mem_ks := hk }

/-- **An actual stack-program bound yields the canonical NP-verifier time condition.**
The input to the component consists of the raw instance and witness words on separate stacks.
The canonical host accounts for the product and list encoding on the outer input.

Source: derived here. -/
theorem isPolyTime_of_testRuns [Finite K] (p : Partial (fun _ : K => Bool) Bool)
    (ks : List K) (hnd : ks.Nodup) (hk : ∀ k, k ∈ ks) (input witness : K)
    (hd : input ≠ witness) (B : Polynomial ℕ) (f : List Bool → List Bool → Bool)
    (hr : ∀ x w : List Bool, p.Runs (B.eval (x.length + w.length))
      (update (update (fun _ => []) input x) witness w) (fun a _ => a.getD false = f x w)) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime (fun q : List Bool × List Bool => f q.1 q.2) := by
  let : Fintype K := Fintype.ofFinite K
  apply Host.isPolyTime_verifier (c := verifierHost p ks hnd hk) (cX := input) (cW := witness)
    (start := .inl p.start) (yes := .inr true) (no := .inr false) (gX := id) (gW := id)
    f B hd (by intro h; cases h) rfl rfl
  intro x w
  obtain ⟨answer, S, v, hrun, hout⟩ := hr x w _ (closeTest p) Sum.inl
    (fun a => .inr (a.getD false)) (fun _ => rfl) false
  refine ⟨v, S, ?_⟩
  have hl : Sum.inr (α := p.Lab) (answer.getD false) =
      (if f x w then Sum.inr true else Sum.inr false) := by
    rw [hout]
    cases f x w <;> rfl
  rw [hl] at hrun
  change RunLe (closeTest p) (B.eval (x.length + w.length))
    ⟨some (.inl p.start), false,
      update (update (fun _ => []) input (x.map id)) witness (w.map id)⟩
    ⟨some (if f x w then .inr true else .inr false), v, S⟩
  simpa only [List.map_id] using hrun

end Cslib.Complexity.PolynomialEncoding.StackProgram
