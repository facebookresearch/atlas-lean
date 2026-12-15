/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Host
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgram

/-!
# Hosting a bounded stack program as a bitstring machine

Tie each of a finite subprogram's exits to a terminal label. If its run contract proves a
polynomial number of steps from the input word to the desired output word, the repository's
canonical host gives an `IsPolyTime` witness. The theorem assumes the actual run proof, not
merely an output-size bound.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackProgram

open Turing Function MetaMathlibExt.TM2Program

variable {K α : Type} [DecidableEq K]

-- Install the subprogram's local instructions in a machine with one terminal exit.
def close (p : Code (fun _ : K => Bool) α) : p.Lab ⊕ Unit →
    TM2.Stmt (fun _ : K => Bool) (p.Lab ⊕ Unit) Bool
  | .inl l => p.prog Sum.inl (fun _ => .inr ()) l
  | .inr _ => .halt

/-- **Host a finite-control bit-stack program.**
Close a bounded program's finite control and list its stacks for the canonical host.

Source: Introduced here. -/
noncomputable def host [Fintype K] (p : Code (fun _ : K => Bool) α)
    (ks : List K) (hnd : ks.Nodup) (hk : ∀ k, k ∈ ks) : Host.Comp := by
  classical
  exact {
    K := K
    Γ := fun _ => Bool
    L := p.Lab ⊕ Unit
    prog := close p
    ks := ks
    ks_nodup := hnd
    mem_ks := hk }

/-- **Polynomial stack runs give canonical bitstring polynomial time.**
A polynomial bound on a verified finite-control run gives canonical bitstring polynomial
runtime. The postcondition must specify the exact output for every input word.

Source: Derived here. -/
theorem isPolyTime_of_runs [Finite K] (p : Code (fun _ : K => Bool) α)
    (ks : List K) (hnd : ks.Nodup) (hk : ∀ k, k ∈ ks) (input out : K)
    (B : Polynomial ℕ) (f : List Bool → List Bool)
    (hr : ∀ x : List Bool, p.Runs (B.eval x.length) (update (fun _ => []) input x)
      (fun _ S => S out = f x)) : MetaMathlibExt.ComplexityTheory.IsPolyTime f := by
  let : Fintype K := Fintype.ofFinite K
  apply Host.isPolyTime_reduction (c := host p ks hnd hk) (cX := input) (cO := out) (gX := id)
    (start := .inl p.start) (done := .inr ()) (Equiv.refl Bool) f B rfl
  intro x
  obtain ⟨_, S, v, run, hout⟩ := hr x _ (close p) Sum.inl (fun _ => .inr ()) (fun _ => rfl) false
  refine ⟨v, S, ?_, ?_⟩
  · change RunLe (close p) (B.eval x.length)
      ⟨some (.inl p.start), false, update (fun _ => []) input (x.map id)⟩
      ⟨some (.inr ()), v, S⟩
    rwa [List.map_id]
  · change S out = (f x).map id
    rwa [List.map_id]

end Cslib.Complexity.PolynomialEncoding.StackProgram
