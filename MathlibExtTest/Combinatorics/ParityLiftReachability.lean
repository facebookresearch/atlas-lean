/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ParityLiftReachability
import Mathlib.Tactic

/-! # Reachability in parity-labelled graph lifts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.1–2.4.2, Computational Problem 2.40 and Definition 2.48, pp. 32–35. Vadhan poses graph reachability and describes walks on directed multigraphs. The two-sheet lift, closed-walk obstruction and potential criterion are derived here. -/

open MathlibExt.Combinatorics.ParityLiftReachability
namespace ParityLiftReachabilityTest
-- On two vertices label every edge by its change of vertex value. The base is connected,
-- but crossing and coming back cannot reach the other sheet above the starting vertex.
private def f (b : Bool) : ZMod 2 := if b then 1 else 0
private def E (a b : Bool) (k : ZMod 2) := k = f b-f a
example : ¬Walk E false false 1 := by
  intro w; have h := invariant f (fun _ _ _ h ↦ h) w; simp at h
-- A single vertex with a flipping loop has the opposite outcome: both sheets communicate.
example : ∀ a b : Unit, ∀ k : ZMod 2, Walk (fun _ _ : Unit ↦ fun k : ZMod 2 ↦ k=1) a b k := by
  apply (connected _ (fun _ _ _ e ↦ e) () (fun x ↦ ⟨0,by cases x; exact Walk.stay ()⟩)).mpr
  simpa using Walk.step (Walk.stay ()) (show (1:ZMod 2)=1 from rfl)
end ParityLiftReachabilityTest
