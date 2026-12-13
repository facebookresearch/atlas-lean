/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdjacentArcTripleOmission
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Rotate actual five-site arcs in each positive length catalogue.
-- The exceptional middle triple on this odd circle is self-reflected.
example :
    let wt := fun (s : Bool) (k : ℕ) => 1+(if k=(if s then 0 else 5) then 2 else 0)+
      (if k=(if s then 3 else 2) then 5 else 0)+(if k=(if s then 3 else 2) then 5 else 0)
    let hits := fun (s : Bool) (r : ℕ) (tr : Bool) => ∑ k : Fin 6,∑ a : Fin 5,
      let live := fun i : ℕ => (i+a.val)%5<5-k.val
      if live 0 ∧ (if tr then live 1 ∧ live (r+1) else live r) then wt s k.val else 0
    (∀ r : Fin 5,hits true r.val false=hits false r.val false) ∧
      hits true 1 true=hits false 1 true ∧ hits true 2 true≠hits false 2 true ∧
      hits true 3 true=hits false 3 true := by
  intro wt hits; refine ⟨?_,by decide⟩; intro r; fin_cases r <;> decide
