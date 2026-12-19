/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ResilientParityMonomialWitness
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

-- Singleton data set `U = {2}` in `Fin 3`: the representation is unique, the data monomial has
-- coefficient one and nothing of degree above one survives.
example : ∃! c : Finset (Fin 3) → ZMod 2, ∀ x : Finset (Fin 3), (∑ T ∈ x.powerset, c T) =
    (if {2} ⊆ x then 1 else 0) + ∑ i ∈ ({0, 1} : Finset (Fin 3)), if i ∈ x then 1 else 0 := by
  have hU : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by decide
  have := (resilient_parity_monomial_witness ({0, 1} : Finset (Fin 3)) (by decide)).1
  simpa only [hU] using this

example (c : Finset (Fin 3) → ZMod 2) (hc : ∀ x : Finset (Fin 3), (∑ T ∈ x.powerset, c T) =
    (if {2} ⊆ x then 1 else 0) + ∑ i ∈ ({0, 1} : Finset (Fin 3)), if i ∈ x then 1 else 0) :
    c {2} = 1 ∧ ∀ T, 1 < T.card → c T = 0 := by
  have hU : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by decide
  have := (resilient_parity_monomial_witness ({0, 1} : Finset (Fin 3)) (by decide)).2.1 c
  simp only [hU, card_singleton] at this
  exact this hc

-- Mask set `{0, 1, 2}` and data set `{3, 4}` in `Fin 5`: fixing the two coordinates `0` and `3`
-- (a mask bit and a data bit) to the values `0` and `1` leaves equally many zeros and ones.
example :
    (univ.filter (fun x : Finset (Fin 5) => x ∩ {0, 3} = {3} ∧
      (if {3, 4} ⊆ x then 1 else 0 : ZMod 2) +
        (∑ i ∈ ({0, 1, 2} : Finset (Fin 5)), if i ∈ x then 1 else 0) = 0)).card =
    (univ.filter (fun x : Finset (Fin 5) => x ∩ {0, 3} = {3} ∧
      (if {3, 4} ⊆ x then 1 else 0 : ZMod 2) +
        (∑ i ∈ ({0, 1, 2} : Finset (Fin 5)), if i ∈ x then 1 else 0) = 1)).card := by
  have hU : ({0, 1, 2} : Finset (Fin 5))ᶜ = {3, 4} := by decide
  have := (resilient_parity_monomial_witness ({0, 1, 2} : Finset (Fin 5)) (by decide)).2.2
    {0, 3} {3} (by decide)
  simpa only [hU] using this
