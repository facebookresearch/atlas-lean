/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NonslicingProtocolPartition
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example : ∃ c : Fin 3 → Fin 3 → Fin 5, ¬∃ p : Protocol (Fin 3) (Fin 3),
    ∀ x y u v, p.transcript x y = p.transcript u v ↔ c x y = c u v := by
  obtain ⟨c,rect,rigid⟩ := nonslicing_protocol_partition
  refine ⟨c,?_⟩; rintro ⟨p,cut⟩
  have all := rigid p (fun x y u v => (cut x y u v).mpr)
  have occurs label : ∃ x y, c x y = label := by
    obtain ⟨A,B,⟨x,hx⟩,⟨y,hy⟩,ok⟩ := rect label
    exact ⟨x,y,(ok x y).mpr ⟨hx,hy⟩⟩
  obtain ⟨x,y,h⟩ := occurs 0; obtain ⟨u,v,k⟩ := occurs 1
  have eq := (cut x y u v).mp ((all x y).trans (all u v).symm); rw [h,k] at eq; contradiction
