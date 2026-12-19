/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedWilson

open Finset

example (p e : ℕ) (hp : p.Prime) (ho : Odd p) (he : 1 ≤ e) :
    (∏ a ∈ (Ico 1 (2 * p ^ e)).filter (fun a => a.Coprime (2 * p ^ e)),
      (a : ZMod (2 * p ^ e))) = -1 := by
  have h : 2 ≤ 2 * p ^ e := by have := pow_pos hp.pos e; omega
  rw [ZMod.prod_reduced_residues _ h, ite_eq_left (.inr (.inr ⟨p, e, hp, ho, he, .inr rfl⟩))]

example : (∏ a ∈ (Ico (1 : ℕ) 12).filter (fun a => a.Coprime 12), (a : ZMod 12)) = 1 := by decide
