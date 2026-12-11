/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourSymbolPrefixRegret
import Mathlib.Tactic

open InformationTheory Finset

-- If a randomized code meets the uniform oracle length exactly, then against
-- the 5/8 spike it must pay at least the nonzero two-model minimax regret 3/20.
example (n : ℕ) (w : Fin n → ℝ) (l : Fin n → Fin 4 → ℕ) (e : Fin n → Equiv.Perm (Fin 4))
    (wn : ∀ j, 0 ≤ w j) (ws : ∑ j, w j = 1) (ok : ∀ j, Monotone (l j) ∧
      (∑ i, 1/(2:ℝ)^(l j i)) ≤ 1) :
    let U := fun _ : Fin 4 => (1/4:ℝ)
    let P := fun i : Fin 4 => if i=0 then (1-3*(1/8):ℝ) else 1/8
    let L := fun (p : Fin 4 → ℝ) j => ∑ i, p (e j i)*(l j i:ℝ)
    (∑ j, w j*(L U j-2)) = 0 → 3/20 ≤ ∑ j, w j*(L P j-(1+5*(1/8))) := by
  intro U P L zero
  have h := (four_symbol_minimax_prefix_regret (1/8) (by norm_num) (by norm_num)).2.2
  have lower := h.2 ⟨n,w,l,e,wn,ws,ok,rfl⟩
  change (1-5*(1/8:ℝ))/(1+4*(1-5*(1/8))) ≤
    max (∑ j,w j*(L U j-2)) (∑ j,w j*(L P j-(1+5*(1/8)))) at lower
  rw [zero,le_max_iff] at lower
  rcases lower with bad|good
  · norm_num at bad
  · convert good using 1; norm_num
