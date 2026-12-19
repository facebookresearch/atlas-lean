/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlockTripleSwapObstruction
import Mathlib.Tactic

open InformationTheory Set

-- Four left labels versus three right labels do not suffice when one block is right-heavy.
example : let L:=fun i : Bool => if i then 1 else 3; let R:=fun i : Bool=>if i then 2 else 1
    let good:=fun (n : Bool → ℕ) (p : (i : Bool) → Fin (n i) → ℝ) =>
      (∀ i j,0<p i j) ∧ ∑ i,∑ j,p i j=1
    let t:=fun a b : ℝ=>a*b*(a+b)
    ∃ p q,good L p ∧ good R q ∧ ∀ i j k,
      t (1/3*p i j) ((1-1/3)*q i k)=t ((1-1/3)*p i j) (1/3*q i k) := by
  intro L R good t
  exact (block_triple_swap_obstruction L R (by decide) (by decide) (1/3)
    (by constructor <;> norm_num) (by norm_num)).1.mpr ⟨true,by decide⟩
