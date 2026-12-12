/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biochemistry.ConvenienceRateLaw
public import Mathlib.Tactic.Ring

open WantedExt.Biology.ConvenienceRateLawWanted

#check @activationFactor
#check @convenience_rate_law

-- The docstring's special case: one substrate and one product with unit stoichiometry and no
-- modifiers give the reversible Michaelis–Menten expression.
example (a Ka b Kb : Fin 1 → ℝ) (E kPlus kMinus : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hE : 0 ≤ E)
    (hkPlus : 0 < kPlus) (hkMinus : 0 < kMinus)
    (hKa : ∀ i, 0 < Ka i) (hKb : ∀ j, 0 < Kb j) :
    (convenience_rate_law 1 1 0 0 (fun _ => 1) (fun _ => 1) a Ka b Kb E kPlus kMinus
      Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ => one_pos) (fun _ => one_pos)
      ha hb hE hkPlus hkMinus hKa hKb (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0)).1 =
    E * (kPlus * (a 0 / Ka 0) - kMinus * (b 0 / Kb 0)) / (1 + a 0 / Ka 0 + b 0 / Kb 0) := by
  refine (convenience_rate_law 1 1 0 0 (fun _ => 1) (fun _ => 1) a Ka b Kb E kPlus kMinus
      Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ => one_pos) (fun _ => one_pos)
      ha hb hE hkPlus hkMinus hKa hKb (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0)).2.trans ?_
  simp [Finset.sum_range_succ]
  ring

-- The two forms of the activator prefactor.
example (d K : ℝ) : activationFactor false d K = d / (K + d) := rfl
example (d K : ℝ) : activationFactor true d K = 1 + d / K := rfl
