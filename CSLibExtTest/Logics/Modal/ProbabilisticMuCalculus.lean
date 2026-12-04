/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Modal.ProbabilisticMuCalculus

namespace Cslib.Modal.ProbabilisticMuCalculus

open scoped ENNReal

variable {State Label : Type*} [Countable Label] (M : PLTS State Label) (ρ : ℕ → State → Degree)

-- A dead end gives opposite values to box and diamond, even for the same formula.
example (s : State) (a : Label) (h : M.transitions a s = ∅) (f : Formula Label) :
    denote M (.diamond a f) ρ s = ⊥ ∧ denote M (.box a f) ρ s = ⊤ := by
  change (⨆ d : M.transitions a s, expectation d.val (denote M f ρ)) = ⊥ ∧
    (⨅ d : M.transitions a s, expectation d.val (denote M f ρ)) = ⊤
  simp [h]

-- The identity body distinguishes the least from the greatest fixed point.
example : denote M (.mu (.var 0)) ρ = ⊥ ∧ denote M (.nu (.var 0)) ρ = ⊤ := by
  exact ⟨le_bot_iff.mp ((bindBody (denote M (.var 0)) ρ).lfp_le le_rfl),
    top_le_iff.mp ((bindBody (denote M (.var 0)) ρ).le_gfp le_rfl)⟩

-- A free variable remains free below two nested binders.
example (n : ℕ) : denote M (.mu (.nu (.var (n + 2)))) ρ = ρ n := by
  have inner (f : State → Degree) : denote M (.nu (.var (n + 2))) (extend ρ f) = ρ n :=
    ((bindBody (denote M (.var (n + 2))) (extend ρ f)).map_gfp).symm
  exact ((bindBody (denote M (.nu (.var (n + 2)))) ρ).map_lfp).symm.trans (inner _)

-- With Boolean states and the indicator of `true`, expectation returns its mass, not merely
-- the fact that `true` is possible. This includes distributions of non-integral mass.
example (d : PMF Bool) :
    ((expectation d (fun b ↦ if b then ⊤ else ⊥) : Degree) : ℝ≥0∞) = d true := by
  change (∑' b : Bool, d b * ((if b then (⊤ : Degree) else ⊥ : Degree) : ℝ≥0∞)) = d true
  simp [tsum_fintype]

-- Nondeterministic transitions take the better/worse of the *expectations*.
example (a : Label) (s : State) (d e : PMF State) (h : M.transitions a s = {d, e}) :
    denote M (.diamond a (.var 0)) ρ s = expectation d (ρ 0) ⊔ expectation e (ρ 0) ∧
    denote M (.box a (.var 0)) ρ s = expectation d (ρ 0) ⊓ expectation e (ρ 0) := by
  change (⨆ x : M.transitions a s, expectation x.val (ρ 0)) = _ ∧
    (⨅ x : M.transitions a s, expectation x.val (ρ 0)) = _
  simp only [iSup_subtype, iInf_subtype, h, iSup_insert, iInf_insert, iSup_singleton,
    iInf_singleton, and_self]

end Cslib.Modal.ProbabilisticMuCalculus
