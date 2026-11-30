/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.RewindingBoundedAtoms

/-!
# Tests for rewinding with bounded challenge atoms

We enumerate the outcomes for biased challenges, for fresh randomized answers from a shared
state, and for deterministic but state-dependent challenges with a uniform marginal law.
-/

namespace Cslib.Crypto.FrameworkTests.RewindingBoundedAtoms

open Cslib.Crypto.Framework Cslib.Probability.PMF
open scoped ENNReal NNReal

private noncomputable def biased (s : Bool) : PMF Bool :=
  PMF.ofFintype (fun t => ((if t = s then 3 / 4 else 1 / 4 : ℝ≥0) : ℝ≥0∞)) (by
    rw [← ENNReal.coe_one, ← ENNReal.ofNNReal_finsetSum]
    congr 1
    cases s <;> norm_num [Fintype.sum_bool])

local notation "coin" => uniformOfFintype Bool

private theorem biased_mass (s t : Bool) :
    (biased s t).toReal = if t = s then 3 / 4 else 1 / 4 := by
  cases s <;> cases t <;> norm_num [biased, PMF.ofFintype_apply]

private theorem coin_mass (b : Bool) : (coin b).toReal = 1 / 2 := by
  norm_num [uniformOfFintype_apply]

private theorem winProb_map_bool (p : PMF Bool) (f : Bool → Bool) :
    winProb (p.map f) = ∑ b, (p b).toReal * (if f b then 1 else 0) := by
  rw [← PMF.bind_pure_comp, winProb_bind, tsum_fintype]
  simp only [Function.comp_apply, winProb_pure]

-- These games test the sampled answers directly, before pushing them forward to success bits.
private noncomputable def oneGame (X : PMF Bool) (C answer : Bool → PMF Bool)
    (ok : Bool → Bool → Bool) : PMF Bool :=
  X.bind fun s => (C s).bind fun _ => (answer s).map (ok s)

private noncomputable def twoGame (X : PMF Bool) (C answer : Bool → PMF Bool)
    (ok : Bool → Bool → Bool) : PMF Bool :=
  X.bind fun s => (C s).bind fun t => (C s).bind fun t' =>
    (answer s).bind fun a => (answer s).map fun a' => ok s a && ok s a' && decide (t ≠ t')

-- All challenges pass. Only the two off-diagonal pairs contribute, each with mass 3/16.
example : winProb (oneGame (PMF.pure true) biased (fun _ => PMF.pure true) (fun _ a => a)) = 1 ∧
    winProb (twoGame (PMF.pure true) biased (fun _ => PMF.pure true) (fun _ a => a)) = 3 / 8 := by
  norm_num [oneGame, twoGame, PMF.pure_bind, PMF.pure_map, winProb_bind, tsum_fintype,
    Fintype.sum_bool, biased_mass]

-- Only the true state can pass. In that state both independent answer coins must be true,
-- so the pair probability is (1/2) * (3/8) * (1/4), not (1/2) * (3/8) * (1/2).
example : winProb (oneGame coin biased (fun _ => coin) (· && ·)) = 1 / 4 ∧
    winProb (twoGame coin biased (fun _ => coin) (· && ·)) = 3 / 64 := by
  norm_num [oneGame, twoGame, winProb_map_bool, winProb_bind, tsum_fintype,
    Fintype.sum_bool, biased_mass, coin_mass]

-- A uniform marginal does not bound the conditional atoms: the challenge equals the shared state.
-- Both trials always pass, but the pair never has distinct challenges.
example : (∀ t : Bool, (((coin).bind PMF.pure) t).toReal ≤ 1 / 2) ∧
    winProb (oneGame coin PMF.pure (fun _ => PMF.pure true) (fun _ a => a)) = 1 ∧
    winProb (twoGame coin PMF.pure (fun _ => PMF.pure true) (fun _ a => a)) = 0 := by
  refine ⟨fun t => ?_, ?_, ?_⟩
  · simp [PMF.bind_pure]
  · simp [oneGame, PMF.pure_map, PMF.bind_const]
  · simp [twoGame, PMF.pure_bind, PMF.pure_map, PMF.bind_const]

-- At the sole supported state the challenges are fair. The unsupported state's point mass
-- imposes no condition. This deterministic-answer client attains the quadratic bound.
example : (1 : ℝ) - 1 / 2 ≤ winProb ((coin).bind fun t => (coin).map fun t' => decide (t ≠ t')) ∧
    (1 : ℝ) ≤ 1 / 2 + Real.sqrt (winProb ((coin).bind fun t => (coin).map fun t' => decide (t ≠ t'))) := by
  let C := fun s : Bool => if s then coin else PMF.pure false
  have hκ : ∀ s ∈ (PMF.pure true).support, ∀ t, (C s t).toReal ≤ (1 : ℝ) / 2 := by
    intro s hs t
    have hs' := (PMF.mem_support_pure_iff true s).1 hs
    simp [C, hs']
  have h := sq_sub_mul_le_winProb_rewind_of_atom_le (PMF.pure true) C
    (fun _ _ => PMF.pure ()) (fun _ _ _ => true) (1 / 2) hκ
  simpa [C, PMF.pure_bind, PMF.pure_map, PMF.bind_const, ← PMF.bind_pure_comp,
    Function.comp_def, one_pow] using h

-- The uniform, deterministic boundary above is sharp: two fair challenges differ half the time.
example : winProb ((coin).bind fun t => (coin).map fun t' => decide (t ≠ t')) = 1 / 2 := by
  norm_num [winProb_bind, winProb_map_bool, tsum_fintype, Fintype.sum_bool, coin_mass]

end Cslib.Crypto.FrameworkTests.RewindingBoundedAtoms
