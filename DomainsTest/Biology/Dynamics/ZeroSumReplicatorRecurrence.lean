/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Poincaré recurrence versus boundary collapse in zero-sum replicator dynamics

* Rock–paper–scissors played as a one-player zero-sum polymatrix game, with its equilibrium
  `(1/3, 1/3, 1/3)`, is Poincaré recurrent, and so are its one-population dynamics under the
  dichotomy for games whose dynamics conserve volume.
* In the antisymmetric game `!![0, 1; -1, 0]` the first strategy dominates, so no Nash
  equilibrium has positive coordinates, `(1, 0)` has maximal support, and the frequency of the
  second strategy tends to `0` along every interior solution. Its one-population dynamics
  conserve volume but are not Poincaré recurrent.
-/

namespace DomainsTest.Biology.Dynamics.ZeroSumReplicatorRecurrence

open Filter Matrix Topology
open MathlibExt.Biology.Dynamics.Replicator
open Domains.Biology.Dynamics.ReplicatorVolumeConservation
open Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence

/-! ### Rock–paper–scissors -/

private noncomputable def rps : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 1; 1, 0, -1; -1, 1, 0]

private noncomputable def rpsGame : PolymatrixGame Unit fun _ => 2 := ⟨fun _ _ => rps⟩

private theorem rps_antisymm (a b : Fin 3) : rps a b = -rps b a := by
  fin_cases a <;> fin_cases b <;> simp [rps]

private theorem rps_mulVec : rps *ᵥ ![1 / 3, 1 / 3, 1 / 3] = 0 := by
  ext a
  fin_cases a <;> simp [rps, mulVec, dotProduct, Fin.sum_univ_three]

private theorem rps_isNash : IsNash rps ![1 / 3, 1 / 3, 1 / 3] := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun q _ => ?_⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]
    norm_num
  · rw [rps_mulVec, dotProduct_zero, dotProduct_zero]

-- The one-player polymatrix game is Poincaré recurrent.
example : IsPoincareRecurrent rpsGame := by
  have hNash : IsPolymatrixNash rpsGame fun _ => ![1 / 3, 1 / 3, 1 / 3] := by
    have h := rps_isNash
    refine ⟨fun _ a => h.1.1 a, fun _ => h.1.2, fun i q _ _ => ?_⟩
    have hu : ∀ a, actionPayoff rpsGame (fun _ => ![1 / 3, 1 / 3, 1 / 3]) i a = 0 := by
      intro a
      have := congrFun rps_mulVec a
      simpa [actionPayoff, rpsGame, mulVec, dotProduct] using this
    simp only [hu, mul_zero, Finset.sum_const_zero, le_refl]
  exact (zeroSum_replicator_recurrence_or_collapse.1 rpsGame _ (fun _ _ a b => rps_antisymm a b)
    hNash fun _ a => by fin_cases a <;> norm_num).2

-- Its one-population dynamics conserve volume, so they are Poincaré recurrent.
example : IsPoincareRecurrent rpsGame := by
  have hV := ((zeroSum_replicator_recurrence_or_collapse.2.2.1 rps).1).2
    ⟨rps, rps_antisymm, fun a b => by fin_cases b <;> simp [rps]⟩
  exact (((zeroSum_replicator_recurrence_or_collapse.2.2.1 rps).2 hV).2.1).2
    ⟨_, rps_isNash, fun i => by fin_cases i <;> norm_num⟩

/-! ### A game with a dominant strategy -/

private noncomputable def dom : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

private theorem dom_antisymm (a b : Fin 2) : dom a b = -dom b a := by
  fin_cases a <;> fin_cases b <;> simp [dom]

-- At a Nash equilibrium the second strategy is absent.
private theorem dom_isNash {q : Fin 2 → ℝ} (hq : IsNash dom q) : q 1 = 0 := by
  have h := hq.2 ![1, 0] ⟨fun i => by fin_cases i <;> norm_num, by simp⟩
  have h0 := hq.1.1 0
  have h1 := hq.1.1 1
  simp [dom, mulVec, dotProduct, Fin.sum_univ_two] at h
  nlinarith

-- The frequency of the dominated strategy tends to `0`.
example {x : ℝ → Fin 2 → ℝ} (hx : IsSolution (fun y => dom *ᵥ y) x) (hx0 : ∀ i, 0 < x 0 i)
    (hx1 : ∑ i, x 0 i = 1) : Tendsto (fun t => x t 1) atTop (𝓝 0) := by
  refine (zeroSum_replicator_recurrence_or_collapse.2.1 dom dom_antisymm ?_).2.2 ![1, 0]
    (fun q hq k hk => ?_) x hx hx0 hx1 1 (by simp)
  · rintro ⟨p, hp, hpos⟩
    exact (hpos 1).ne' (dom_isNash hp)
  · fin_cases k
    · simp
    · exact absurd (dom_isNash hq) hk.ne'

-- Its one-population dynamics conserve volume but are not Poincaré recurrent.
example : ¬ IsPoincareRecurrent (⟨fun _ _ => dom⟩ : PolymatrixGame Unit fun _ => 1) := by
  have h3 := zeroSum_replicator_recurrence_or_collapse.2.2.1 (n := 1) dom
  have hV := h3.1.2 ⟨dom, dom_antisymm, fun a b => by fin_cases b <;> simp [dom]⟩
  rw [(h3.2 hV).2.1]
  rintro ⟨p, hp, hpos⟩
  exact (hpos 1).ne' (dom_isNash hp)

end DomainsTest.Biology.Dynamics.ZeroSumReplicatorRecurrence
