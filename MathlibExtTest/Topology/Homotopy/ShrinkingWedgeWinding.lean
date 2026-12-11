/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.ShrinkingWedgeWinding

/-! # Time slots, signed infinite windings, and compact-open convergence of finite truncations -/

open HawaiianEarring Set Filter Topology Function
open scoped unitInterval
noncomputable section
namespace ShrinkingWedgeTest

-- Consecutive coordinates have opposite signs and unbounded magnitudes.
private def seq (n : ℕ) : ℤ := if Even n then (n : ℤ) + 1 else -((n : ℤ) + 1)
private lemma nz (n : ℕ) : seq n ≠ 0 := by unfold seq; split <;> omega
private def cut (k n : ℕ) : ℤ := if n < k then seq n else 0

-- At time 17/48 the second circle is one eighth of the way through a signed double
-- turn. The first circle has not started yet; its parameter is exactly zero.
example : let t : I := ⟨17 / 48, by norm_num, by norm_num⟩
    coordinate 1 (realize seq t) = ((-(1 / 4 : ℝ)) : AddCircle (1 : ℝ)) ∧
      coordinate 0 (realize seq t) = 0 := by
  intro t; constructor <;> rw [coordinate_realize] <;>
    norm_num [t, seq, Set.projIcc, show ¬ Even 1 by decide]

-- Finite truncations converge as *loops*, although none is homotopic to the limit.
example : Tendsto (fun k ↦ realize (cut k)) atTop (𝓝 (realize seq)) ∧
    ∀ k, ¬ (realize (cut k)).Homotopic (realize seq) := by
  constructor
  · apply realize.continuous.continuousAt.tendsto.comp (f := cut)
    apply tendsto_pi_nhds.mpr; intro n
    apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop (n + 1)] with k hk
    exact (ite_eq_left (show n < k by omega)).symm
  · intro k H
    have e : FundamentalGroup.fromPath (.mk (realize (cut k))) =
        FundamentalGroup.fromPath (.mk (realize seq)) :=
      congrArg FundamentalGroup.fromPath (Quotient.sound H)
    have h := congrArg (fun g ↦ (winding g k).toAdd) e
    rw [realize_winding, realize_winding] at h
    exact nz k (by simpa [cut] using h.symm)

-- An open neighborhood can discard any specified finite set of winding coordinates
-- without imposing *any* restriction on the sizes of sufficiently late windings.
example (U : Set Plane) (h : U ∈ 𝓝 base) : ∃ γ : Path base base, range γ ⊆ U ∧
    ∀ᶠ n in atTop, (winding (.fromPath (.mk γ)) n).toAdd = seq n := by
  obtain ⟨N, H⟩ := small_windings h
  let tail (n : ℕ) := if n < N then (0 : ℤ) else seq n
  obtain ⟨γ, hi, hw⟩ := H tail (fun _ hn ↦ ite_eq_left hn)
  exact ⟨γ, hi, (eventually_ge_atTop N).mono fun n hn ↦ (hw n).trans (ite_eq_right (not_lt.mpr hn))⟩

end ShrinkingWedgeTest
