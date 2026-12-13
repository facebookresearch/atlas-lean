/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.MultiResourceChemostatConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum

/-! Tests for the global convergence of the multi-resource chemostat. With one consumer at trait
`0`, one resource, death rate `1`, efficiency `1` and inflow `2`, assumption (3.2) holds, the
equilibrium of `exists_equilibrium_globalConvergence` is `(u, R) = (1, 1)`, and every forward
solution with a positive initial consumer density and a nonnegative initial resource converges
to it. -/

@[expose] public section

namespace DomainsTest.Biology.Ecology.MultiResourceChemostatConvergence

open Filter Topology
open Domains.Biology.Ecology.MultiResourceChemostat
open WantedExt.Biology.MultiResourceChemostatWanted

/-- Assumption (3.2) for one resource with death rate `1`, efficiency `1` and inflow `2` on the
trait space `{0}`: a family of distinct traits has at most one element, and its density is
then `1`. -/
theorem uniqueEquilibrium :
    ∀ (m : ℕ) (y : Fin m → ℝ), (∀ i, y i ∈ ({0} : Set ℝ)) → Function.Injective y →
      Set.Subsingleton {u : Fin m → ℝ | 0 ≤ u ∧ ∀ i, (fun _ : ℝ => (1 : ℝ)) (y i) =
        ∑ k, (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) k (y i) *
          equilibriumResources (fun _ _ => 1) (fun _ => 2) y u k} := by
  intro m y hy hinj u hu v hv
  funext i
  have hall : ∀ j, j = i := fun j => hinj (by rw [hy j, hy i])
  have hsum : ∀ w : Fin m → ℝ, ∑ j, w j = w i := fun w =>
    Finset.sum_eq_single i (fun j _ hj => absurd (hall j) hj) (by simp)
  have key : ∀ w : Fin m → ℝ, 0 ≤ w → (1 : ℝ) = 2 / (1 + w i) → w i = 1 := fun w hw h => by
    have hpos : (0 : ℝ) < 1 + w i := by linarith [show (0 : ℝ) ≤ w i from hw i]
    rw [eq_div_iff hpos.ne'] at h
    linarith
  have hu' := hu.2 i
  have hv' := hv.2 i
  simp only [equilibriumResources, Fin.sum_univ_one, one_mul, hsum] at hu' hv'
  rw [key u hu.1 hu', key v hv.1 hv']

/-- With these rates every forward solution with a positive initial consumer density and a
nonnegative initial resource converges to `(u, R) = (1, 1)`. -/
theorem tendsto_one_one (z : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ))
    (hz : IsIntegralCurveOn z (fun _ => vectorField (fun _ : ℝ => (1 : ℝ)) (fun _ _ => 1)
      (fun _ => 2) (fun _ => 0)) (Set.Ici 0))
    (h1 : ∀ i, 0 < (z 0).1 i) (h2 : 0 ≤ (z 0).2) :
    Tendsto z atTop (𝓝 (fun _ => 1, fun _ => 1)) := by
  obtain ⟨e, -, -, -, huniq, hconv, -⟩ := exists_equilibrium_globalConvergence
    ({0} : Set ℝ) isCompact_singleton (fun _ => 1) (fun _ _ => 1) (fun _ => 2) contDiffOn_const
    (fun _ => contDiffOn_const) (fun _ _ => one_pos) (fun _ _ _ => one_pos) (fun _ => two_pos)
    (fun _ _ => by norm_num) uniqueEquilibrium le_rfl (fun _ => 0) (fun _ => rfl)
    (fun a b _ => Subsingleton.elim a b)
  have he : ((fun _ => 1, fun _ => 1) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) = e := by
    refine huniq _ ⟨fun _ => zero_le_one, fun _ => zero_le_one⟩ ?_ (fun i h => by simp at h)
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_) <;> simp [vectorField]
    norm_num
  rw [he]
  exact hconv z hz h1 h2

end DomainsTest.Biology.Ecology.MultiResourceChemostatConvergence
