/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.QuorumSensingSynchronization
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Tests for synchronization of quorum-sensing networks

* The scalar system `ẋ = -x + v(t)` is contracting with rate `1` and gain `1` for every input `v`,
  by the matrix-measure criterion, so every quorum-sensing network with node dynamics
  `f(x, z, t) = -x + z` synchronizes: `|xᵢ(t) - xⱼ(t)| ≤ e^{-t} |xᵢ(0) - xⱼ(0)|`.
* Nodes of different groups of a network with local media need not converge, even when the node
  and the medium dynamics are contracting for every input: two isolated one-node groups with
  `f(x, z, t) = -x + z`, `g(z, v, t) = -z + v` and `Ψ(x) = 3x² / (1 + x²)` rest at the equilibria
  `(0, 0)` and `(a, a)`, `a = (3 + √5) / 2`.
-/

@[expose] public section

open Set Filter Topology MathlibExt.Analysis.ODE.Contraction
open Domains.Biology.Dynamics.QuorumSensingSynchronization

namespace DomainsTest.Biology.Dynamics.QuorumSensingSynchronization

/-! ### A contracting scalar node -/

theorem matrixMeasure_neg_one : matrixMeasure (-(1 : ℝ →L[ℝ] ℝ)) = -1 := by
  rw [← neg_one_smul ℝ (1 : ℝ →L[ℝ] ℝ), matrixMeasure_smul_one]

/-- For every input `v`, the system `ẋ = -x + v(t)` on `ℝ` is contracting with rate `1` and
gain `1`. -/
theorem isContractingSystemWith_neg_add (v : ℝ → ℝ) :
    IsContractingSystemWith (fun x t => -x + v t) 1 1 := by
  have hJ : ∀ t, 0 ≤ t → ∀ x : ℝ,
      HasFDerivAt (fun y => -y + v t) (-(1 : ℝ →L[ℝ] ℝ)) x := fun t _ x =>
    ((hasFDerivAt_id x).neg).add_const (v t)
  have h := isContractingSystemWith_of_matrixMeasure_le (J := fun _ _ => -(1 : ℝ →L[ℝ] ℝ)) hJ
    (ContinuousLinearEquiv.refl ℝ ℝ) (c := 1)
    (fun _ _ _ => by simp [matrixMeasure_neg_one])
  simpa using h

/-- Every quorum-sensing network with node dynamics `f(x, z, t) = -x + z` synchronizes, whatever
the medium dynamics and the coupling. -/
example {ι : Type} (g : ℝ → ℝ → ℝ → ℝ) (Ψ : (ι → ℝ) → ℝ) (x : ι → ℝ → ℝ) (z : ℝ → ℝ)
    (hsol : IsQuorumNetworkSolution (fun x z _ => -x + z) g Ψ x z) (i j : ι) (t : ℝ)
    (ht : 0 ≤ t) : |x i t - x j t| ≤ Real.exp (-t) * |x i 0 - x j 0| := by
  have h := ((quorumSensing_synchronization.{0, 0, 0, 0, 0}).1 (fun x z _ => -x + z) 1 1
    one_pos isContractingSystemWith_neg_add g Ψ x z hsol i j).1 t ht
  simpa [Real.norm_eq_abs] using h

/-! ### Groups with local media that do not converge to each other -/

/-- The larger root `a = (3 + √5) / 2` of `a² - 3a + 1 = 0`. -/
noncomputable def root : ℝ := (3 + Real.sqrt 5) / 2

theorem root_sq : root ^ 2 = 3 * root - 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold root
  nlinarith

theorem root_pos : 0 < root := by
  unfold root
  positivity

/-- At `a`, the medium equation `ż = -z + 3x² / (1 + x²)` is at rest. -/
theorem root_eq : -root + 3 * root ^ 2 / (1 + root ^ 2) = 0 := by
  have h1 : 1 + root ^ 2 = 3 * root := by rw [root_sq]; ring
  rw [h1]
  have := root_pos.ne'
  field_simp
  ring

/-- The states of the two one-node groups: group `0` rests at `0` and group `1` at `a`. -/
noncomputable def state (i : Fin 2) (_ : ℝ) : ℝ := if i = 0 then 0 else root

/-- Two isolated one-node groups with node dynamics `f(x, z, t) = -x + z` and medium dynamics
`g(z, v, t) = -z + v`, both contracting for every input, and the coupling `Ψ(x) = 3x² / (1 + x²)`,
resting at the equilibria `(0, 0)` and `(a, a)`: the nodes of the two groups do not converge to
each other. -/
theorem not_tendsto_across_groups :
    IsGroupQuorumNetworkSolution (ι := Fin 2) (G := Fin 2) id (fun _ x z _ => -x + z)
        (fun _ z v _ => -z + v) (fun p X => 3 * X ⟨p, rfl⟩ ^ 2 / (1 + X ⟨p, rfl⟩ ^ 2))
        (fun _ => ∅) (fun _ z => z) state state ∧
      (∀ v : ℝ → ℝ, IsContractingSystemWith (fun x t => -x + v t) 1 1) ∧
      ¬ Tendsto (fun t => ‖state 0 t - state 1 t‖) atTop (𝓝 0) := by
  refine ⟨⟨fun i t _ => ?_, fun p t _ => ?_⟩, isContractingSystemWith_neg_add, ?_⟩
  · show HasDerivWithinAt (fun _ => state i 0) _ _ _
    convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (state i 0) using 1
    simp [state]
  · show HasDerivWithinAt (fun _ => state p 0) _ _ _
    convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (state p 0) using 1
    simp only [Finset.sum_empty, add_zero]
    fin_cases p
    · simp [state]
    · have h1 : state 1 t = root := by simp [state]
      simp only [Fin.mk_one, Fin.isValue]
      rw [h1]
      exact root_eq
  · have h : (fun t => ‖state 0 t - state 1 t‖) = fun _ => root := by
      funext t
      simp [state, abs_of_pos root_pos]
    rw [h]
    intro hlim
    exact root_pos.ne' (tendsto_nhds_unique tendsto_const_nhds hlim)

end DomainsTest.Biology.Dynamics.QuorumSensingSynchronization
