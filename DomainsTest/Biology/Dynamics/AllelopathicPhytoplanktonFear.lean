/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the allelopathic phytoplankton model with fear, through
`dynamics_stability_saddleNode`: the parameters of Example 7.1 of Chen, Chen, Srivastava and
Parshad (`a = 4/5`, `b = 1/2`, `c = 1/2`, `m = 1/2`, so `k* = 1/4`) with weak fear `k = 1/5` and
strong fear `k = 2/5`; strong competition `c = 11/10`; the saddle-node at `E = 1/2`, `k = 1/2`,
`c = 5/4`, and a case of the hypotheses of the saddle-node with `m_SN < 0`; and the spatially
homogeneous classical solution given by the equilibrium `(1, 0)`. -/

@[expose] public section

open Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear Set Filter
open MathlibExt.Biology.Dynamics.PlanarStability

namespace DomainsTest.Biology.Dynamics.AllelopathicPhytoplanktonFear

-- Weak fear `k = 1/5 < k* = 1/4` and `c = 1/2 < 1`: the system is permanent.
example : IsPermanent (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) :=
  (dynamics_stability_saddleNode.1 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2 (by norm_num) (by norm_num)

-- Weak fear: the positive equilibrium is a stable node and globally asymptotically stable.
example : ∃ x ∈ Ioo (0 : ℝ) 1, cubic (4 / 5) (1 / 2) (1 / 5) (1 / 2) x = 0 ∧
    linearType (jacobian (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) x ((1 - x) / (1 / 2))).trace
      (jacobian (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) x ((1 - x) / (1 / 2))).det =
      .stableNode ∧
    IsGloballyAsymptoticallyStableOn (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2)
      {z | 0 < z 0 ∧ 0 < z 1} ![x, (1 - x) / (1 / 2)] :=
  (dynamics_stability_saddleNode.2.2.2.1 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2 (by norm_num) (by norm_num)

-- Weak fear: `(1, 0)` is a saddle, so the non-toxic species can invade it.
example : linearType (jacobian (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) 1 0).trace
    (jacobian (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) 1 0).det = .saddle :=
  (dynamics_stability_saddleNode.2.1 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.2.1 (by norm_num)

-- Strong fear `k = 2/5 > k* = 1/4`: `(1, 0)` is a stable node.
example : linearType (jacobian (4 / 5) (1 / 2) (1 / 2) (2 / 5) (1 / 2) 1 0).trace
    (jacobian (4 / 5) (1 / 2) (1 / 2) (2 / 5) (1 / 2) 1 0).det = .stableNode :=
  (dynamics_stability_saddleNode.2.1 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.1 (by norm_num)

-- Strong competition `c = 11/10 > 1`: `(0, 1)` is a stable node.
example : linearType (jacobian (3 / 10) (1 / 2) (11 / 10) (11 / 10) (3 / 20) 0 1).trace
    (jacobian (3 / 10) (1 / 2) (11 / 10) (11 / 10) (3 / 20) 0 1).det = .stableNode :=
  (dynamics_stability_saddleNode.2.1 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2.1 (by norm_num)

-- `(0, 0)` is an unstable node for every positive parameters, here those of Example 7.1.
example : linearType (jacobian (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) 0 0).trace
    (jacobian (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) 0 0).det = .unstableNode :=
  (dynamics_stability_saddleNode.2.1 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.1

-- The saddle-node values at `E = 1/2`, `k = 1/2`, `c = 5/4`.
example : aSN (5 / 4) (1 / 2) (1 / 2) = 12 / 25 ∧ mSN (5 / 4) (1 / 2) (1 / 2) = 4 / 5 := by
  norm_num [aSN, mSN]

-- At `E = 1/2`, `k = 1/2`, `c = 5/4` the hypotheses of item 5 hold, and with `a = a₁`,
-- `m = m_SN` the point `(1/2, 2/5)` is an equilibrium whose Jacobian is singular.
example : field (aSN (5 / 4) (1 / 2) (1 / 2)) 1 (5 / 4) (1 / 2) (mSN (5 / 4) (1 / 2) (1 / 2))
      ![1 / 2, (1 - 1 / 2) / (5 / 4)] = 0 ∧
    (jacobian (aSN (5 / 4) (1 / 2) (1 / 2)) 1 (5 / 4) (1 / 2) (mSN (5 / 4) (1 / 2) (1 / 2))
      (1 / 2) ((1 - 1 / 2) / (5 / 4))).det = 0 := by
  obtain ⟨-, -, -, h, hdet, -⟩ := dynamics_stability_saddleNode.2.2.2.2.1 1 (5 / 4) (1 / 2)
    (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [aSN]) (by norm_num)
  exact ⟨h, hdet⟩

-- The source's hypotheses for the saddle-node, `k < 1 / a₁ - 1` and `m_SN > m₁ = 1 - a₁ c - k`,
-- hold at `E = 1/2`, `k = 1`, `c = 11/10`, where `m_SN = -4/45 < 0`.
example : aSN (11 / 10) 1 (1 / 2) = 46 / 99 ∧ mSN (11 / 10) 1 (1 / 2) = -4 / 45 ∧
    1 < 1 / aSN (11 / 10) 1 (1 / 2) - 1 ∧
    1 - aSN (11 / 10) 1 (1 / 2) * (11 / 10) - 1 < mSN (11 / 10) 1 (1 / 2) := by
  norm_num [aSN, mSN]

-- The equilibrium `(1, 0)`, taken constant in space, is a classical solution of the diffusive
-- model on every set `Ω`.
example (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClassicalSolution Ω ρ 1 1 (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) (fun _ _ => 1)
      (fun _ _ => 0) := by
  have hγ : IsSolution (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) (fun _ => ![1, 0]) := by
    intro t _
    have h0 : field (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) ![1, 0] = 0 := by
      funext i
      fin_cases i <;> simp [field]
    rw [h0]
    exact hasDerivAt_const t _
  simpa using (dynamics_stability_saddleNode.2.2.2.2.2 _ _ _ _ _ (by norm_num) _ hγ
    (by simp) n Ω ρ 1 1).1

end DomainsTest.Biology.Dynamics.AllelopathicPhytoplanktonFear
