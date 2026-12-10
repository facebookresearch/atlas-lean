/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.Combinatorics.HoneycombBridge

/-!
# Self-avoiding walks on the honeycomb lattice as vertex lists

An `n`-step self-avoiding walk from the origin is a list of `n + 1` distinct vertices,
consecutive ones adjacent. The counts are submultiplicative, so their `n`-th roots converge
(Fekete's lemma) to the connective constant. Convergence or divergence of the generating
function at a point bounds the connective constant.
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge Filter Topology

/-- A list of vertices is a self-avoiding walk when its vertices are distinct and consecutive
vertices are adjacent. -/
def IsSAWList (l : List HoneycombVertex) : Prop := l.Nodup ∧ l.IsChain Adjacent

/-- The `n`-step self-avoiding walks from the origin, as lists of `n + 1` vertices. -/
def SAW (n : ℕ) : Type :=
  {l : List HoneycombVertex // l.length = n + 1 ∧ l.head? = some origin ∧ IsSAWList l}

theorem finite_SAW (n : ℕ) : Finite (SAW n) := by
  sorry

/-- The number of `n`-step self-avoiding walks from the origin. -/
noncomputable def sawCount (n : ℕ) : ℕ := Nat.card (SAW n)

theorem sawCount_pos (n : ℕ) : 0 < sawCount n := by
  sorry

theorem sawCount_add_le (m n : ℕ) : sawCount (m + n) ≤ sawCount m * sawCount n := by
  sorry

/-- The connective constant: the infimum over `n ≥ 1` of `sawCount n ^ (1 / n)`, which is also
the limit of these roots (Fekete's lemma). -/
noncomputable def connectiveConstant : ℝ :=
  ⨅ n : ℕ, (sawCount (n + 1) : ℝ) ^ (1 / (n + 1 : ℝ))

theorem tendsto_sawCount_rpow :
    Tendsto (fun n ↦ (sawCount n : ℝ) ^ (1 / n : ℝ)) atTop (𝓝 connectiveConstant) := by
  sorry

theorem le_connectiveConstant_of_not_summable {x : ℝ} (hx : 0 < x)
    (h : ¬ Summable fun n ↦ (sawCount n : ℝ) * x ^ n) : x⁻¹ ≤ connectiveConstant := by
  sorry

theorem connectiveConstant_le_of_summable {x : ℝ} (hx : 0 < x)
    (h : Summable fun n ↦ (sawCount n : ℝ) * x ^ n) : connectiveConstant ≤ x⁻¹ := by
  sorry

end Combinatorics.HoneycombSAW
