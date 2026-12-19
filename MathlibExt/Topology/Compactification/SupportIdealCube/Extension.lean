/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.SupportIdealCube.Oscillation
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Tactic

/-!
# Metric observations extend without completing their target
-/

public noncomputable section

open Set Function Filter Topology Order
open scoped Topology
namespace Topology.SupportIdealCube

variable {A : Type*}
local notation "B" => A → Bool
local notation "X(" J ")" => {x : B // x ⁻¹' singleton true ∈ J}

variable {J : Order.Ideal (Set A)} {M : Type*} [MetricSpace M]

/-- **Every metric observation extends uniquely and depends on countably many bits.**
If all countable supports are allowed, a continuous metric-valued map on the supported cube
has a unique continuous extension to the full cube. The extension depends only on a countable
set of coordinates. The metric target need not be complete.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20′4, 20.G–H and 20.15, printed p. 109, for context on binary product topologies only.
The ideal-level statement here is derived. -/
theorem metric_extension (h : AdmitsCountable J) (f : C(X(J), M)) :
    ∃ D : Set A, D.Countable ∧ ∃ g : C(B, M), DependsOn g D ∧
      (∀ p : X(J), g p.val = f p) ∧ ∀ z : C(B, M), (∀ p : X(J), z p.val = f p) → z = g := by
  classical
  choose F control using fun n : ℕ => finite_control h f (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  let D : Set A := ⋃ n : ℕ, {i | i ∈ F n}
  have cnt : D.Countable := countable_iUnion fun n => (F n).countable_toSet
  let g : C(B, M) := ⟨_, f.continuous.comp (fill_cont D (h D cnt))⟩
  have extn (p : X(J)) : g p.val = f p := by
    by_contra ne; obtain ⟨n, lt⟩ := exists_nat_one_div_lt (dist_pos.mpr ne)
    apply lt.not_ge; apply le_of_lt (control n _ p ?_)
    intro i hi; change cut D p.val i = p.val i; simp [cut, show i ∈ D from mem_iUnion.mpr ⟨n, hi⟩]
  refine ⟨D, cnt, g, ?_, extn, ?_⟩
  · intro x y same; apply congrArg f; apply Subtype.ext; funext i; by_cases hi : i ∈ D <;>
      simp [cut, hi, fun h => same i h]
  · intro z hz; apply ContinuousMap.coe_injective; apply z.continuous.ext_on
      (dense_core (fun S hs => h S hs.countable)) g.continuous
    rintro _ ⟨p, rfl⟩; exact (hz p).trans (extn p).symm

end Topology.SupportIdealCube
