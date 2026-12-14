/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.SupportIdealCube.MissingBits
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-!
# Boundedness and an obstruction to extension
-/

public noncomputable section

open Set Function Filter Topology Order
open scoped Topology
namespace Topology.SupportIdealCube

variable {A : Type*}
local notation "B" => A → Bool
local notation "X(" J ")" => {x : B // x ⁻¹' singleton true ∈ J}

variable {J : Order.Ideal (Set A)}

/-- **A missing countable support obstructs bounded real range and Boolean extension.**
For an ideal containing every finite set but omitting a countable set, some continuous
real-valued observation on the supported cube has range unbounded above. There is also a
continuous Boolean observation on the same subspace that has no continuous extension to the
full cube.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20′4, 20.G–H and 20.15, printed p. 109, for context on binary product topologies only.
The ideal-level statement here is derived. -/
theorem obstructions (fin : AdmitsFinite J) (bad : ¬ AdmitsCountable J) :
    (∃ f : C(X(J), ℝ), ¬ BddAbove (range f)) ∧
    ∃ g : C(X(J), Bool), ¬ ∃ G : C(B, Bool), ∀ p : X(J), G p.val = g p := by
  classical
  obtain ⟨r, s, z, _, mark, lim⟩ := missing_observation fin bad
  let f : C(X(J), ℝ) :=
    ⟨_, (show Continuous (fun n : ℕ => (n : ℝ)) from continuous_of_discreteTopology).comp
      r.continuous⟩
  constructor
  · refine ⟨f, ?_⟩; rintro ⟨v, hv⟩; obtain ⟨n, lt⟩ := exists_nat_gt v
    have e : f (s n) = (n : ℝ) := congrArg Nat.cast (mark n)
    exact lt.not_ge (e ▸ hv (mem_range_self (s n)))
  · let parity (n : ℕ) := decide (n % 2 = 0)
    let g : C(X(J), Bool) :=
      ⟨_, (show Continuous parity from continuous_of_discreteTopology).comp r.continuous⟩
    refine ⟨g, ?_⟩; rintro ⟨G, extn⟩
    have ev := (G.continuous.continuousAt.tendsto.comp lim).eventually
      ((isOpen_discrete ({G z} : Set Bool)).mem_nhds (mem_singleton (G z)))
    obtain ⟨N, hn⟩ := eventually_atTop.mp ev
    have all (k) (le : N ≤ k) : parity k = G z := by
      have e := extn (s k); change G _ = parity (r (s k)) at e
      rw [mark k] at e; exact e.symm.trans (hn k le)
    have eq := (all (2 * N) (by omega)).trans (all (2 * N + 1) (by omega)).symm
    simp [parity, Nat.add_mod] at eq

end Topology.SupportIdealCube
