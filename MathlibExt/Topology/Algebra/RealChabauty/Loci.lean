/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.RealChabauty.Ratios
public import MathlibExt.Topology.Algebra.RealChabauty.GenericPairs
import Mathlib.Tactic

/-!
# Continuity loci of intersection and closed join
-/

public noncomputable section

open Set Function Filter Topology
open scoped ENNReal Topology
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted

namespace Topology.RealChabauty

local notation "C" => {H : Subgroup (Multiplicative ℝ) // IsClosed (H : Set (Multiplicative ℝ))}
attribute [local instance] chabautyTopology

private lemma value_forced {f : C × C → C} {v : C} {p : C × C} (cont : ContinuousAt f p)
    (hv : ∀ a b : ℝ, 0 < a → 0 < b → Irrational (a/b) → f (lattice a, lattice b) = v) :
    f p = v := by
  let := hausdorff
  have cl := mem_closure_image cont (dense_pairs p)
  have sub : f '' {q : C × C | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Irrational (a/b) ∧
      q = (lattice a, lattice b)} ⊆ {v} := by
    rintro _ ⟨_, ⟨a, b, ha, hb, irr, rfl⟩, rfl⟩; exact hv a b ha hb irr
  exact isClosed_singleton.closure_subset_iff.mpr sub cl

/-- **Intersection of closed real subgroups is continuous exactly at trivial intersections.**
In the Chabauty topology, the binary intersection map is continuous at an ordered pair
$(H, K)$ if and only if $H\cap K=\{0\}$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′1x, 28.6x–28.9x, printed p. 151, for context on closed subgroups only.
This statement is derived here. -/
theorem meet_locus (p : C × C) : ContinuousAt meet p ↔ meet p = origin :=
  ⟨fun h => value_forced h (fun _ _ ha hb irr => (meet_ratio ha hb).mpr irr), (good_points p).1⟩

/-- **Closed join of real closed subgroups is continuous exactly at dense sums.**
Sending a pair of closed subgroups of the real line to the closure of their sum is continuous
at $(H, K)$ exactly when the closed sum is the whole real line.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′1x, 28.6x–28.9x, printed p. 151, for context on closed subgroups only.
This statement is derived here. -/
theorem join_locus (p : C × C) : ContinuousAt join p ↔ join p = line :=
  ⟨fun h => value_forced h (fun a b _ _ irr => (join_ratio a b).mpr irr), (good_points p).2⟩

lemma simultaneous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (ContinuousAt meet (lattice a, lattice b) ↔ Irrational (a/b)) ∧
    (ContinuousAt join (lattice a, lattice b) ↔ Irrational (a/b)) :=
  ⟨(meet_locus _).trans (meet_ratio ha hb), (join_locus _).trans (join_ratio ..)⟩

end Topology.RealChabauty
