/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.OffsetComponents.Closed
import Mathlib.Tactic

/-!
# Testing ambient endpoints, not just centers
-/

public noncomputable section
open Set Metric MathlibExt.Topology.TDA
namespace Topology.OffsetComponents

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {r : ℝ}

private lemma bridge {Z : Type*} [TopologicalSpace Z] {D : Set Z} {x y a b : Z}
    (xa : JoinedIn D x a) (yb : JoinedIn D y b) :
    JoinedIn D x y ↔ JoinedIn D a b :=
  ⟨fun h => (xa.symm.trans h).trans yb, fun h => (xa.trans h).trans yb.symm⟩

/-- **An ambient open-offset path is detected by two nearby centers and a strict threshold.**
Let $S$ be a subset of a real seminormed vector space, and let $r>0$. Two ambient points can
be joined inside the open $r$-neighborhood of $S$ exactly when each is within distance strictly
less than $r$ of a center in $S$ and the two chosen centers have single-linkage distance
strictly less than $2r$ within $S$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. -/
theorem open_endpoints (hr : 0 < r) (x y : E) : JoinedIn (thickening r S) x y ↔
    ∃ a b : S, dist x a.val < r ∧ dist y b.val < r ∧ slDist dist a b < 2 * r := by
  have to_center (a : S) (p : E) (d : dist p a.val < r) : JoinedIn (thickening r S) p a.val := by
    change a.val ∈ pathComponentIn _ _; rw [(open_at hr a d).2]
    exact mem_pathComponentIn_self (self_subset_thickening hr S a.property)
  constructor
  · intro h; obtain ⟨a, ha, da⟩ := mem_thickening_iff.mp h.source_mem
    obtain ⟨b, hb, db⟩ := mem_thickening_iff.mp h.target_mem
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, da, db, (open_join hr _ _).mp ?_⟩
    exact (bridge (to_center ⟨a, ha⟩ x da) (to_center ⟨b, hb⟩ y db)).mp h
  · rintro ⟨a, b, da, db, h⟩; exact (bridge (to_center a x da) (to_center b y db)).mpr
      ((open_join hr a b).mpr h)

/-- **Compact closed offsets have an ambient endpoint test with weak thresholds.**
Let $S$ be a compact subset of a real seminormed vector space, and let $r>0$. Two ambient
points can be joined inside the closed $r$-neighborhood of $S$ exactly when they are each at
distance at most $r$ from centers in $S$ whose single-linkage distance within $S$ is at most $2r$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. -/
theorem closed_endpoints (hS : IsCompact S) (hr : 0 < r) (x y : E) :
    JoinedIn (cthickening r S) x y ↔
      ∃ a b : S, dist x a.val ≤ r ∧ dist y b.val ≤ r ∧ slDist dist a b ≤ 2 * r := by
  have to_center (a : S) (p : E) (d : dist p a.val ≤ r) : JoinedIn (cthickening r S) p a.val := by
    change a.val ∈ pathComponentIn _ _; rw [(closed_at hr.le a d).2]
    exact mem_pathComponentIn_self (self_subset_cthickening S a.property)
  constructor
  · intro h; have hp := h.source_mem; have hq := h.target_mem
    rw [hS.cthickening_eq_biUnion_closedBall hr.le] at hp hq
    obtain ⟨a, ha, da⟩ := mem_iUnion₂.mp hp; obtain ⟨b, hb, db⟩ := mem_iUnion₂.mp hq
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, da, db, (closed_join hS hr _ _).mp ?_⟩
    exact (bridge (to_center ⟨a, ha⟩ x da) (to_center ⟨b, hb⟩ y db)).mp h
  · rintro ⟨a, b, da, db, h⟩; exact (bridge (to_center a x da) (to_center b y db)).mpr
      ((closed_join hS hr a b).mpr h)

end Topology.OffsetComponents
