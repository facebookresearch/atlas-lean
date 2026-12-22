/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.OffsetComponents.Compact
public import MathlibExt.Topology.MetricSpace.OffsetComponents.Open
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-!
# Components of the closed offset of a compact center set
-/

public noncomputable section
open Set Metric Relation MathlibExt.Topology.TDA
namespace Topology.OffsetComponents

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {r : ℝ}

omit [NormedSpace ℝ E] in
private lemma some_closed (P : Set S) (hp : IsCompact P) (hr : 0 ≤ r) :
    (⋃ i ∈ P, closedBall (i : E) r) = cthickening r (Subtype.val '' P) := by
  rw [(hp.image continuous_subtype_val).cthickening_eq_biUnion_closedBall hr]; ext z; simp

/-- **Closed offsets of compact sets have exactly the weak single-linkage components.**
At positive radius $r$, take a compact set $S$ of centers in a real seminormed vector space.
The connected component and the path component of its closed offset through $a\in S$ both equal
the closed offset of the centers joined to $a$ in $S$ by a finite chain with steps of length
at most $2r$. No finite-dimensionality or compactness of ambient closed balls is required.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. -/
theorem closed_component (hS : IsCompact S) (hr : 0 < r) (a : S) :
    let P := cthickening r (Subtype.val '' {b : S | SLEquiv dist (2 * r) a b})
    connectedComponentIn (cthickening r S) a.val = P ∧
      pathComponentIn (cthickening r S) a.val = P := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have cl := weak_clopen (show 0 < 2 * r by positivity) a
  let U (i : S) := closedBall (i : E) r
  have eq : (⋃ i : S, U i) = cthickening r S := by rw [hS.cthickening_eq_biUnion_closedBall hr.le,
    iUnion_subtype]
  have h := grouped_components U Subtype.val (fun _ => mem_closedBall_self hr.le)
    (fun i => (convex_closedBall (i : E) r).isPathConnected ⟨i.val, mem_closedBall_self hr.le⟩) a
  simp only [U, closed_links hr.le] at h eq
  have q : IsCompact {b : S | ¬ SLEquiv dist (2 * r) a b} := cl.compl.isClosed.isCompact
  rw [some_closed _ cl.isClosed.isCompact hr.le, some_closed _ q hr.le,
    eq] at h
  exact h (Or.inr ⟨isClosed_cthickening, isClosed_cthickening⟩)

/-- **At positive radius the marked closed-offset path test includes equality.**
Let $S$ be a compact subset of a real seminormed vector space, and let $r>0$. Two centers in
$S$ are joined by a path inside its closed $r$-neighborhood exactly when their single-linkage
distance within $S$ is at most $2r$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. -/
theorem closed_join (hS : IsCompact S) (hr : 0 < r) (a b : S) :
    JoinedIn (cthickening r S) a.val b.val ↔ slDist dist a b ≤ 2 * r := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have ht : 0 < 2 * r := by positivity
  rw [← weak_attainment ht]; change b.val ∈ pathComponentIn _ _ ↔ _
  rw [(closed_component hS hr a).2, ← some_closed _ (weak_clopen ht a).isClosed.isCompact hr.le]
  constructor
  · intro h; obtain ⟨i, hi, d⟩ := mem_iUnion₂.mp h
    have e : dist i b ≤ 2 * r := by
      rw [dist_comm]; change dist b.val i.val ≤ 2 * r
      exact (mem_closedBall.mp d).trans (by linarith)
    exact EqvGen.trans _ _ _ hi (EqvGen.rel _ _ e)
  · intro h; exact mem_iUnion₂.mpr ⟨b, h, mem_closedBall_self hr.le⟩

lemma closed_at (hr : 0 ≤ r) (a : S) {x : E} (hx : x ∈ closedBall a.val r) :
    connectedComponentIn (cthickening r S) x = connectedComponentIn (cthickening r S) a.val ∧
      pathComponentIn (cthickening r S) x = pathComponentIn (cthickening r S) a.val := by
  have p := (convex_closedBall a.val r).isPathConnected ⟨a.val, mem_closedBall_self hr⟩
  have sub := closedBall_subset_cthickening a.property r
  exact ⟨(connectedComponentIn_eq (p.isConnected.2.subset_connectedComponentIn
    (mem_closedBall_self hr) sub hx)).symm, pathComponentIn_congr (p.subset_pathComponentIn
    (mem_closedBall_self hr) sub hx)⟩

end Topology.OffsetComponents
