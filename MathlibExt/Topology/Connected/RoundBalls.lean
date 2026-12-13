/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Compact sublevels and connected metric balls -/

public section

open Filter Metric Set Topology

namespace RoundBalls

/-- **A compact open part of a sublevel contains a local minimum.**
Let $D$ be a nonempty compact, relatively open part of the sublevel $f\le t$ of a real-valued
function. If the restriction of $f$ to $D$ is continuous, some point of $D$ is a local minimum
of $f$ in the ambient space.

Source: Connectedness of balls under the closure condition in compact metric spaces is posed
as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
Problem 17.21, p. 95. The local minimum statement for general sublevels is derived here. -/
theorem localMin_in_piece {X : Type*} [TopologicalSpace X] {f : X → ℝ} {t : ℝ}
    {D : Set {x // f x ≤ t}} (hk : IsCompact D) (ho : IsOpen D) (hn : D.Nonempty)
    (hf : ContinuousOn (fun x : {x // f x ≤ t} ↦ f x.val) D) :
    ∃ x ∈ D, IsLocalMin f x.val := by
  obtain ⟨x, hx, hm⟩ := hk.exists_isMinOn hn hf
  obtain ⟨U, hU, eq⟩ := isOpen_induced_iff.mp ho
  have hu : x.val ∈ U := (show x ∈ Subtype.val ⁻¹' U from eq.symm ▸ hx)
  refine ⟨x, hx, ?_⟩
  filter_upwards [hU.mem_nhds hu] with y hy
  by_cases hyt : f y ≤ t
  · exact isMinOn_iff.mp hm ⟨y, hyt⟩ (eq ▸ hy)
  · exact x.property.trans (le_of_not_ge hyt)

/-- **A preconnected core containing the local minima controls a compact sublevel.**
Suppose the sublevel $S=\{x\mid f(x)\le t\}$ is compact and $f$ is continuous on $S$.
If a preconnected subset of $S$ contains all the points of $S$ that are local minima in the
ambient space, then $S$ is preconnected.

Source: Connectedness of balls under the closure condition in compact metric spaces is posed
as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
Problem 17.21, p. 95. The preconnected core criterion for compact sublevels is derived here. -/
theorem sublevel_preconnected {X : Type*} [TopologicalSpace X] {f : X → ℝ} {t : ℝ}
    (hk : IsCompact {x | f x ≤ t}) (hf : ContinuousOn f {x | f x ≤ t})
    {C : Set {x // f x ≤ t}} (hc : IsPreconnected C)
    (hmin : ∀ x : {x // f x ≤ t}, IsLocalMin f x.val → x ∈ C) :
    IsPreconnected {x | f x ≤ t} := by
  let : CompactSpace {x // f x ≤ t} := isCompact_iff_compactSpace.mp hk
  have cont := continuousOn_iff_continuous_domRestrict.mp hf
  rw [isPreconnected_iff_preconnectedSpace, preconnectedSpace_iff_clopen]
  intro D hD
  by_contra! h
  obtain ⟨x, hx, hmx⟩ := localMin_in_piece hD.isClosed.isCompact hD.isOpen
    h.1 cont.continuousOn
  obtain ⟨y, hy, hmy⟩ := localMin_in_piece hD.compl.isClosed.isCompact hD.compl.isOpen
    (nonempty_compl.mpr h.2) cont.continuousOn
  obtain ⟨z, _, hz, hnz⟩ := hc D Dᶜ hD.isOpen hD.compl.isOpen (by simp)
    ⟨x, hmin x hmx, hx⟩ ⟨y, hmin y hmy, hy⟩
  exact hnz hz

/-- **Closure of balls at one center detects all local minima of distance.**
In a metric space, every positive-radius open ball about $c$ has the corresponding closed ball
as its closure if and only if the distance to $c$ has no local minimum away from $c$.

Source: Connectedness of balls under the closure condition in compact metric spaces is posed
as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
Problem 17.21, p. 95. The characterization at a single center is derived here. -/
theorem closure_iff {X : Type*} [MetricSpace X] (c : X) :
    (∀ r : ℝ, 0 < r → closure (ball c r) = closedBall c r) ↔
      ∀ x : X, IsLocalMin (fun y ↦ dist y c) x → x = c := by
  constructor
  · intro h x hm
    by_contra hx
    have mem : x ∈ closure (ball c (dist x c)) := by
      rw [h _ (dist_pos.mpr hx)]; exact mem_closedBall.mpr le_rfl
    exact (mem_closure_iff_frequently.mp mem)
      (hm.mono fun _ hle ↦ not_lt.mpr hle)
  · intro h r hr
    refine closure_ball_subset_closedBall.antisymm fun x hx ↦ ?_
    rcases (mem_closedBall.mp hx).lt_or_eq with hlt | hxr
    · exact subset_closure (mem_ball.mpr hlt)
    · by_contra hnot
      have he := not_frequently.mp (mt mem_closure_iff_frequently.mpr hnot)
      have eq := h x (he.mono fun _ hy ↦ hxr.le.trans (le_of_not_gt hy))
      simp [eq] at hxr
      linarith

/-- **Connected balls from closure equality at a single center.**
Suppose the closed balls about $c$ are compact and the closure of each positive-radius open
ball about $c$ is the corresponding closed ball. Every nonnegative-radius closed ball and every
positive-radius open ball about $c$ is connected.

Source: The compact metric space statement under closure equality at every center is posed as
an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
Problem 17.21, p. 95. The single-center compact-ball version is derived here. -/
theorem connected_balls {X : Type*} [MetricSpace X] (c : X)
    (hk : ∀ r : ℝ, 0 ≤ r → IsCompact (closedBall c r))
    (hr : ∀ r : ℝ, 0 < r → closure (ball c r) = closedBall c r) :
    (∀ r : ℝ, 0 ≤ r → IsConnected (closedBall c r)) ∧
      ∀ r : ℝ, 0 < r → IsConnected (ball c r) := by
  have closed : ∀ r : ℝ, 0 ≤ r → IsConnected (closedBall c r) := by
    intro r h
    let z : {x // dist x c ≤ r} := ⟨c, by simpa using h⟩
    refine ⟨⟨c, mem_closedBall_self h⟩, sublevel_preconnected (f := fun y ↦ dist y c)
      (hk r h) (continuous_id.dist continuous_const).continuousOn
      (isPreconnected_singleton (x := z)) ?_⟩
    intro x hx
    exact Subtype.ext ((closure_iff c).mp hr x hx)
  refine ⟨closed, fun r h ↦ ⟨⟨c, mem_ball_self h⟩, ?_⟩⟩
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let s := max (dist x c) (dist y c)
  exact ⟨closedBall c s, closedBall_subset_ball (max_lt (mem_ball.mp hx) (mem_ball.mp hy)),
    mem_closedBall.mpr (le_max_left ..), mem_closedBall.mpr (le_max_right ..),
    (closed s (le_trans dist_nonneg (le_max_left ..))).isPreconnected⟩

end RoundBalls
