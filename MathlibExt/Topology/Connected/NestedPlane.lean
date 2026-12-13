/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.Constructions
import MathlibExt.Topology.Connected.Frontier
import Mathlib.Tactic

/-! # Closed connected stages whose connecting parts escape to infinity -/

public section
open Set Metric Bornology Topology
namespace NestedPlane

-- Isolate a component inside a compact slice, without assuming it is relatively open.
private lemma clopen_inside {Z : Type*} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    (x : Z) {O : Set Z} (ho : IsOpen O) (sub : connectedComponent x ⊆ O) :
    ∃ D : Set Z, IsClopen D ∧ x ∈ D ∧ D ⊆ O := by
  classical
  let I := {s : Set Z // IsClopen s ∧ x ∈ s}
  have dis : Disjoint Oᶜ (⋂ i : I, (i.val : Set Z)) := by
    rw [← connectedComponent_eq_iInter_isClopen x]
    exact disjoint_left.mpr fun z hz hm => hz (sub hm)
  obtain ⟨t, ht⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun i : I => i.val) (fun i => i.property.1.isClosed) dis
  refine ⟨⋂ i ∈ t, (i : I).val, isClopen_biInter_finset (fun (i : I) _ => i.property.1), ?_, ?_⟩
  · exact mem_iInter₂.mpr fun i _ => i.property.2
  · intro z hz; by_contra hout; exact disjoint_left.mp ht hout hz

private lemma barrier {X : Type*} [MetricSpace X] [ProperSpace X] {A : Set X} (hA : IsClosed A)
    {x y : X} (hx : x ∈ A) (hb : IsBounded (connectedComponentIn A x))
    (hy : y ∉ connectedComponentIn A x) :
    ∃ U : Set X, x ∈ U ∧ y ∉ U ∧ IsCompact (frontier U) ∧ Disjoint (frontier U) A := by
  obtain ⟨r, hr⟩ := hb.subset_ball x
  let K := A ∩ closedBall x r
  have hk : IsCompact K := (isCompact_closedBall x r).inter_left hA
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let z : K := ⟨x, hx, ball_subset_closedBall (hr (mem_connectedComponentIn hx))⟩
  let O := ball x r \ {y}
  have ho : IsOpen O := isOpen_ball.sdiff isClosed_singleton
  have inc : connectedComponent z ⊆ (Subtype.val : K → X) ⁻¹' O := by
    intro a ha
    have hm : a.val ∈ connectedComponentIn K x :=
      connectedComponentIn_eq_image z.property ▸ mem_image_of_mem Subtype.val ha
    have hm' := connectedComponentIn_mono x (inter_subset_left : K ⊆ A) hm
    exact ⟨hr hm', fun e => hy (e ▸ hm')⟩
  obtain ⟨D, hD, hz, sub⟩ := clopen_inside z (ho.preimage continuous_subtype_val) inc
  -- Separate the two compact pieces of the slice inside the ambient metric space.
  let L := (Subtype.val : K → X) '' D
  let M := (Subtype.val : K → X) '' Dᶜ
  have hL : IsCompact L := hD.isClosed.isCompact.image continuous_subtype_val
  have hM : IsClosed M := (hD.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have good : L ⊆ O \ M := by
    rintro _ ⟨a, ha, rfl⟩; refine ⟨sub ha, ?_⟩
    rintro ⟨b, hb', eq⟩; exact hb' (Subtype.ext eq ▸ ha)
  obtain ⟨U, op, inU, clU⟩ := hL.exists_isOpen_closure_subset ((ho.sdiff hM).mem_nhdsSet.mpr good)
  refine ⟨U, inU ⟨z, hz, rfl⟩, fun hyU => (clU (subset_closure hyU)).1.2 rfl, ?_, ?_⟩
  · exact (isCompact_closedBall x r).of_isClosed_subset isClosed_frontier
      (fun _ hp => ball_subset_closedBall (clU (frontier_subset_closure hp)).1.1)
  · refine disjoint_left.mpr fun p hp ha => ?_
    have hcl := clU (frontier_subset_closure hp)
    let a : K := ⟨p, ha, ball_subset_closedBall hcl.1.1⟩
    have hd : a ∈ D := by by_contra miss; exact hcl.2 ⟨a, miss, rfl⟩
    exact hp.2 (op.interior_eq.symm ▸ inU ⟨a, hd, rfl⟩)

/-- **A bounded component forces a nested intersection to be connected.**
Let $A$ be the intersection of a decreasing sequence of nonempty closed connected subsets of
a proper metric space (closed balls are compact). If the component of some point of $A$ is
bounded, then $A$ is connected. The stages need not be bounded.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§12, Problem 12.20, p. 69. The problem concerns the plane and does not give this obstruction. -/
theorem connected_of_bounded_component {X : Type*} [MetricSpace X] [ProperSpace X]
    {F : ℕ → Set X} (anti : Antitone F) (closed : ∀ n, IsClosed (F n))
    (conn : ∀ n, IsConnected (F n)) {x : X} (hx : x ∈ ⋂ n, F n)
    (hb : IsBounded (connectedComponentIn (⋂ n, F n) x)) : IsConnected (⋂ n, F n) := by
  let A := ⋂ n, F n
  have eq : A = connectedComponentIn A x := by
    refine Subset.antisymm ?_ (connectedComponentIn_subset A x)
    intro y hy; by_contra miss
    obtain ⟨U, hxu, hyu, hc, dis⟩ := barrier (isClosed_iInter closed) hx hb miss
    obtain ⟨n, hn⟩ := hc.elim_directed_family_closed F closed dis anti.directed_ge
    obtain ⟨p, hpn, hpf⟩ := (conn n).isPreconnected.inter_frontier_nonempty_of_inter_compl
      ⟨x, mem_iInter.mp hx n, hxu⟩ ⟨y, mem_iInter.mp hy n, hyu⟩
    exact disjoint_left.mp hn hpf hpn
  change IsConnected A; rw [eq]; exact isConnected_connectedComponentIn_iff.mpr hx

private def exterior (r : ℝ) : Set (ℝ × ℝ) := (ball 0 r)ᶜ

-- The product metric has square balls; the four closed half-planes meet around the square.
private lemma exterior_connected (r : ℝ) : IsConnected (exterior r) := by
  let L : Set (ℝ × ℝ) := Iic (-r) ×ˢ univ
  let T : Set (ℝ × ℝ) := univ ×ˢ Ici r
  let R : Set (ℝ × ℝ) := Ici r ×ˢ univ
  let B : Set (ℝ × ℝ) := univ ×ˢ Iic (-r)
  have e : exterior r = ((L ∪ T) ∪ R) ∪ B := by
    ext ⟨x, y⟩; change ¬ dist (x, y) 0 < r ↔ _
    rw [dist_zero_right, Prod.norm_def]; simp only [Real.norm_eq_abs, not_lt, le_max_iff]
    change r ≤ |x| ∨ r ≤ |y| ↔ ((x ≤ -r ∧ True ∨ True ∧ r ≤ y) ∨ r ≤ x ∧ True) ∨ True ∧ y ≤ -r
    simp [le_abs]; grind
  rw [e]
  have lt : IsConnected (L ∪ T) := (isConnected_Iic.prod isConnected_univ).union
    ⟨(-r, r), ⟨le_rfl, trivial⟩, ⟨trivial, le_rfl⟩⟩ (isConnected_univ.prod isConnected_Ici)
  have ltr : IsConnected ((L ∪ T) ∪ R) := lt.union
    ⟨(r, r), Or.inr ⟨trivial, le_rfl⟩, ⟨le_rfl, trivial⟩⟩ (isConnected_Ici.prod isConnected_univ)
  exact ltr.union ⟨(r, -r), Or.inr ⟨le_rfl, trivial⟩, ⟨trivial, le_rfl⟩⟩
    (isConnected_univ.prod isConnected_Iic)

private lemma attach_exterior {A : Set (ℝ × ℝ)}
    (hu : ∀ x ∈ A, ¬ IsBounded (connectedComponentIn A x))
    (r : ℝ) : IsConnected (A ∪ exterior r) := by
  let E := exterior r
  obtain ⟨p, hp⟩ := (exterior_connected r).nonempty
  refine ⟨⟨p, Or.inr hp⟩, isPreconnected_of_forall p ?_⟩
  intro x hx
  rcases hx with ha | he
  · let C := connectedComponentIn A x
    have meet : (C ∩ E).Nonempty := by
      by_contra h
      apply hu x ha; refine (isBounded_ball (x := (0 : ℝ × ℝ)) (r := r)).subset ?_
      intro z hz; by_contra hm; exact h ⟨z, hz, hm⟩
    exact ⟨C ∪ E, union_subset_union_left _ (connectedComponentIn_subset A x), Or.inr hp,
      Or.inl (mem_connectedComponentIn ha), (IsPreconnected.union' meet
        isPreconnected_connectedComponentIn (exterior_connected r).isPreconnected)⟩
  · exact ⟨E, subset_union_right, hp, he, (exterior_connected r).isPreconnected⟩

/-- **Closed plane sets representable as decreasing intersections of closed connected sets.**
A closed subset $A$ of the real plane is the intersection of a nonincreasing sequence of
nonempty closed connected sets if and only if $A$ is connected or every connected component
of $A$ is unbounded. In particular, the empty set is allowed by the unbounded-component
alternative. Connected sets here are required to be nonempty.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§12, Problem 12.20, p. 69, which asks about connectedness rather than representability. -/
theorem representable_iff {A : Set (ℝ × ℝ)} (closed : IsClosed A) :
    (∃ F : ℕ → Set (ℝ × ℝ), Antitone F ∧ (∀ n, IsClosed (F n) ∧ IsConnected (F n)) ∧
      (⋂ n, F n) = A) ↔ IsConnected A ∨ ∀ x ∈ A, ¬ IsBounded (connectedComponentIn A x) := by
  constructor
  · rintro ⟨F, anti, good, rfl⟩; by_cases hc : IsConnected (⋂ n, F n)
    · exact Or.inl hc
    · exact Or.inr fun _ hx hb => hc (connected_of_bounded_component anti
        (fun n => (good n).1) (fun n => (good n).2) hx hb)
  · rintro (con | hu)
    · exact ⟨fun _ : ℕ => A, antitone_const, fun _ => ⟨closed, con⟩, iInter_const _⟩
    · refine ⟨fun n => A ∪ exterior n, fun m n h => union_subset_union_right _
        (compl_subset_compl.mpr (ball_subset_ball (by exact_mod_cast h))),
        fun n => ⟨closed.union isOpen_ball.isClosed_compl, attach_exterior hu n⟩, ?_⟩
      ext x; constructor
      · intro hx; obtain ⟨n, hn⟩ := exists_nat_gt (dist x 0)
        exact (mem_iInter.mp hx n).resolve_right (fun h => h hn)
      · intro h; exact mem_iInter.mpr fun _ => Or.inl h

/-- **Two parallel lines with a bridge receding to infinity.**
At stage $n\ge0$, take the lines $y=-1$ and $y=1$ in the real plane together with the closed
half-strip $[n,\infty)\times[-1,1]$.

Source: Derived here for the question in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§12, Problem 12.20, p. 69. The nearby drawing shows a ladder with two rails and discrete
rungs; the filled half-strip stages are the construction used here. -/
@[expose]
def bridge (n : ℕ) : Set (ℝ × ℝ) :=
  (univ ×ˢ {(-1 : ℝ)}) ∪ ((Ici (n : ℝ) ×ˢ Icc (-1) 1) ∪ (univ ×ˢ {(1 : ℝ)}))

/-- **Nested closed path-connected plane sets can have disconnected intersection.**
For each $n\ge0$ take both horizontal lines at heights $-1$ and $1$ together with the half-strip
$[n,\infty)\times[-1,1]$. These stages are decreasing, closed and path connected. Their
intersection consists of the two whole lines and is not connected.

Source: The question whether a decreasing intersection of closed connected plane sets must be
connected is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§12, Problem 12.20, p. 69. The page shows a two-rail ladder. The filled half-strip stages and
calculation of their intersection are derived here. -/
theorem bridge_intersection : Antitone bridge ∧ (∀ n, IsClosed (bridge n) ∧
    IsPathConnected (bridge n)) ∧ (⋂ n, bridge n) = univ ×ˢ ({-1, 1} : Set ℝ) ∧
    ¬ IsConnected (⋂ n, bridge n) := by
  have eq : (⋂ n, bridge n) = univ ×ˢ ({-1, 1} : Set ℝ) := by
    ext p; constructor
    · intro h; obtain ⟨n, hn⟩ := exists_nat_gt p.1
      rcases mem_iInter.mp h n with lo | mid | hi
      · exact ⟨trivial, Or.inl lo.2⟩
      · exact (not_le.mpr hn mid.1).elim
      · exact ⟨trivial, Or.inr hi.2⟩
    · rintro ⟨_, lo | hi⟩; exacts [mem_iInter.mpr fun _ => Or.inl ⟨trivial, lo⟩,
        mem_iInter.mpr fun _ => Or.inr (Or.inr ⟨trivial, hi⟩)]
  refine ⟨?_, ?_, eq, ?_⟩
  · intro m n h; exact union_subset_union_right _ (union_subset_union_left _
      (prod_mono (Ici_subset_Ici.mpr (by exact_mod_cast h)) Subset.rfl))
  · intro n
    refine ⟨(isClosed_univ.prod isClosed_singleton).union
      ((isClosed_Ici.prod isClosed_Icc).union (isClosed_univ.prod isClosed_singleton)), ?_⟩
    have strip := ((convex_Ici (n : ℝ)).isPathConnected nonempty_Ici).prod
      ((convex_Icc (-1 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
    exact (isPathConnected_univ.prod (isPathConnected_singleton (-1 : ℝ))).union
      (strip.union (isPathConnected_univ.prod (isPathConnected_singleton 1))
        ⟨(n, 1), ⟨le_rfl, by norm_num⟩, trivial, rfl⟩)
      ⟨(n, -1), ⟨trivial, rfl⟩, Or.inl ⟨le_rfl, by norm_num⟩⟩
  · rw [eq]; intro hc
    have hd := (hc.isPreconnected.image Prod.snd continuous_snd.continuousOn).ordConnected
    have low : (-1 : ℝ) ∈ Prod.snd '' (univ ×ˢ ({-1, 1} : Set ℝ) : Set (ℝ × ℝ)) :=
      ⟨(0, -1), ⟨trivial, Or.inl rfl⟩, rfl⟩
    have high : (1 : ℝ) ∈ Prod.snd '' (univ ×ˢ ({-1, 1} : Set ℝ) : Set (ℝ × ℝ)) :=
      ⟨(0, 1), ⟨trivial, Or.inr rfl⟩, rfl⟩
    obtain ⟨p, hp, he⟩ := hd.out low high (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
    have : p.2 ∈ ({-1, 1} : Set ℝ) := hp.2
    rw [he] at this; norm_num at this

end NestedPlane
