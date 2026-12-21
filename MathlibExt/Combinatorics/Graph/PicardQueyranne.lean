/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Graph.ArcNetwork
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The Picard–Queyranne representation of all minimum source–sink cuts

Use a supplied maximum flow on a finite directed network with distinct terminals.
The cut gap is a sum of nonnegative terms. It vanishes exactly when no positive
residual step leaves the source side: both forward spare capacity and cancellation
of incoming flow matter. Strip the vertices reachable from the source and those
reaching the sink. `minimumCutIso` identifies all minimum cuts, under inclusion,
with the upper sets of the remaining strong components in forward reachability order.

`canonical_free` recovers this order from implications among minimum cuts. A cover
adds one flexible strong component. There are adapters for the library's dense and
arc-indexed networks, with exact integer certificate checks and block enumeration.
-/
namespace MathlibExt.Combinatorics.Graph.PicardQueyranne
open Finset Relation MaxFlowMinCutWanted
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Maximum flows.** Use the library's feasible real flow and its net source value.
Maximality here means greatest value among all feasible flows, not merely maximality
under a pointwise order.

Source: Picard–Queyranne, *On the structure of all minimum cuts in a network and applications* (not read; unverified); Domschke et al., [*A Short Note on Relevant Cuts*, §2, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4). -/
@[expose] public def Maximum (c : V → V → ℝ) (s t : V) (f : V → V → ℝ) :=
    IsFeasibleFlow c s t f ∧ ∀ g, IsFeasibleFlow c s t g → flowValue s g ≤ flowValue s f

/-- **Minimum cut source sides.** A candidate contains the fixed source, omits the
fixed sink and has least outgoing capacity among such candidates. Ties are retained;
this is not a global cut with freely chosen terminals.

Source: Domschke et al., [§2, Picard–Queyranne DAG, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4). -/
@[expose] public def Minimum (c : V → V → ℝ) (s t : V) (S : Finset V) :=
    IsSTCut s t S ∧ ∀ T, IsSTCut s t T → cutCapacity c S ≤ cutCapacity c T

/-- **Positive residual relation.** A step `x → y` can use spare capacity on `xy`
or cancel positive flow on `yx`. Keeping both tests matters in directed networks with
antiparallel arcs. A loop cannot cross a source side.

Source: Domschke et al., [§2, residual network of a maximum flow, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4). -/
@[expose] public def Residual (c f : V → V → ℝ) (x y : V) := f x y < c x y ∨ 0 < f y x

/-- **Forward-closed source side.** Include the source, exclude the sink, and never
leave the set by a positive residual step. This definition applies equally to a
residual relation presented on arc labels or one presented by an aggregated matrix.

Source: Domschke et al., [§2, closed sets without out-edges in the PQ-DAG, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4). -/
@[expose] public def ClosedCut (r : V → V → Prop) (s t : V) (S : Finset V) :=
    s ∈ S ∧ t ∉ S ∧ ∀ x ∈ S, ∀ y, r x y → y ∈ S

/-- **Exact primal–dual gap across a cut.** Cut capacity minus feasible flow value
is the sum of all unfilled forward capacities and all positive incoming flows across
the boundary. Each summand is nonnegative, so zero gap is a pointwise condition.

Source: Domschke et al., [§2, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4), residual-cut representation; this identity uses the library cut-flow identity. -/
public theorem cut_gap (c f : V → V → ℝ) (s t : V) (hf : IsFeasibleFlow c s t f) (S : Finset V)
    (cut : IsSTCut s t S) :
    cutCapacity c S - flowValue s f = ∑ x ∈ S, ∑ y ∈ univ \ S, (c x y - f x y + f y x) := by
  rw [cutFlow_eq s t f hf.2.2 S cut.1 cut.2]
  unfold cutCapacity; simp only [sum_add_distrib, sum_sub_distrib]; linarith
private lemma closed_of_eq {c f : V → V → ℝ} {s t : V} (hf : IsFeasibleFlow c s t f) {S :
    Finset V} (cut : IsSTCut s t S) :
    cutCapacity c S = flowValue s f ↔ ClosedCut (Residual c f) s t S := by
  let gap (x y : V) := c x y - f x y + f y x
  have nn (x y : V) : 0 ≤ gap x y := add_nonneg (sub_nonneg.mpr (hf.2.1 x y)) (hf.1 y x)
  -- A single positive crossing term would already force a strictly positive gap.
  have id := cut_gap c f s t hf S cut
  constructor
  · intro eq; refine ⟨cut.1, cut.2, ?_⟩; intro x xm y step; by_contra out
    have ym : y ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, out⟩
    have inner : gap x y ≤ ∑ z ∈ univ \ S, gap x z := single_le_sum (fun z _ => nn x z) ym
    have outer : (∑ z ∈ univ \ S, gap x z) ≤ ∑ u ∈ S, ∑ z ∈ univ \ S, gap u z :=
      single_le_sum (fun u _ => sum_nonneg (fun z _ => nn u z)) xm
    have zero : (∑ u ∈ S, ∑ z ∈ univ \ S, gap u z) = 0 := by rw [← id, eq, sub_self]
    have cap := hf.2.1 x y
    have pos := hf.1 y x; rcases step with spare | reverse <;> dsimp [gap] at * <;> linarith
  · rintro ⟨_, _, cl⟩
    apply sub_eq_zero.mp; rw [id]; apply sum_eq_zero; intro x xm; apply sum_eq_zero; intro y ym
    have no : ¬Residual c f x y := fun e => (mem_sdiff.mp ym).2 (cl x xm y e)
    have sat := le_antisymm (hf.2.1 x y) (le_of_not_gt (fun h => no (Or.inl h)))
    have zero := le_antisymm (le_of_not_gt (fun h => no (Or.inr h))) (hf.1 y x)
    rw [sat, zero, sub_self, zero_add]
private lemma optimal_eq {c f : V → V → ℝ} {s t : V} (ne : s ≠ t) (maxi : Maximum c s t f) :
    ∃ S, IsSTCut s t S ∧ cutCapacity c S = flowValue s f := by
  have pos (u v : V) := (maxi.1.1 u v).trans (maxi.1.2.1 u v)
  obtain ⟨g, hg, mg, _, S, cut, tight⟩ := max_flow_min_cut c pos s t ne
  exact ⟨S, cut, tight.symm.trans (le_antisymm (maxi.2 g hg) (mg f maxi.1))⟩

/-- **Optimal cuts are exactly closed residual source sides.** This applies to
*every* maximum flow, including those with nonzero circulations. No graph search
output, particular augmenting algorithm, or uniqueness of the flow is assumed.

Source: Domschke et al., [§2, Picard–Queyranne DAG, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4). -/
public theorem minimum_iff_closed {c f : V → V → ℝ} {s t : V} (ne : s ≠ t) (maxi :
    Maximum c s t f) (S : Finset V) :
    Minimum c s t S ↔ ClosedCut (Residual c f) s t S := by
  constructor
  · rintro ⟨cut, m⟩; obtain ⟨T, tc, eq⟩ := optimal_eq ne maxi
    exact (closed_of_eq maxi.1 cut).mp (le_antisymm ((m T tc).trans_eq eq)
      (flowValue_le_cutCapacity c s t f maxi.1 S cut))
  · intro cl
    have cut : IsSTCut s t S := ⟨cl.1, cl.2.1⟩; have eq := (closed_of_eq maxi.1 cut).mpr cl
    exact ⟨cut, fun T tc => eq ▸ flowValue_le_cutCapacity c s t f maxi.1 T tc⟩

section Relation
variable (r : V → V → Prop) (s t : V)
/-- **Residual reachability.** Permit paths of length zero. Thus the source is
always forced on its own side and the sink cannot be a free vertex.

Source: Domschke et al., [§2, residual SCC construction, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4). -/
public abbrev Reach := Relation.ReflTransGen r
omit [DecidableEq V] [Fintype V] in
private lemma stay {S : Finset V} (cl : ∀ x ∈ S, ∀ y, r x y → y ∈ S) {x y : V} (p :
    Reach r x y) (xm : x ∈ S) : y ∈ S := by
  induction p with | refl => exact xm | tail _ e ih => exact cl _ ih _ e
private noncomputable def forward (x : V) : Finset V := by classical exact univ.filter (Reach r x)
omit [DecidableEq V] in
private lemma in_fw {x y : V} : y ∈ forward r x ↔ Reach r x y := by classical simp [forward]
omit [DecidableEq V] in
private lemma fw_closed (v : V) : ∀ x ∈ forward r v, ∀ y, r x y → y ∈ forward r v :=
    fun _ m _ e => (in_fw r).mpr (((in_fw r).mp m).tail e)
omit [Fintype V] in
private lemma union_closed {S T : Finset V} (sc : ∀ x ∈ S, ∀ y, r x y → y ∈ S) (tc :
    ∀ x ∈ T, ∀ y, r x y → y ∈ T) :
    ∀ x ∈ S ∪ T, ∀ y, r x y → y ∈ S ∪ T := by
  intro x m y e; rcases mem_union.mp m with h | h
  · exact mem_union_left _ (sc x h y e)
  · exact mem_union_right _ (tc x h y e)

/-- **Forced-source and forced-sink regions.** The least candidate consists of
vertices reachable from `s`. The greatest omits exactly the vertices that reach `t`.
These are vertices in *every* minimum cut and in *some* minimum cut, respectively,
when `r` is the residual relation of a maximum flow.

Source: Domschke et al., [§2, closed sets in the PQ-DAG, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the two extrema follow by reachability. -/
public noncomputable def extremes : Finset V × Finset V := by
  classical exact (forward r s, univ.filter fun x => ¬Reach r x t)
omit [DecidableEq V] in
private lemma bounds (no : ¬Reach r s t) : ClosedCut r s t (extremes r s t).1 ∧ ClosedCut r s t
    (extremes r s t).2 := by
  classical
  refine ⟨⟨(in_fw r).mpr .refl, fun m => no ((in_fw r).mp m), fw_closed r s⟩, ?_⟩
  refine ⟨mem_filter.mpr ⟨mem_univ _, no⟩, fun m => (mem_filter.mp m).2 .refl, ?_⟩
  intro x xm y e; exact mem_filter.mpr ⟨mem_univ _, fun p => (mem_filter.mp xm).2 (p.head e)⟩
omit [DecidableEq V] in
private lemma sandwiched {S : Finset V} (h : ClosedCut r s t S) : (extremes r s t).1 ⊆ S ∧ S ⊆
    (extremes r s t).2 := by
  classical exact ⟨fun _ m => stay r h.2.2 ((in_fw r).mp m) h.1, fun _ m => mem_filter.mpr
    ⟨mem_univ _, fun p => h.2.1 (stay r h.2.2 p m)⟩⟩

/-- **Vertices outside the two terminal reachability regions.** A vertex is free if the
source cannot reach it and it cannot reach the sink in the supplied relation. For distinct
terminals and the residual relation of a maximum flow, exactly these vertices occur on
either side among minimum cuts. The definition does not validate the flow.

Source: Domschke et al., [§2, residual closure representation, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); terminal reachability identifies its free region. -/
@[expose] public def Free (x : V) := ¬Reach r s x ∧ ¬Reach r x t
private lemma principal (no : ¬Reach r s t) {x : V} (xt : ¬Reach r x t) : ClosedCut r s t
    (forward r s ∪ forward r x) :=
  ⟨mem_union_left _ ((in_fw r).mpr .refl), fun m => (mem_union.mp m).elim (fun h => no
    ((in_fw r).mp h)) (fun h => xt ((in_fw r).mp h)), union_closed r (fw_closed r s)
      (fw_closed r x)⟩
omit [DecidableEq V] [Fintype V] in
private lemma implies_iff [Finite V] (no : ¬Reach r s t) {x y : V} (notOut : ¬Reach r x t)
    (notIn : ¬Reach r s y) :
    Reach r x y ↔ ∀ S, ClosedCut r s t S → x ∈ S → y ∈ S := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨fun re _ cl => stay r cl.2.2 re, ?_⟩
  intro all; have m := all _ (principal r s t no notOut) (mem_union_right _ ((in_fw r).mpr .refl))
  exact (in_fw r).mp ((mem_union.mp m).resolve_left (fun h => notIn ((in_fw r).mp h)))
end Relation

/-- **Residual path certificate for flow maximality.** For a feasible flow,
being maximum is equivalent to the absence of a residual source-to-sink path. When
there is no path, the forward-reachable set is a cut attaining the flow value.

Source: Domschke et al., [§2, residual network formulation, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the certificate uses max-flow/min-cut. -/
public theorem maximum_iff_no_path {c f : V → V → ℝ} {s t : V} (ne : s ≠ t) (feasible :
    IsFeasibleFlow c s t f) :
    Maximum c s t f ↔ ¬Reach (Residual c f) s t := by
  constructor
  · intro max
    obtain ⟨S, cut, eq⟩ := optimal_eq ne max; have cl := (closed_of_eq feasible cut).mp eq
    exact fun re => cut.2 (stay _ cl.2.2 re cut.1)
  · intro no; have cl := (bounds _ s t no).1; have cut : IsSTCut s t _ := ⟨cl.1, cl.2.1⟩
    have tight := (closed_of_eq feasible cut).mpr cl
    exact ⟨feasible, fun g hg => tight ▸ flowValue_le_cutCapacity c s t g hg _ cut⟩

section Poset
variable (r : V → V → Prop) (s t : V)
/-- **A flexible strong-component label.** Label a free vertex by the set of free
vertices that reach it. Equality of labels means mutual reachability. Inclusion points
forward, so valid selections of these labels are upper sets, not lower sets.

Source: Domschke et al., [§2, contraction of the residual strong components, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); here only components outside the terminal regions are selectable. -/
@[expose] public def ancestors (x : V) : Set V := {u | Free r s t u ∧ Reach r u x}

/-- **The flexible residual condensation poset.** Only realized labels occur;
there is exactly one element per free strong component. The inherited inclusion
order is reachability, not a choice of a topological sort.

Source: Domschke et al., [§2, PQ-DAG, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4). -/
public abbrev Block := ↥(Set.range (fun x : {v // Free r s t v} => ancestors r s t x.val))

/-- **Projection to the flexible block poset.** Every free original vertex has
one label, with its position on the original vertex set retained.

Source: Domschke et al., [§2, residual SCCs, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4). -/
@[expose] public def label (x : {v // Free r s t v}) : Block r s t := ⟨_, x, rfl⟩
omit [DecidableEq V] [Fintype V] in
private lemma onto : Function.Surjective (label r s t) := by rintro ⟨c, x, rfl⟩; exact ⟨x, rfl⟩

omit [DecidableEq V] [Fintype V] in
/-- **Reachability is exactly the order on flexible blocks.** In particular
two labels agree exactly for mutually reachable vertices. A residual path connecting
free vertices cannot pass through either forced region.

Source: Domschke et al., [§2, residual SCC contraction, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4). -/
public theorem label_le_iff (x y : {v // Free r s t v}) :
    label r s t x ≤ label r s t y ↔ Reach r x.val y.val := by
  change (ancestors r s t x.val ⊆ ancestors r s t y.val) ↔ _
  exact ⟨fun h => (h (show x.val ∈ ancestors r s t x.val from
    ⟨x.prop, .refl⟩)).2, fun re _ m => ⟨m.1, m.2.trans re⟩⟩
omit [DecidableEq V] [Fintype V] in
private lemma label_eq (x y : {v // Free r s t v}) :
    label r s t x = label r s t y ↔ Reach r x.val y.val ∧ Reach r y.val x.val := by
  rw [le_antisymm_iff, label_le_iff, label_le_iff]
private def select (S : Finset V) : Set (Block r s t) := {b | ∃ x :
    {v // Free r s t v}, x.val ∈ S ∧ label r s t x = b}
private noncomputable def expand (U : Set (Block r s t)) : Finset V := by
  classical exact univ.filter (fun x => Reach r s x ∨ ∃ h : Free r s t x, label r s t ⟨x, h⟩ ∈ U)
omit [DecidableEq V] in
private lemma in_expand (U : Set (Block r s t)) (x : V) :
    x ∈ expand r s t U ↔ Reach r s x ∨ ∃ h : Free r s t x, label r s t ⟨x, h⟩ ∈ U := by
  classical simp [expand]
omit [DecidableEq V] [Fintype V] in
private lemma select_upper {S : Finset V} (cl : ClosedCut r s t S) : IsUpperSet
    (select r s t S) := by
  rintro i j le ⟨x, xm, rfl⟩; obtain ⟨y, rfl⟩ := onto r s t j
  exact ⟨y, stay r cl.2.2 ((label_le_iff r s t ..).mp le) xm, rfl⟩
omit [DecidableEq V] in
private lemma expand_closed (no : ¬Reach r s t) {U : Set (Block r s t)} (up : IsUpperSet U) :
    ClosedCut r s t (expand r s t U) := by
  refine ⟨(in_expand ..).mpr (Or.inl .refl), ?_, ?_⟩
  · intro m; rcases (in_expand ..).mp m with h | ⟨h, _⟩
    · exact no h
    · exact h.2 .refl
  · intro x xm y e; apply (in_expand ..).mpr; rcases (in_expand ..).mp xm with p | ⟨hx, b⟩
    · exact Or.inl (p.tail e)
    · by_cases sy : Reach r s y; · exact Or.inl sy
      have hy : Free r s t y := ⟨sy, fun yt => hx.2 (yt.head e)⟩
      exact Or.inr ⟨hy, up ((label_le_iff r s t ⟨x, hx⟩ ⟨y, hy⟩).mpr (.single e)) b⟩
omit [DecidableEq V] in
private lemma expand_select {S : Finset V} (cl : ClosedCut r s t S) : expand r s t
    (select r s t S) = S := by
  ext v; rw [in_expand]; constructor
  · rintro (h | ⟨hv, x, xm, eq⟩); · exact stay r cl.2.2 h cl.1
    exact stay r cl.2.2 ((label_eq r s t ..).mp eq).1 xm
  · intro m; by_cases sv : Reach r s v; · exact Or.inl sv
    have hv : Free r s t v := ⟨sv, fun vt => cl.2.1 (stay r cl.2.2 vt m)⟩
    exact Or.inr ⟨hv, ⟨v, hv⟩, m, rfl⟩
omit [DecidableEq V] in
private lemma select_expand (U : Set (Block r s t)) : select r s t (expand r s t U) = U := by
  ext c; constructor
  · rintro ⟨v, vm, rfl⟩; rcases (in_expand ..).mp vm with sv | ⟨_, b⟩
    · exact (v.prop.1 sv).elim
    · exact b
  · intro m
    obtain ⟨v, rfl⟩ := onto r s t c; exact ⟨v, (in_expand ..).mpr (Or.inr ⟨v.prop, m⟩), rfl⟩
private noncomputable def closedIso (no : ¬Reach r s t) : {S // ClosedCut r s t S} ≃o {U : Set
    (Block r s t) // IsUpperSet U} := by
  refine ⟨⟨fun S => ⟨select r s t S.val, select_upper r s t S.prop⟩, fun U => ⟨expand r s t U.val,
    expand_closed r s t no U.prop⟩, fun S => Subtype.ext (expand_select r s t S.prop),
      fun U => Subtype.ext (select_expand r s t _)⟩, ?_⟩
  intro S T; change select r s t S.val ⊆ select r s t T.val ↔ S.val ⊆ T.val; constructor
  · intro le v vm; have m : v ∈ expand r s t (select r s t S.val) := by
      rw [expand_select r s t S.prop]; exact vm
    rw [← expand_select r s t T.prop, in_expand]; rcases (in_expand ..).mp m with sv | ⟨h, b⟩
    · exact Or.inl sv
    · exact Or.inr ⟨h, le b⟩
  · rintro sub b ⟨x, xm, eq⟩; exact ⟨x, sub xm, eq⟩
end Poset

/-- **Picard–Queyranne order isomorphism for all minimum cuts.** Fix distinct source and
sink vertices and use the residual relation of a maximum feasible flow. Strip off the
forced source region and record which flexible SCCs remain. The possible selections
are exactly the upper sets of their reachability poset. Conversely an upper set gives
one source side by restoring those vertices and the forced-in region. Both orders
are inclusion, so the representation preserves meets, joins and incomparability.

Source: J.-C. Picard and M. Queyranne, *On the structure of all minimum cuts in a network and applications* (not read; unverified); Domschke et al., [§2, PQ-DAG representation, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4). -/
public noncomputable def minimumCutIso {c f : V → V → ℝ} {s t : V} (ne : s ≠ t) (maxi :
    Maximum c s t f) :
    {S : Finset V // Minimum c s t S} ≃o {U : Set (Block (Residual c f) s t) // IsUpperSet U} := by
  let e := Equiv.subtypeEquivRight (minimum_iff_closed ne maxi)
  exact (show {S // Minimum c s t S} ≃o {S // ClosedCut (Residual c f) s t S} from
    ⟨e, Iff.rfl⟩).trans (closedIso _ s t ((maximum_iff_no_path ne maxi.1).mp maxi))

/-- **Least and greatest minimum source sides.** The least contains precisely
vertices reachable from the source; the greatest contains precisely those unable
to reach the sink. Both are actual optimal cuts, not just bounds on their sizes.

Source: Domschke et al., [§2, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4), extremal closed sets of the PQ-DAG. -/
public theorem extrema_spec {c f : V → V → ℝ} {s t : V} (ne : s ≠ t) (maxi : Maximum c s t f) :
    let B := extremes (Residual c f) s t
    Minimum c s t B.1 ∧ Minimum c s t B.2 ∧ ∀ S, Minimum c s t S → B.1 ⊆ S ∧ S ⊆ B.2 := by
  let r := Residual c f; have b := bounds r s t ((maximum_iff_no_path ne maxi.1).mp maxi)
  exact ⟨(minimum_iff_closed ne maxi _).mpr b.1, (minimum_iff_closed ne maxi _).mpr b.2,
    fun S h => sandwiched r s t ((minimum_iff_closed ne maxi S).mp h)⟩

/-- **The extremal regions do not depend on the maximum flow.** Equality here is
literal equality of the vertex sets on the fixed network, not just equality of sizes.

Source: Domschke et al., [§2, use of arbitrary maximum flows, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); both sets are intrinsic extrema. -/
public theorem extrema_independent {c f g : V → V → ℝ} {s t : V} (ne : s ≠ t) (hf :
    Maximum c s t f) (hg : Maximum c s t g) : extremes (Residual c f) s t =
      extremes (Residual c g) s t := by
  have a := extrema_spec ne hf; have b := extrema_spec ne hg
  exact Prod.ext (Subset.antisymm (a.2.2 _ b.1).1 (b.2.2 _ a.1).1) (Subset.antisymm
    (b.2.2 _ a.2.1).2 (a.2.2 _ b.2.1).2)
omit [DecidableEq V] in
private lemma free_extreme (r : V → V → Prop) (s t x : V) : Free r s t x ↔ x ∉
    (extremes r s t).1 ∧ x ∈ (extremes r s t).2 := by
  classical change _ ↔ x ∉ forward r s ∧ x ∈ (univ.filter (fun v => ¬Reach r v t))
  simp only [in_fw, mem_filter, mem_univ, true_and, Free]

/-- **Free SCC order is determined by implications among minimum cuts.** For
free vertices `x,y`, reaching `y` from `x` means that every minimum source side
containing `x` contains `y`. A failed implication has an explicit separating minimum
cut: the union of the source's and `x`'s residual forward closures.

Source: Domschke et al., [§2, residual closed sets, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the implication order follows from principal closed sets. -/
public theorem reach_iff_implication {c f : V → V → ℝ} {s t x y : V} (ne : s ≠ t) (hf :
    Maximum c s t f) (fx : Free (Residual c f) s t x) (fy : Free (Residual c f) s t y) :
    Reach (Residual c f) x y ↔ ∀ S, Minimum c s t S → x ∈ S → y ∈ S := by
  simp_rw [minimum_iff_closed ne hf]
  exact implies_iff _ s t ((maximum_iff_no_path ne hf.1).mp hf) fx.2 fy.1

/-- **Maximum-flow independence of the flexible poset.** The free carrier and
its reachability relation agree for any two maximum flows. Hence so do the SCCs
and their partial order on these original labels. The claim is restricted to the
flexible region; it does not use comparisons inside forced regions.

Source: Domschke et al., [§2, arbitrary maximum flow, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the proof uses extremality and cut implications. -/
public theorem canonical_free {c f g : V → V → ℝ} {s t : V} (ne : s ≠ t) (hf : Maximum c s t f)
    (hg : Maximum c s t g) :
    (∀ v, Free (Residual c f) s t v ↔ Free (Residual c g) s t v) ∧
    ∀ x y, Free (Residual c f) s t x → Free (Residual c f) s t y → (Reach (Residual c f) x y ↔
      Reach (Residual c g) x y) := by
  have same (v : V) : Free (Residual c f) s t v ↔ Free (Residual c g) s t v := by
    rw [free_extreme, free_extreme, extrema_independent ne hf hg]
  exact ⟨same, fun x y a b => (reach_iff_implication ne hf a b).trans (reach_iff_implication ne hg
    ((same x).mp a) ((same y).mp b)).symm⟩

section Constraints
variable (r : V → V → Prop) (s t : V) (I O : Finset V)
private noncomputable def forcedBy : Finset V := by
  classical exact univ.filter (fun y => ∃ x ∈ insert s I, Reach r x y)
private lemma forced_mem {y : V} : y ∈ forcedBy r s I ↔ ∃ x ∈ insert s I, Reach r x y := by
  classical simp [forcedBy]
private lemma forced_closed : ∀ x ∈ forcedBy r s I, ∀ y, r x y → y ∈ forcedBy r s I := by
  intro x xm y e
  obtain ⟨v, vm, p⟩ := (forced_mem ..).mp xm; exact (forced_mem ..).mpr ⟨v, vm, p.tail e⟩
omit [Fintype V] in
private lemma closed_completion [Finite V] :
    (∃ S, ClosedCut r s t S ∧ I ⊆ S ∧ Disjoint S O) ↔
      ∀ x ∈ insert s I, ∀ y ∈ insert t O, ¬Reach r x y := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · rintro ⟨S, cl, i, o⟩ x xm y ym p
    have inS := stay r cl.2.2 p (insert_subset_iff.mpr ⟨cl.1, i⟩ xm)
    rcases mem_insert.mp ym with eq | om; · exact cl.2.1 (eq ▸ inS)
    exact Finset.disjoint_left.mp o inS om
  · intro no; let F := forcedBy r s I
    have take (x : V) (m : x ∈ insert s I) : x ∈ F := (forced_mem ..).mpr ⟨x, m, .refl⟩
    have omitV (y : V) (m : y ∈ insert t O) : y ∉ F := by
      intro inc; obtain ⟨x, xm, p⟩ := (forced_mem ..).mp inc; exact no x xm y m p
    exact ⟨F, ⟨take _ (mem_insert_self ..), omitV _ (mem_insert_self ..), forced_closed r s I⟩,
      fun x m => take x (mem_insert_of_mem m), Finset.disjoint_left.mpr (fun y ym yo => omitV y
        (mem_insert_of_mem yo) ym)⟩
end Constraints

/-- **Constrained minimum-cut feasibility.** Use distinct terminals and the residual network
of a maximum feasible flow. There exists a minimum source side with all required vertices included
and all excluded vertices omitted exactly when no residual path goes from the source
or a pinned-in vertex to the sink or a pinned-out one. This
also handles contradictory pins through the length-zero path.

Source: Domschke et al., [§2, closed sets without out-edges, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); this extension criterion follows by taking the least closed superset. -/
public theorem completion_iff {c f : V → V → ℝ} {s t : V} (ne : s ≠ t) (hf : Maximum c s t f)
    (I O : Finset V) :
    (∃ S, Minimum c s t S ∧ I ⊆ S ∧ Disjoint S O) ↔
      ∀ x ∈ insert s I, ∀ y ∈ insert t O, ¬Reach (Residual c f) x y := by
  simp_rw [minimum_iff_closed ne hf]; exact closed_completion _ s t I O

/-- **Lattice operations on minimum cuts.** Intersection and union of any two
minimum source sides remain minimum source sides for the same fixed terminal pair.
There is no assumption of disjoint capacities or unique optimal flow.

Source: Domschke et al., [§2, PQ-DAG closed sets, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); union and intersection are the inclusion lattice operations. -/
public theorem inter_union_minimum {c f : V → V → ℝ} {s t : V} (ne : s ≠ t) (maxi :
    Maximum c s t f) {A B : Finset V} (a : Minimum c s t A) (b : Minimum c s t B) :
    Minimum c s t (A ∩ B) ∧ Minimum c s t (A ∪ B) := by
  have ca := (minimum_iff_closed ne maxi A).mp a; have cb := (minimum_iff_closed ne maxi B).mp b
  refine ⟨(minimum_iff_closed ne maxi _).mpr ⟨mem_inter.mpr ⟨ca.1, cb.1⟩, fun m => ca.2.1
    (mem_inter.mp m).1, ?_⟩, (minimum_iff_closed ne maxi _).mpr ⟨mem_union_left _ ca.1, fun m =>
      (mem_union.mp m).elim ca.2.1 cb.2.1, union_closed _ ca.2.2 cb.2.2⟩⟩
  intro x xm y e
  exact mem_inter.mpr ⟨ca.2.2 x (mem_inter.mp xm).1 y e, cb.2.2 x (mem_inter.mp xm).2 y e⟩

/-- **Uniqueness criterion.** There is exactly one minimum source side if and
only if there are no flexible vertices. This concerns uniqueness of the cut, not
uniqueness of a feasible flow attaining its value.

Source: Domschke et al., [§2, PQ-DAG representation, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); uniqueness follows from the two extremal closed sets. -/
public theorem unique_iff_no_free {c f : V → V → ℝ} {s t : V} (ne : s ≠ t) (maxi :
    Maximum c s t f) :
    (∃! S, Minimum c s t S) ↔ ∀ x, ¬Free (Residual c f) s t x := by
  let b := extremes (Residual c f) s t; have ext := extrema_spec ne maxi
  constructor
  · intro unique x free; have eq : b.1 = b.2 := unique.unique ext.1 ext.2.1
    have h := (free_extreme ..).mp free; exact h.1 (eq ▸ h.2)
  · intro no; have eq : b.1 = b.2 := by
      apply Subset.antisymm (ext.2.2 _ ext.1).2
      intro x m; by_contra out; exact no x ((free_extreme ..).mpr ⟨out, m⟩)
    refine ⟨b.1, ext.1, fun S min => Subset.antisymm ?_ (ext.2.2 S min).1⟩
    exact eq ▸ (ext.2.2 S min).2

section ArcIDs
open ArcNetwork
variable {A : Type*} [Fintype A] [DecidableEq A] (tail head : A → V) (cap flow : A → ℝ) (s t : V)
/-- **Residual steps witnessed by actual arc IDs.** In either direction a step
must have one witnessing original label. Parallel arcs can have different slack and
antiparallel arcs supply genuine reverse residual steps.

Source: Domschke et al., [§2, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4), residual network; the arc-ID formulation is derived here with the library aggregation map. -/
@[expose] public def ArcResidual (x y : V) :=
    (∃ a, tail a = x ∧ head a = y ∧ flow a < cap a) ∨ ∃ a, tail a = y ∧ head a = x ∧ 0 < flow a

/-- **Maximum flow with labeled arcs.** Use arc feasibility and the negative
source incidence balance as in `ArcNetwork`; no assumption is made about how an
optimal arc flow splits among its parallel labels.

Source: Domschke et al., [§2, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4), arbitrary maximum flows; this definition uses the library incidence model. -/
@[expose] public def ArcMaximum :=
    IsArcFeasible tail head cap s t flow ∧ ∀ g, IsArcFeasible tail head cap s t g →
      -((incidenceMatrix tail head).mulVec g s) ≤ -((incidenceMatrix tail head).mulVec flow s)

/-- **Minimum cuts with labeled arcs.** Add up the capacities of the individual
labels leaving the candidate source side; loops never leave it.

Source: Domschke et al., [§2, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the labeled sum is the cut-capacity adapter of `ArcNetwork`. -/
@[expose] public def ArcMinimum (S : Finset V) := IsSTCut s t S ∧ ∀ T, IsSTCut s t T →
    (∑ a ∈ univ.filter (fun a => tail a ∈ S ∧ head a ∉ S), cap a) ≤
      ∑ a ∈ univ.filter (fun a => tail a ∈ T ∧ head a ∉ T), cap a
private lemma aggregate_iff (feas : IsArcFeasible tail head cap s t flow) (x y : V) :
    Residual (aggregate tail head cap) (aggregate tail head flow) x y ↔
      ArcResidual tail head cap flow x y := by
  have spare : aggregate tail head flow x y < aggregate tail head cap x y ↔ ∃ a, tail a = x ∧
    head a = y ∧ flow a < cap a := by
    rw [← sub_pos]
    unfold aggregate
    rw [← sum_sub_distrib, sum_pos_iff_of_nonneg (fun a _ => sub_nonneg.mpr (feas.2.1 a))]
    simp only [mem_filter, mem_univ, true_and, sub_pos]; grind
  have rev : 0 < aggregate tail head flow y x ↔ ∃ a, tail a = y ∧ head a = x ∧ 0 < flow a := by
    unfold aggregate
    rw [sum_pos_iff_of_nonneg (fun a _ => feas.1 a)]
    simp only [mem_filter, mem_univ, true_and]; grind
  exact or_congr spare rev
private lemma agg_max (h : ArcMaximum tail head cap flow s t) : Maximum
    (aggregate tail head cap) s t (aggregate tail head flow) := by
  have pos (a : A) := (h.1.1 a).trans (h.1.2.1 a)
  refine ⟨isFeasibleFlow_aggregate tail head cap flow s t h.1, ?_⟩; intro g hg
  -- Compare against an arbitrary dense competitor by lifting the competitor,
  -- not by assuming the given arc flow was itself a proportional lift.
  have test := h.2 _ (isArcFeasible_proportionalLift tail head cap pos g s t hg)
  rw [flowValue_proportionalLift tail head cap pos g s t hg,
    ← flowValue_aggregate_eq_neg_mulVec] at test
  exact test
private lemma arc_minimum (S : Finset V) : ArcMinimum tail head cap s t S ↔ Minimum
    (aggregate tail head cap) s t S := by
  unfold ArcMinimum Minimum; simp_rw [cutCapacity_aggregate_eq_sum_leaving]

/-- **All minimum cuts directly on an arc-indexed directed network.** Contract
the positive residual steps witnessed by actual labels of any maximum arc flow.
The free-SCC upper sets give every minimum arc-capacity source side exactly once.
Neither aggregating parallel arcs nor choosing a particular proportional lift is an
extra hypothesis on the flow supplied by the caller.

Source: Domschke et al., [§2, PQ-DAG, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the labeled network result follows by exact aggregation and lifting. -/
public noncomputable def arcMinimumCutIso (ne : s ≠ t) (maxi : ArcMaximum tail head cap flow s t) :
    {S // ArcMinimum tail head cap s t S} ≃o {U : Set (Block
      (ArcResidual tail head cap flow) s t) // IsUpperSet U} := by
  let r := ArcResidual tail head cap flow
  have eq : Residual (aggregate tail head cap) (aggregate tail head flow) = r := by
    funext x y; exact propext (aggregate_iff tail head cap flow s t maxi.1 x y)
  have max := agg_max tail head cap flow s t maxi
  have cl (S : Finset V) : ArcMinimum tail head cap s t S ↔ ClosedCut r s t S := by
    rw [arc_minimum, minimum_iff_closed ne max, eq]
  have no : ¬Reach r s t := eq ▸ (maximum_iff_no_path ne max.1).mp max
  let iso := Equiv.subtypeEquivRight cl
  exact (show {S // ArcMinimum tail head cap s t S} ≃o {S // ClosedCut r s t S} from
    ⟨iso, Iff.rfl⟩).trans (closedIso r s t no)
end ArcIDs

section Compute
variable (r : V → V → Prop) [DecidableRel r]
/-- **Bounded multi-source residual search.** Start from every vertex in the seed
set, keeping reached vertices and adding all positive residual successors each round.
This implementation is for finite decidable residual relations, including those from
natural or rational capacity/flow data.

Source: Domschke et al., [§2, residual network and PQ-DAG, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the bounded closure implementation is derived here. -/
@[expose] public def flood (seed : Finset V) : ℕ → Finset V
  | 0 => seed
  | k + 1 => let F := flood seed k
           F ∪ F.biUnion (fun x => univ.filter (r x))
private lemma flood_step (seed : Finset V) (k : ℕ) (y : V) : y ∈ flood r seed
    (k + 1) ↔ y ∈ flood r seed k ∨ ∃ x ∈ flood r seed k, r x y := by
  simp [flood]
private lemma flood_sub (seed : Finset V) (k : ℕ) : flood r seed k ⊆ flood r seed (k + 1) :=
    subset_union_left
private lemma seed_sub (seed : Finset V) (k : ℕ) : seed ⊆ flood r seed k := by
  induction k with | zero => exact Subset.rfl | succ k ih => exact ih.trans (flood_sub r seed k)
private lemma settle (seed : Finset V) (k : ℕ) : flood r seed (k + 1) = flood r seed k ∨ k ≤
    (flood r seed k).card := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    by_cases eq : flood r seed (k + 1) = flood r seed k
    · left; change flood r seed (k + 1) ∪ (flood r seed (k + 1)).biUnion _ = _; rw [eq]; exact eq
    · right
      have bound := ih.resolve_left eq
      have lt := card_lt_card (ssubset_of_subset_of_ne (flood_sub r seed k) (Ne.symm eq)); omega
private lemma sound {S : Finset V} {k : ℕ} {y : V} (m : y ∈ flood r S k) : ∃ x ∈ S, Reach r x y :=
    by
  induction k generalizing y with
  | zero => exact ⟨y, m, .refl⟩
  | succ k ih =>
    rcases (flood_step ..).mp m with old | ⟨x, xm, e⟩; · exact ih old
    obtain ⟨a, am, p⟩ := ih xm; exact ⟨a, am, p.tail e⟩

/-- **The computed residual closure is exact.** In `|V|` rounds the search reaches
precisely the vertices reachable from some seed, including by a path of length zero.

Source: Domschke et al., [§2, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the bound follows from stabilization on a finite carrier. -/
public theorem flood_iff (S : Finset V) (y : V) : y ∈ flood r S
    (Fintype.card V) ↔ ∃ x ∈ S, Reach r x y := by
  let k := Fintype.card V
  have fixed : flood r S (k + 1) = flood r S k := by
    rcases settle r S k with eq | sz; · exact eq
    have eq := eq_univ_of_card (flood r S k) (sz.antisymm' (card_le_univ _))
    exact eq_of_subset_of_card_le (flood_sub r S k) (by rw [eq]; exact card_le_univ _) |>.symm
  refine ⟨sound r, ?_⟩; rintro ⟨x, xm, p⟩; apply stay r (S := flood r S k) _ p (seed_sub r S k xm)
  intro a am b e; rw [← fixed]; exact (flood_step ..).mpr (Or.inr ⟨a, am, e⟩)
private lemma from_one (x y : V) : y ∈ flood r {x} (Fintype.card V) ↔ Reach r x y := by
  rw [flood_iff]; simp

/-- **Compute the optional SCCs as actual vertex sets.** Remove the source-reachable
and sink-reaching vertices, then group the rest by mutual reachability. Each group
is kept only once even if discovered from several starting vertices.

Source: Domschke et al., [§2, contraction to a PQ-DAG, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4). -/
@[expose] public def freeBlocks (s t : V) : Finset (Finset V) :=
  let n := Fintype.card V; let fw (x : V) := flood r {x} n
  let free := univ.filter (fun x => x ∉ fw s ∧ t ∉ fw x)
  free.image (fun x => (fw x).filter (fun y => x ∈ fw y))
private noncomputable def group (x : V) : Finset V := by
  classical exact univ.filter (fun y => Reach r x y ∧ Reach r y x)
omit [DecidableEq V] [DecidableRel r] in
private lemma in_group (x y : V) : y ∈ group r x ↔ Reach r x y ∧ Reach r y x := by
  classical simp [group]

/-- **The optional block enumeration represents SCCs exactly.** The defining
vertex is free, and membership in the returned block is mutual residual reachability.
This characterization prevents forced-in or forced-out components from appearing.

Source: Domschke et al., [§2, residual SCC construction, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4). -/
public theorem freeBlocks_iff (s t : V) (B : Finset V) :
    B ∈ freeBlocks r s t ↔ ∃ x, Free r s t x ∧ ∀ y, y ∈ B ↔ Reach r x y ∧ Reach r y x := by
  unfold freeBlocks
  simp only [mem_image, mem_filter, mem_univ, true_and, from_one]
  apply exists_congr; intro x; apply and_congr_right; intro _
  constructor
  · rintro rfl y; simp only [mem_filter, from_one]
  · intro eq; ext y; rw [eq, mem_filter, from_one, from_one]

/-- **Enumerate all cut candidates from optional blocks.** Start with the forced
source closure, try unions of entire optional SCCs, and keep successor-closed source
sides that omit the sink. This enumerates block choices, not arbitrary vertex subsets.

Source: Domschke et al., [§2, closed node sets in the PQ-DAG, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4) and [§4, enumeration, p. 8](https://arxiv.org/pdf/2410.20257v3#page=8). -/
@[expose] public def candidates (s t : V) :=
  let base := flood r {s} (Fintype.card V)
  ((freeBlocks r s t).powerset.image (fun U => base ∪ U.biUnion id)).filter (fun S =>
    s ∈ S ∧ t ∉ S ∧ ∀ x ∈ S, ∀ y, r x y → y ∈ S)

/-- **The enumeration misses no closed source side.** A closed side is the union
of its forced-in region and exactly those optional blocks it contains, so the finite
generation is complete without any prior list of minimum cuts.

Source: Domschke et al., [§2, PQ-DAG representation, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); correctness of the enumerator is derived here. -/
public theorem candidate_iff (s t : V) (S : Finset V) :
    S ∈ candidates r s t ↔ ClosedCut r s t S := by
  constructor
  · intro m; exact (mem_filter.mp m).2
  · intro cl; let U := (freeBlocks r s t).filter (fun B => B ⊆ S)
    let F := flood r {s} (Fintype.card V)
    refine mem_filter.mpr ⟨mem_image.mpr ⟨U, mem_powerset.mpr (filter_subset ..), ?_⟩, cl⟩
    change F ∪ U.biUnion id = S; apply Subset.antisymm
    · apply union_subset (fun y ym => stay r cl.2.2 ((from_one r s y).mp ym) cl.1); intro y ym
      obtain ⟨B, bm, yb⟩ := mem_biUnion.mp ym; exact (mem_filter.mp bm).2 yb
    · intro x xm; by_cases xF : x ∈ F; · exact mem_union_left _ xF
      have fr : Free r s t x := ⟨fun re => xF ((from_one r s x).mpr re), fun re => cl.2.1
        (stay r cl.2.2 re xm)⟩
      have existsB := (freeBlocks_iff r s t (group r x)).mpr ⟨x, fr, in_group r x⟩
      have sub : group r x ⊆ S := fun y ym => stay r cl.2.2 ((in_group r x y).mp ym).1 xm
      exact mem_union_right _ (mem_biUnion.mpr ⟨group r x, mem_filter.mpr ⟨existsB, sub⟩,
        (in_group r x x).mpr ⟨.refl, .refl⟩⟩)

/-- **Least completion under side constraints.** Return the residual closure of
the pinned-in vertices together with the source unless it meets an excluded vertex
or the sink. On an optimal residual network, a returned set is a minimum cut.

Source: Domschke et al., [§2, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the constrained closure query is derived here. -/
@[expose] public def complete? (s t : V) (I O : Finset V) :=
  let S := flood r (insert s I) (Fintype.card V)
  if Disjoint S (insert t O) then some S else none

/-- **Constrained result and its minimality.** The routine returns a side exactly
when it is a closed side respecting the pins and contained in every such side. Thus a
negative answer is infeasibility, not failure to find a particular certificate.

Source: Domschke et al., [§2, residual closed sets, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); correctness of the query follows from its least-closure property. -/
public theorem complete_iff (s t : V) (I O S : Finset V) : complete? r s t I O = some S ↔
    ClosedCut r s t S ∧ I ⊆ S ∧ Disjoint S O ∧ ∀ T, ClosedCut r s t T → I ⊆ T → Disjoint T O →
      S ⊆ T := by
  let A := flood r (insert s I) (Fintype.card V)
  have sub : insert s I ⊆ A := seed_sub ..
  have least {T : Finset V} (cl : ClosedCut r s t T) (i : I ⊆ T) : A ⊆ T := by
    intro y ym
    obtain ⟨x, xm, p⟩ := (flood_iff ..).mp ym
    exact stay r cl.2.2 p (insert_subset_iff.mpr ⟨cl.1, i⟩ xm)
  have closed (dj : Disjoint A (insert t O)) : ClosedCut r s t A := by
    refine ⟨sub (mem_insert_self ..), fun m => Finset.disjoint_left.mp dj m (mem_insert_self ..),
      ?_⟩
    intro x xm y e
    obtain ⟨v, vm, p⟩ := (flood_iff ..).mp xm; exact (flood_iff ..).mpr ⟨v, vm, p.tail e⟩
  unfold complete?
  dsimp only; change (if Disjoint A (insert t O) then some A else none) = some S ↔ _
  constructor
  · intro h; split_ifs at h with dj
    obtain rfl := Option.some.inj h
    exact ⟨closed dj, (subset_insert ..).trans sub, dj.mono_right (subset_insert ..),
      fun _ cl i _ => least cl i⟩
  · rintro ⟨cl, i, o, min⟩; have a := least cl i
    have dj : Disjoint A (insert t O) := by
      apply Finset.disjoint_left.mpr; intro y m k; rcases mem_insert.mp k with eq | ym
      · exact cl.2.1 (eq ▸ a m)
      · exact Finset.disjoint_left.mp o (a m) ym
    rw [ite_eq_left dj]
    exact congrArg some (Subset.antisymm a (min A (closed dj) ((subset_insert ..).trans sub)
      (dj.mono_right (subset_insert ..))))
end Compute

/-- **Covers in the minimum-cut lattice add exactly one flexible SCC.** If `A`
is strictly contained in `B`, there is no intermediate minimum cut exactly when the
new vertices constitute one free residual component. This concerns covers under
inclusion, not cuts differing by one individual vertex.

Source: Domschke et al., [§2, closed-set representation of all minimum cuts, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the cover description is derived here. -/
public theorem cover_iff_component {c f : V → V → ℝ} {s t : V} (ne : s ≠ t) (maxi :
    Maximum c s t f) {A B : Finset V} (a : Minimum c s t A) (b : Minimum c s t B) (ab : A ⊂ B) :
    (∀ U, Minimum c s t U → A ⊆ U → U ⊆ B → U = A ∨ U = B) ↔
    ∃ x, Free (Residual c f) s t x ∧ ∀ y, y ∈ B \ A ↔ Reach (Residual c f) x y ∧
      Reach (Residual c f) y x := by
  let r := Residual c f
  have ca := (minimum_iff_closed ne maxi _).mp a; have cb := (minimum_iff_closed ne maxi _).mp b
  have free {x : V} (h : x ∈ B \ A) : Free r s t x :=
    ⟨fun sx => (mem_sdiff.mp h).2 (stay r ca.2.2 sx ca.1), fun xt => cb.2.1 (stay r cb.2.2 xt
      (mem_sdiff.mp h).1)⟩
  constructor
  · intro cover; obtain ⟨x, xb, xa⟩ := exists_of_ssubset ab; have xm := mem_sdiff.mpr ⟨xb, xa⟩
    have full {z : V} (m : z ∈ B \ A) : A ∪ forward r z = B := by
      have zb := (mem_sdiff.mp m).1; have out := (mem_sdiff.mp m).2
      have sub : forward r z ⊆ B := fun v vm => stay r cb.2.2 ((in_fw r).mp vm) zb
      have no : t ∉ A ∪ forward r z := fun h => cb.2.1 (union_subset ab.subset sub h)
      have cl : ClosedCut r s t (A ∪ forward r z) :=
        ⟨mem_union_left _ ca.1, no, union_closed r ca.2.2 (fw_closed r z)⟩
      have m' := cover _ ((minimum_iff_closed ne maxi _).mpr cl) subset_union_left
        (union_subset ab.subset sub)
      exact m'.resolve_left (fun eq => out (eq ▸ mem_union_right A ((in_fw r).mpr
        (.refl : Reach r z z))))
    have reaches {x y : V} (xx : x ∈ B \ A) (yy : y ∈ B \ A) : Reach r x y := by
      have h := (mem_sdiff.mp yy).1
      rw [← full xx] at h; exact (in_fw r).mp ((mem_union.mp h).resolve_left (mem_sdiff.mp yy).2)
    refine ⟨x, free xm, fun y => ⟨fun ym => ⟨reaches xm ym, reaches ym xm⟩, ?_⟩⟩
    rintro ⟨xy, yx⟩; exact mem_sdiff.mpr ⟨stay r cb.2.2 xy xb, fun ya => xa (stay r ca.2.2 yx ya)⟩
  · rintro ⟨x, _, block⟩ U um au ub; by_cases eq : U = A; · exact Or.inl eq
    right; apply Subset.antisymm ub; intro z zb; by_cases za : z ∈ A; · exact au za
    obtain ⟨y, yu, ya⟩ := exists_of_ssubset (ssubset_of_subset_of_ne au (Ne.symm eq))
    have yx := ((block y).mp (mem_sdiff.mpr ⟨ub yu, ya⟩)).2
    have xz := ((block z).mp (mem_sdiff.mpr ⟨zb, za⟩)).1
    exact stay r ((minimum_iff_closed ne maxi _).mp um).2.2 (yx.trans xz) yu

section Natural
variable (c f : V → V → ℕ) (s t : V)
/-- **Positive residual flags on natural data.** These are exact integer
comparisons and include cancellations in the reverse direction. Casts into the real
network model preserve both tests.

Source: Domschke et al., [§2, residual graph, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); here the decidable specialization uses exact arithmetic. -/
@[expose] public def flag (x y : V) := decide (f x y < c x y ∨ 0 < f y x)
private abbrev realTable (g : V → V → ℕ) := fun x y => (g x y : ℝ)
omit [DecidableEq V] [Fintype V] in
private lemma flag_eq : Residual (realTable c) (realTable f) = (fun x y => flag c f x y = true) :=
    by
  funext x y; apply propext; rw [flag, decide_eq_true_eq]; unfold Residual realTable; norm_cast

/-- **Check a maximum-flow certificate.** Verify capacities and conservation at
nonterminals, then check that the residual closure of the source avoids the sink.
No optimizer or asserted minimum cut is needed for this Boolean check on natural-valued data.

Source: Domschke et al., [§2, residual graph of a maximum flow, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); this finite certificate checker uses the no-path characterization. -/
@[expose] public def checkFlow := decide ((∀ x y, f x y ≤ c x y) ∧
    (∀ v, v ≠ s → v ≠ t → ∑ x, f x v = ∑ y, f v y) ∧
    t ∉ flood (fun x y => flag c f x y = true) {s} (Fintype.card V))

/-- **Correctness of the exact integer certificate.** Acceptance means the
cast flow is feasible and maximum among *all real* feasible flows, not just the
natural-valued inputs enumerated by a verifier.

Source: Domschke et al., [§2, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); correctness is an application of the library real-capacity duality theorem. -/
public theorem checkFlow_iff (ne : s ≠ t) : checkFlow c f s t = true ↔ Maximum (fun x y =>
    (c x y : ℝ)) s t (fun x y => (f x y : ℝ)) := by
  let C := realTable c; let F := realTable f
  have feasible : IsFeasibleFlow C s t F ↔ (∀ x y, f x y ≤ c x y) ∧ ∀ v, v ≠ s → v ≠ t →
    ∑ x, f x v = ∑ y, f v y := by
    unfold IsFeasibleFlow
    simp only [C, F, realTable, Nat.cast_nonneg, implies_true, Nat.cast_le, true_and,
      ← Nat.cast_sum, Nat.cast_inj]
  rw [checkFlow, decide_eq_true_eq, from_one, ← flag_eq]; constructor
  · rintro ⟨cap, cons, no⟩; exact (maximum_iff_no_path ne (feasible.mpr ⟨cap, cons⟩)).mpr no
  · intro max
    obtain ⟨cap, cons⟩ := feasible.mp max.1
    exact ⟨cap, cons, (maximum_iff_no_path ne max.1).mp max⟩

/-- **End-to-end enumeration for a checked maximum flow.** For integral input
the output consists exactly of all minimum cuts in the real-capacity network, still
as vertex-labeled source sides. The implementation tries subsets of the free blocks;
it does not claim polynomial total time when there are exponentially many answers.

Source: Domschke et al., [§2, p. 4 and §4, p. 8](https://arxiv.org/pdf/2410.20257v3#page=4); this executable specialization reuses the exact residual certificate. -/
public theorem checked_cuts (ne : s ≠ t) (ok : checkFlow c f s t = true) (S : Finset V) :
    S ∈ candidates (fun x y => flag c f x y = true) s t ↔
      Minimum (fun x y => (c x y : ℝ)) s t S := by
  rw [candidate_iff, ← flag_eq]
  exact (minimum_iff_closed ne ((checkFlow_iff c f s t ne).mp ok) S).symm
end Natural

section ArcCertificate
open ArcNetwork
variable {A : Type*} [Fintype A] [DecidableEq A] (tail head : A → V) (cap flow : A → ℝ) (s t : V)

/-- **Arc-optimality and residual nonreachability.** Given a feasible flow on
the labeled arcs, it is maximum iff the arc-witnessed residual relation cannot reach
the sink from the source. In particular loops of positive flow do not affect this test.

Source: Domschke et al., [§2, residual network and PQ-DAG, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the equivalence uses the library arc incidence and dense adapters. -/
public theorem arcMaximum_iff (ne : s ≠ t) (h : IsArcFeasible tail head cap s t flow) :
    ArcMaximum tail head cap flow s t ↔ ¬Reach (ArcResidual tail head cap flow) s t := by
  let C := aggregate tail head cap; let F := aggregate tail head flow
  have eq : ArcResidual tail head cap flow = Residual C F := by
    funext x y; exact propext (aggregate_iff tail head cap flow s t h x y).symm
  rw [eq, ← maximum_iff_no_path ne (isFeasibleFlow_aggregate tail head cap flow s t h)]
  refine ⟨agg_max tail head cap flow s t, ?_⟩; intro max; refine ⟨h, fun g hg => ?_⟩
  rw [← flowValue_aggregate_eq_neg_mulVec, ← flowValue_aggregate_eq_neg_mulVec]
  exact max.2 _ (isFeasibleFlow_aggregate tail head cap g s t hg)

/-- **All labeled-network minimum cuts are closed for the arc-ID relation.** This
pointwise version of the order isomorphism can verify a concrete source side without
constructing the poset explicitly.

Source: Domschke et al., [§2, PQ-DAG closed sets, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the individual residual witnesses include reverse labels. -/
public theorem arcMinimum_iff (ne : s ≠ t) (h : ArcMaximum tail head cap flow s t) (S :
    Finset V) : ArcMinimum tail head cap s t S ↔ ClosedCut
      (ArcResidual tail head cap flow) s t S := by
  rw [arc_minimum, minimum_iff_closed ne (agg_max tail head cap flow s t h)]
  have eq : Residual (aggregate tail head cap) (aggregate tail head flow) =
    ArcResidual tail head cap flow := by
    funext x y; exact propext (aggregate_iff tail head cap flow s t h.1 x y)
  rw [eq]
variable (u g : A → ℕ)
/-- **Compute residual incidence on individual natural-valued arc labels.**
A step needs one suitable label, whether it uses unsent capacity or sends positive
flow backwards. Oppositely directed and parallel labels need no deduplication.

Source: Domschke et al., [§2, residual network, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the finite arc-label implementation is derived here. -/
@[expose] public def arcFlag (x y : V) := decide
    ((∃ a, tail a = x ∧ head a = y ∧ g a < u a) ∨ ∃ a, tail a = y ∧ head a = x ∧ 0 < g a)
omit [DecidableEq A] [Fintype V] in
private lemma af_eq : ArcResidual tail head (fun a => (u a : ℝ)) (fun a => (g a : ℝ)) =
    (fun x y => arcFlag tail head u g x y = true) := by
  funext x y; apply propext; rw [arcFlag, decide_eq_true_eq]; simp [ArcResidual]

/-- **Maximum-flow checker for a finite multigraph.** Test the bounds on each
individual label, the total incoming and outgoing flows at nonterminals, and the
absence of a residual augmenting path.

Source: Domschke et al., [§2, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the executable check is derived using the arc-ID formulation. -/
@[expose] public def checkArcFlow := decide ((∀ a, g a ≤ u a) ∧ (∀ v, v ≠ s → v ≠ t →
    (∑ a ∈ univ.filter (fun e => head e = v), g a) = ∑ a ∈ univ.filter (fun e => tail e =
      v), g a) ∧ t ∉ flood (fun x y => arcFlag tail head u g x y = true) {s} (Fintype.card V))

/-- **The labeled checker certifies real-flow optimality.** A successful integer
certificate identifies a maximum flow in the original real arc model, including for
empty arc classes, loops and networks with several optimal ways to split flows.

Source: Domschke et al., [§2, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); correctness uses conservation in the library incidence matrix. -/
public theorem checkArcFlow_iff (ne : s ≠ t) :
    checkArcFlow tail head s t u g = true ↔ ArcMaximum tail head (fun a => (u a : ℝ)) (fun a =>
      (g a : ℝ)) s t := by
  let C (a : A) := (u a : ℝ); let F (a : A) := (g a : ℝ)
  have feasible : IsArcFeasible tail head C s t F ↔ (∀ a, g a ≤ u a) ∧ (∀ v, v ≠ s → v ≠ t →
    (∑ a ∈ univ.filter (fun e => head e = v), g a) = ∑ a ∈ univ.filter (fun e => tail e =
      v), g a) := by
    unfold IsArcFeasible
    simp only [C, F, Nat.cast_nonneg, implies_true, true_and, Nat.cast_le, incidence_mulVec,
      sub_eq_zero, ← Nat.cast_sum, Nat.cast_inj]
  rw [checkArcFlow, decide_eq_true_eq, from_one, ← af_eq]; constructor
  · rintro ⟨cap, cons, no⟩
    exact (arcMaximum_iff tail head C F s t ne (feasible.mpr ⟨cap, cons⟩)).mpr no
  · intro h
    obtain ⟨cap, cons⟩ := feasible.mp h.1
    exact ⟨cap, cons, (arcMaximum_iff tail head C F s t ne h.1).mp h⟩

omit [DecidableEq A] in
/-- **Enumeration for a certified arc-indexed flow.** The returned source sides
are *all* optimum cuts with capacity counted over individual labels. Labels may
coincide at both ends without being identified in the capacity or validity test.

Source: Domschke et al., [§2, p. 4 and §4, p. 8](https://arxiv.org/pdf/2410.20257v3#page=4); the executable specialization is derived here. -/
public theorem checked_arc_cuts (ne : s ≠ t) (h : checkArcFlow tail head s t u g = true) (S :
    Finset V) :
    S ∈ candidates (fun x y => arcFlag tail head u g x y = true) s t ↔
      ArcMinimum tail head (fun a => (u a : ℝ)) s t S := by
  classical
  rw [candidate_iff, ← af_eq]
  exact (arcMinimum_iff tail head _ _ s t ne ((checkArcFlow_iff tail head s t u g ne).mp h) S).symm
end ArcCertificate

omit [Fintype V] [DecidableEq V] in
/-- **Deleting the two forced regions preserves paths between free vertices.**
Full residual reachability restricted to free endpoints agrees with reachability in
the induced free subgraph. An intermediate vertex cannot be source-reachable if its
free destination is not; it cannot reach the sink if its free starting point does not.

Source: Domschke et al., [§2, residual strong components, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); this restriction justifies computing the flexible poset separately. -/
public theorem free_reach_iff (r : V → V → Prop) (s t : V) (x y : {v // Free r s t v}) :
    Reach r x.val y.val ↔ Reach (fun a b : {v // Free r s t v} => r a.val b.val) x y := by
  constructor
  · intro p
    have lift {u v : V} (path : Reach r u v) (hu : Free r s t u) (hv : Free r s t v) : Reach
      (fun a b : {v // Free r s t v} => r a.val b.val) ⟨u, hu⟩ ⟨v, hv⟩ := by
      induction path with
      | refl => exact .refl
      | @tail a b old edge ih =>
        have mid : Free r s t a := ⟨fun sa => hv.1 (sa.tail edge), fun at' => hu.2 (old.trans at')⟩
        exact (ih mid).tail (show r a b from edge)
    exact lift p x.prop y.prop
  · exact ReflTransGen.lift Subtype.val (fun _ _ e => e) _ _

/-- **Exact count of minimum source sides.** It is the number of successor-closed
subsets of the flexible residual poset. Optional vertices in the same component
cannot be chosen independently, and an order implication rules out some block subsets.

Source: Domschke et al., [§2, PQ-DAG, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); this counts the order isomorphism, not all subsets of arbitrary vertices. -/
public theorem number_minimum {c f : V → V → ℝ} {s t : V} (ne : s ≠ t) (maxi : Maximum c s t f) :
    Nat.card {S : Finset V // Minimum c s t S} = Nat.card {U : Set (Block
      (Residual c f) s t) // IsUpperSet U} := Nat.card_congr (minimumCutIso ne maxi).toEquiv

/-- **The flexible SCC vertex sets themselves are independent of the maximum flow.**
For two maximum flows, the flexible SCC containing a given free vertex has exactly
the same members on the original vertex set. The conclusion does not compare arbitrary
residual adjacency matrices or internal SCCs of forced regions.

Source: Domschke et al., [§2, arbitrary maximum flow, p. 4](https://arxiv.org/pdf/2410.20257v3#page=4); the intrinsic cut implications give this labeled form. -/
public theorem free_component_independent {c f g : V → V → ℝ} {s t x : V} (ne : s ≠ t) (hf :
    Maximum c s t f) (hg : Maximum c s t g) (fx : Free (Residual c f) s t x) :
    {y | Reach (Residual c f) x y ∧ Reach (Residual c f) y x} = {y | Reach (Residual c g) x y ∧
      Reach (Residual c g) y x} := by
  have canonical := canonical_free ne hf hg
  have lift {r : V → V → Prop} {y : V} (hx : Free r s t x) (xy : Reach r x y)
    (yx : Reach r y x) : Free r s t y := ⟨fun sy => hx.1 (sy.trans yx), fun yt => hx.2
      (xy.trans yt)⟩
  ext y; constructor
  · rintro ⟨xy, yx⟩; have fy := lift fx xy yx
    exact ⟨(canonical.2 x y fx fy).mp xy, (canonical.2 y x fy fx).mp yx⟩
  · rintro ⟨xy, yx⟩; have fy := (canonical.1 y).mpr (lift ((canonical.1 x).mp fx) xy yx)
    exact ⟨(canonical.2 x y fx fy).mpr xy, (canonical.2 y x fy fx).mpr yx⟩

end MathlibExt.Combinatorics.Graph.PicardQueyranne
