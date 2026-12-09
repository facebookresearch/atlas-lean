/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StronglyConnectedComponents
public import MathlibExt.Combinatorics.Graph.MinCostFlow
import MathlibExt.Combinatorics.Graph.HoffmanCirculation

/-!
# Changing a unit arc in a fixed-value flow

Take a finite directed multigraph with integer lower and upper bounds on every arc and a
feasible integral flow between distinct terminals. The arcs are labels, not pairs of vertices.
An arc with bounds $[0,1]$ then has exactly one positive residual copy. The flow on it can be
switched at fixed value if and only if its endpoints are strongly connected in the residual
graph.

Van Hoeve and Katriel, *Global Constraints*, Handbook of Constraint Programming (2006),
chapter 6 (author copy, §§7.1.2 and 7.3.2, Theorems 2 and 9), give the fixed-value circuit
criterion for unused arcs and its support interpretation. Maher, Narodytska, Quimper and
Walsh, *Flow-Based Propagators for the SEQUENCE and Related Global Constraints*, CP 2008,
arXiv:0909.4452v1, §2 and pp. 5–6, apply the zero-cost test to binary decision arcs.

We use Hoffman's cut criterion with integral selection. All capacity arithmetic keeps arc
labels. Only reachability forgets multiplicities, via the directed adjacency interface.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.UnitArcRerouting

open MathlibExt.Combinatorics.Graph.ArcNetwork
open MinCostFlow StronglyConnectedComponents

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Net integer inflow: incoming flow minus outgoing flow. A loop occurs in both sums. -/
def netIn (tail head : E → V) (f : E → ℤ) (v : V) : ℤ :=
  (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) -
    ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e

/-- The value is the net outflow at the source, including the subtraction of incoming flow. -/
def flowValue (tail head : E → V) (f : E → ℤ) (source : V) : ℤ := -netIn tail head f source

/-- An integral flow between distinct terminals `s` and `t` respects nonnegative lower bounds
and upper bounds, and conserves flow at each vertex other than the two terminals. -/
structure Feasible (tail head : E → V) (d c : E → ℤ) (s t : V) (f : E → ℤ) : Prop where
  distinct : s ≠ t
  nonneg : ∀ e, 0 ≤ d e
  lower : d ≤ f
  upper : f ≤ c
  conserve : ∀ v, v ≠ s → v ≠ t → netIn tail head f v = 0

/-- Ordered adjacency of the positive, signed residual copies. The vertex order is immaterial
for reachability. Separate labels can give repeated entries in an adjacency list. -/
noncomputable def residualGraph (tail head : E → V) (d c f : E → ℤ) : DirectedAdjacency V := by
  classical
  let arcs := ResidualArc (fun e => (d e : ℝ)) (fun e => (c e : ℝ)) (fun e => (f e : ℝ))
  exact {
    vertices := (Finset.univ : Finset V).toList
    vertices_nodup := Finset.nodup_toList _
    vertices_complete := by simp
    adjacency := fun v => (((Finset.univ : Finset arcs).toList.filter fun r =>
      r.tail tail head = v).map fun r => r.head tail head) }

/-- Every edge of the residual adjacency graph is witnessed by a particular positive
forward or backward copy with the indicated endpoints, and conversely. -/
theorem edge_iff_residualArc (tail head : E → V) (d c f : E → ℤ) (u v : V) :
    (residualGraph tail head d c f).Edge u v ↔
      ∃ r : ResidualArc (fun e => (d e : ℝ)) (fun e => (c e : ℝ)) (fun e => (f e : ℝ)),
        r.tail tail head = u ∧ r.head tail head = v := by
  classical
  simp [DirectedAdjacency.Edge, residualGraph]

variable {tail head : E → V} {d c f g : E → ℤ} {s t : V}

private theorem edge_iff_step {u v : V} :
    (residualGraph tail head d c f).Edge u v ↔
      (∃ e, f e < c e ∧ tail e = u ∧ head e = v) ∨
      (∃ e, d e < f e ∧ head e = u ∧ tail e = v) := by
  rw [edge_iff_residualArc]
  constructor
  · rintro ⟨⟨e | e, h⟩, h₁, h₂⟩
    · exact Or.inl ⟨e, by simpa using h, h₁, h₂⟩
    · exact Or.inr ⟨e, by simpa using h, h₁, h₂⟩
  · rintro (⟨e, h, rfl, rfl⟩ | ⟨e, h, rfl, rfl⟩)
    · exact ⟨⟨.inl e, by simpa using h⟩, rfl, rfl⟩
    · exact ⟨⟨.inr e, by simpa using h⟩, rfl, rfl⟩

private theorem incidence_cast (tail head : E → V) (f : E → ℤ) (v : V) :
    letI := Classical.decEq E
    (incidenceMatrix tail head).mulVec (fun e => (f e : ℝ)) v = (netIn tail head f v : ℝ) := by
  classical
  rw [incidence_mulVec]
  simp [netIn]

private theorem sum_netIn (tail head : E → V) (f : E → ℤ) :
    ∑ v, netIn tail head f v = 0 := by
  classical
  have h := sum_incidenceMatrix_mulVec_eq_zero tail head (fun e => (f e : ℝ))
  simp_rw [incidence_cast] at h
  exact_mod_cast h

omit [Fintype V] in
private theorem balances_eq [Finite V] (hf : Feasible tail head d c s t f)
    (hg : Feasible tail head d c s t g) (hv : flowValue tail head g s = flowValue tail head f s) :
    netIn tail head g = netIn tail head f := by
  let _ := Fintype.ofFinite V
  have hoff (v : V) (ht : v ≠ t) : netIn tail head g v = netIn tail head f v := by
    by_cases hs : v = s
    · simpa [flowValue, hs] using hv
    · rw [hg.conserve v hs ht, hf.conserve v hs ht]
  funext v
  by_cases h : v = t
  · subst v
    have he := Finset.sum_congr (s₁ := Finset.univ.erase t) rfl
      (fun u hu => hoff u (Finset.ne_of_mem_erase hu))
    have hg' := Finset.sum_erase_add (Finset.univ : Finset V) (netIn tail head g)
      (Finset.mem_univ t)
    have hf' := Finset.sum_erase_add (Finset.univ : Finset V) (netIn tail head f)
      (Finset.mem_univ t)
    rw [sum_netIn] at hg' hf'
    rw [he] at hg'
    exact add_left_cancel (hg'.trans hf'.symm)
  · exact hoff v h

private def slack (tail head : E → V) (d c f : E → ℤ) (X : Finset V) : ℤ :=
  (∑ e ∈ enteringArcs tail head X, (c e - f e)) +
    ∑ e ∈ leavingArcs tail head X, (f e - d e)

omit [Fintype V] in
private theorem slack_eq [Finite V] (tail head : E → V) (d c f : E → ℤ) (X : Finset V) :
    slack tail head d c f X =
      (∑ e ∈ enteringArcs tail head X, c e) - (∑ e ∈ leavingArcs tail head X, d e) -
        ∑ v ∈ X, netIn tail head f v := by
  classical
  let _ := Fintype.ofFinite V
  have h := sum_incidenceMatrix_mulVec_eq_cut tail head (fun e => (f e : ℝ)) X
  simp_rw [incidence_cast] at h
  have h' : ∑ v ∈ X, netIn tail head f v =
      (∑ e ∈ enteringArcs tail head X, f e) - ∑ e ∈ leavingArcs tail head X, f e := by
    exact_mod_cast h
  rw [h', slack, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  omega

omit [Fintype V] in
private theorem slack_nonneg (lo : d ≤ f) (hi : f ≤ c) (X : Finset V) :
    0 ≤ slack tail head d c f X :=
  add_nonneg (Finset.sum_nonneg fun e _ => sub_nonneg.mpr (hi e))
    (Finset.sum_nonneg fun e _ => sub_nonneg.mpr (lo e))

private theorem slack_pos_iff (lo : d ≤ f) (hi : f ≤ c) (X : Finset V) :
    0 < slack tail head d c f X ↔
      ∃ u ∉ X, ∃ v ∈ X, (residualGraph tail head d c f).Edge u v := by
  have h₁ (e) (_ : e ∈ enteringArcs tail head X) := sub_nonneg.mpr (hi e)
  have h₂ (e) (_ : e ∈ leavingArcs tail head X) := sub_nonneg.mpr (lo e)
  have hpos : 0 < slack tail head d c f X ↔
      (∃ e ∈ enteringArcs tail head X, f e < c e) ∨
      (∃ e ∈ leavingArcs tail head X, d e < f e) := by
    have hh₁ := Finset.sum_pos_iff_of_nonneg h₁
    have hh₂ := Finset.sum_pos_iff_of_nonneg h₂
    simp only [sub_pos] at hh₁ hh₂
    rw [← hh₁, ← hh₂, slack]
    have := Finset.sum_nonneg h₁
    have := Finset.sum_nonneg h₂
    omega
  rw [hpos]
  simp only [enteringArcs, leavingArcs, Finset.mem_filter, Finset.mem_univ, true_and, edge_iff_step]
  constructor
  · rintro (⟨e, ⟨hu, hv⟩, h⟩ | ⟨e, ⟨hv, hu⟩, h⟩)
    · exact ⟨_, hu, _, hv, Or.inl ⟨e, h, rfl, rfl⟩⟩
    · exact ⟨_, hu, _, hv, Or.inr ⟨e, h, rfl, rfl⟩⟩
  · rintro ⟨u, hu, v, hv, ⟨e, h, rfl, rfl⟩ | ⟨e, h, rfl, rfl⟩⟩
    · exact Or.inl ⟨e, ⟨hu, hv⟩, h⟩
    · exact Or.inr ⟨e, ⟨hv, hu⟩, h⟩

omit [Fintype V] [DecidableEq V] in
private theorem reachable_iff_cross {G : DirectedAdjacency V} {z w : V} :
    G.Reachable z w ↔ ∀ X : Finset V, w ∈ X → z ∉ X → ∃ u ∉ X, ∃ v ∈ X, G.Edge u v := by
  classical
  constructor
  · intro h X hw hz
    induction h with
    | refl => exact (hz hw).elim
    | @tail b c _ e ih =>
      by_cases hb : b ∈ X
      · exact ih hb
      · exact ⟨b, hb, c, hw, e⟩
  · intro h
    by_contra hn
    let X := G.vertices.toFinset.filter fun v => ¬G.Reachable z v
    have mem (v) : v ∈ X ↔ ¬G.Reachable z v := by simp [X, G.vertices_complete]
    obtain ⟨u, hu, v, hv, e⟩ := h X ((mem w).mpr hn) (fun hz => (mem z).mp hz .refl)
    exact (mem v).mp hv ((not_not.mp (hu ∘ (mem u).mpr)).tail e)

omit [Fintype V] in
private theorem exists_at_balances_iff [Finite V] (tail head : E → V) (d c f : E → ℤ)
    (hdc : d ≤ c) :
    (∃ g : E → ℤ, d ≤ g ∧ g ≤ c ∧ netIn tail head g = netIn tail head f) ↔
      ∀ X, 0 ≤ slack tail head d c f X := by
  classical
  let _ := Fintype.ofFinite V
  let b := netIn tail head f
  have hb : ∑ v, (b v : ℝ) = 0 := by exact_mod_cast sum_netIn tail head f
  have cut := exists_boundedFlow_iff tail head (fun e => (d e : ℝ)) (fun e => (c e : ℝ))
    (fun v => (b v : ℝ)) (fun e => Int.cast_le.mpr (hdc e)) hb
  constructor
  · rintro ⟨g, hlo, hhi, hg⟩ X
    rw [slack_eq, ← hg, ← slack_eq]
    exact slack_nonneg hlo hhi X
  · intro h
    have hr := cut.mpr fun X => by
      have hX := h X
      rw [slack_eq, sub_nonneg] at hX
      exact_mod_cast hX
    obtain ⟨g, hlo, hhi, hg⟩ := exists_int_boundedFlow tail head d c b hr
    refine ⟨g, fun e => Int.cast_le.mp (hlo e), fun e => Int.cast_le.mp (hhi e),
      funext fun v => ?_⟩
    have hv := congrFun hg v
    change (incidenceMatrix tail head).mulVec _ v = _ at hv
    rw [incidence_cast] at hv
    exact Int.cast_injective (α := ℝ) hv

omit [Fintype E] in
private theorem sum_pin [DecidableEq E] (A : Finset E) (h : E → ℤ) (a : E) (k : ℤ) :
    ∑ e ∈ A, Function.update h a k e = (∑ e ∈ A, h e) + (if a ∈ A then k - h a else 0) := by
  have hp (e : E) : Function.update h a k e = h e + (if a = e then k - h a else 0) := by
    by_cases he : e = a
    · subst e
      simp
    · simp [Function.update_of_ne he, Ne.symm he]
  simp_rw [hp]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]

omit [Fintype V] in
private theorem pinned_slack [Finite V] [DecidableEq E] (a : E) (X : Finset V)
    (hd : d a = 0) (hc : c a = 1) (ha : f a = 0 ∨ f a = 1) :
    slack tail head (Function.update d a (1 - f a)) (Function.update c a (1 - f a)) f X =
      slack tail head d c f X -
        (if (if f a = 0 then tail a else head a) ∈ X ∧
          (if f a = 0 then head a else tail a) ∉ X then 1 else 0) := by
  rw [slack_eq, slack_eq, sum_pin, sum_pin]
  rcases ha with ha | ha <;> by_cases ht : tail a ∈ X <;> by_cases hh : head a ∈ X <;>
    simp [enteringArcs, leavingArcs, ha, hd, hc, ht, hh] <;> omega

omit [Fintype V] in
private theorem pin_iff [Finite V] [DecidableEq E] (hf : Feasible tail head d c s t f)
    (a : E) (k : ℤ) (hk : d a ≤ k ∧ k ≤ c a) :
    (∃ g : E → ℤ, Feasible tail head d c s t g ∧
      flowValue tail head g s = flowValue tail head f s ∧ g a = k) ↔
      ∃ g : E → ℤ, Function.update d a k ≤ g ∧ g ≤ Function.update c a k ∧
        netIn tail head g = netIn tail head f := by
  constructor
  · rintro ⟨g, hg, hv, ha⟩
    refine ⟨g, ?_, ?_, balances_eq hf hg hv⟩
    · intro e
      by_cases h : e = a
      · simp [h, ha]
      · simpa [Function.update_of_ne h] using hg.lower e
    · intro e
      by_cases h : e = a
      · simp [h, ha]
      · simpa [Function.update_of_ne h] using hg.upper e
  · rintro ⟨g, lo, hi, hb⟩
    have ha : g a = k := le_antisymm (by simpa using hi a) (by simpa using lo a)
    refine ⟨g, ⟨hf.distinct, hf.nonneg, ?_, ?_, ?_⟩, by simp [flowValue, hb], ha⟩
    · intro e
      by_cases h : e = a
      · simpa [h, ha] using hk.1
      · simpa [Function.update_of_ne h] using lo e
    · intro e
      by_cases h : e = a
      · simpa [h, ha] using hk.2
      · simpa [Function.update_of_ne h] using hi e
    · intro v hs ht
      rw [hb]
      exact hf.conserve v hs ht

private theorem flip_iff_return (hf : Feasible tail head d c s t f) (a : E)
    (hd : d a = 0) (hc : c a = 1) (ha : f a = 0 ∨ f a = 1) :
    (∃ g : E → ℤ, Feasible tail head d c s t g ∧
      flowValue tail head g s = flowValue tail head f s ∧ g a = 1 - f a) ↔
      (residualGraph tail head d c f).Reachable (if f a = 0 then head a else tail a)
        (if f a = 0 then tail a else head a) := by
  classical
  let k := 1 - f a
  have hk : d a ≤ k ∧ k ≤ c a := by dsimp [k]; omega
  have hdc : Function.update d a k ≤ Function.update c a k := by
    intro e
    by_cases he : e = a
    · simp [he]
    · simpa [Function.update_of_ne he] using (hf.lower e).trans (hf.upper e)
  rw [pin_iff hf a k hk, exists_at_balances_iff tail head _ _ f hdc, reachable_iff_cross]
  dsimp only [k]
  simp_rw [pinned_slack (tail := tail) (head := head) a _ hd hc ha]
  constructor
  · intro h X hw hz
    apply (slack_pos_iff hf.lower hf.upper X).mp
    have := h X
    simp [hw, hz] at this
    omega
  · intro h X
    by_cases hX : (if f a = 0 then tail a else head a) ∈ X ∧
        (if f a = 0 then head a else tail a) ∉ X
    · rw [ite_eq_left hX]
      have := (slack_pos_iff hf.lower hf.upper X).mpr (h X hX.1 hX.2)
      omega
    · simpa only [ite_eq_right hX, sub_zero] using
        slack_nonneg (tail := tail) (head := head) hf.lower hf.upper X

/-- **Switching a unit arc of a fixed-value integral flow.** Take a finite directed multigraph
with integer lower and upper bounds on every arc and a feasible integral flow between distinct
terminals. On a labelled arc with bounds $[0,1]$, the flow is zero or one. A feasible integral
flow of the same net source value attains the other amount if and only if the head of the
positive residual copy reaches its tail. This return route exists if and only if the original
endpoints are strongly connected. The return route may have length zero when the original arc is
a loop. -/
theorem unitArcRerouting (hf : Feasible tail head d c s t f) (a : E)
    (hd : d a = 0) (hc : c a = 1) :
    let G := residualGraph tail head d c f
    let z := if f a = 0 then head a else tail a
    let w := if f a = 0 then tail a else head a
    (f a = 0 ∨ f a = 1) ∧
      ((∃ g : E → ℤ, Feasible tail head d c s t g ∧
        flowValue tail head g s = flowValue tail head f s ∧ g a = 1 - f a) ↔ G.Reachable z w) ∧
      (G.Reachable z w ↔ StronglyConnected G (tail a) (head a)) := by
  have lo : d a ≤ f a := hf.lower a
  have hi : f a ≤ c a := hf.upper a
  have ha : f a = 0 ∨ f a = 1 := by omega
  refine ⟨ha, flip_iff_return hf a hd hc ha, ?_⟩
  rcases ha with h | h
  · simp only [h, ite_true]
    have edge : (residualGraph tail head d c f).Edge (tail a) (head a) :=
      edge_iff_step.mpr (Or.inl ⟨a, by omega, rfl, rfl⟩)
    exact ⟨fun back => ⟨.single edge, back⟩, And.right⟩
  · simp only [h, one_ne_zero, ite_false]
    have edge : (residualGraph tail head d c f).Edge (head a) (tail a) :=
      edge_iff_step.mpr (Or.inr ⟨a, by omega, rfl, rfl⟩)
    exact ⟨fun back => ⟨back, .single edge⟩, And.left⟩

omit [Fintype V] in
/-- For a feasible integral flow on a labelled arc with lower bound 0 and upper bound 1, the
forward residual copy exists precisely at zero, and the reverse copy exists precisely at one.
In particular the two copies of that label cannot both be active. -/
theorem unitArc_residualCopies (hf : Feasible tail head d c s t f) (a : E)
    (hd : d a = 0) (hc : c a = 1) :
    let cap := residualCapacity (fun e => (d e : ℝ)) (fun e => (c e : ℝ)) (fun e => (f e : ℝ))
    (0 < cap (.inl a) ↔ f a = 0) ∧ (0 < cap (.inr a) ↔ f a = 1) := by
  have lo : d a ≤ f a := hf.lower a
  have hi : f a ≤ c a := hf.upper a
  simp only [forward_capacity_pos, reverse_capacity_pos, Int.cast_lt]
  omega

/-- Take a finite directed multigraph with integer lower and upper bounds on every arc and a
feasible integral flow between distinct terminals. An unused arc with bounds $[0,1]$ can carry
one in another feasible integral flow of the same value precisely when its head reaches its tail
in the current residual graph. -/
theorem increase_unused_iff (hf : Feasible tail head d c s t f) (a : E)
    (hd : d a = 0) (hc : c a = 1) (ha : f a = 0) :
    (∃ g : E → ℤ, Feasible tail head d c s t g ∧
      flowValue tail head g s = flowValue tail head f s ∧ g a = 1) ↔
      (residualGraph tail head d c f).Reachable (head a) (tail a) := by
  simpa only [ha, sub_zero, ite_true] using (unitArcRerouting hf a hd hc).2.1

/-- Take a finite directed multigraph with integer lower and upper bounds on every arc and a
feasible integral flow between distinct terminals. A used arc with bounds $[0,1]$ can be reduced
to zero in another feasible integral flow of the same value precisely when its tail reaches its
head in the current residual graph. -/
theorem decrease_used_iff (hf : Feasible tail head d c s t f) (a : E)
    (hd : d a = 0) (hc : c a = 1) (ha : f a = 1) :
    (∃ g : E → ℤ, Feasible tail head d c s t g ∧
      flowValue tail head g s = flowValue tail head f s ∧ g a = 0) ↔
      (residualGraph tail head d c f).Reachable (tail a) (head a) := by
  simpa only [ha, sub_self, one_ne_zero, ite_false] using (unitArcRerouting hf a hd hc).2.1

end Cslib.Algorithms.Lean.UnitArcRerouting
