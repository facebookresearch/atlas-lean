/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlaneATrail.Darts
import Mathlib.Data.ZMod.Basic

/-!
# A-trails of a plane instance and states of its four-regular map

For a valid plane instance and a face two-colouring of its four-regular map, an A-trail (an
Eulerian circuit all of whose turns are between edges consecutive at their common vertex) and a
state of the map with a single closed curve determine each other, with the same turning cost.

* `exists_state_of_aTrail`: an A-trail determines a set `S` of vertices whose state has a single
  curve and whose state cost is the turning cost of the A-trail.
* `exists_aTrail_of_state`: a state with a single curve is traced by an A-trail of the same cost.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 3
(Section 5).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

namespace PlaneTurningCostInstance

open MetaMathlibExt.FourRegularMap Equiv Equiv.Perm SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {i : PlaneTurningCostInstance}

/-! ### Arithmetic in `ZMod 4` -/

theorem zmod4_add_one_add_three (x : ZMod 4) : x + 1 + 3 = x := by revert x; decide
theorem zmod4_add_two_add_one (x : ZMod 4) : x + 2 + 1 = x + 3 := by revert x; decide
theorem zmod4_add_two_add_three (x : ZMod 4) : x + 2 + 3 = x + 1 := by revert x; decide
theorem zmod4_add_one_add_one (x : ZMod 4) : x + 1 + 1 = x + 2 := by revert x; decide
theorem zmod4_add_three_add_one (x : ZMod 4) : x + 3 + 1 = x := by revert x; decide
theorem zmod4_add_one_add_two (x : ZMod 4) : x + 1 + 2 = x + 3 := by revert x; decide
theorem zmod4_ne_add_one (x : ZMod 4) : x ≠ x + 1 := by revert x; decide
theorem zmod4_ne_add_two (x : ZMod 4) : x ≠ x + 2 := by revert x; decide
theorem zmod4_ne_add_three (x : ZMod 4) : x ≠ x + 3 := by revert x; decide
theorem zmod4_add_one_ne_add_three (x : ZMod 4) : x + 1 ≠ x + 3 := by revert x; decide
theorem zmod4_add_three_add_three (x : ZMod 4) : x + 3 + 3 = x + 2 := by revert x; decide
theorem zmod4_add_two_ne_add_three (x : ZMod 4) : x + 2 ≠ x + 3 := by revert x; decide
theorem zmod4_add_two_ne_add_one (x : ZMod 4) : x + 2 ≠ x + 1 := by revert x; decide
theorem zmod4_cases (t c : ZMod 4) : t = c ∨ t = c + 1 ∨ t = c + 2 ∨ t = c + 3 := by
  revert t c; decide

/- The dart of an edge at one of its endpoints. -/
def dartAt (i : PlaneTurningCostInstance) (v : Fin i.1.1) (e : Fin i.1.2.1.length) :
    Fin i.1.1 × ZMod 4 :=
  (v, ((i.rotation v).idxOf (e : ℕ) : ZMod 4))

namespace Valid

variable (hi : i.Valid)

/- The edge of a dart, as an edge of the instance's multigraph. -/
def dEdge (d : Fin i.1.1 × ZMod 4) : Fin i.1.2.1.length :=
  ⟨i.dartEdge d.1 d.2, hi.dartEdge_lt d.1.2 d.2⟩

include hi

theorem dEdge_val (d : Fin i.1.1 × ZMod 4) : (hi.dEdge d : ℕ) = i.dartEdge d.1 d.2 := rfl

theorem dEdge_α (d : Fin i.1.1 × ZMod 4) : hi.dEdge (hi.toMap.α d) = hi.dEdge d :=
  Fin.ext (hi.dartEdge_alphaFun d)

theorem dEdge_inj {v : Fin i.1.1} {j j' : ZMod 4} (h : hi.dEdge (v, j) = hi.dEdge (v, j')) :
    j = j' := by
  have := congrArg (fun k : Fin i.1.2.1.length => (i.rotation v).idxOf (k : ℕ)) h
  simp only [dEdge_val] at this
  rw [hi.idxOf_dartEdge v.2, hi.idxOf_dartEdge v.2] at this
  exact ZMod.val_injective _ this

theorem dart_eq_of {d d' : Fin i.1.1 × ZMod 4} (hv : d.1 = d'.1) (he : hi.dEdge d = hi.dEdge d') :
    d = d' := by
  obtain ⟨v, j⟩ := d
  obtain ⟨v', j'⟩ := d'
  simp only at hv
  subst hv
  rw [hi.dEdge_inj he]

theorem multigraph_inc_iff (v : Fin i.1.1) (e : Fin i.1.2.1.length) :
    (i.1.multigraph hi.edgesValid).Inc v e ↔ (i.edge e).1 = v ∨ (i.edge e).2 = v := by
  rw [EdgeIndexedMultigraph.Inc, hi.multigraph_ends, Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg Fin.val h).symm
    · exact Or.inr (congrArg Fin.val h).symm
  · rintro (h | h)
    · exact Or.inl (Fin.ext h.symm)
    · exact Or.inr (Fin.ext h.symm)

theorem inc_dEdge (d : Fin i.1.1 × ZMod 4) :
    (i.1.multigraph hi.edgesValid).Inc d.1 (hi.dEdge d) :=
  (hi.multigraph_inc_iff _ _).2 (hi.dartEdge_endpoint d.1.2 d.2)

theorem exists_dart_of_inc {v : Fin i.1.1} {e : Fin i.1.2.1.length}
    (h : (i.1.multigraph hi.edgesValid).Inc v e) : ∃ j, hi.dEdge (v, j) = e := by
  have hmem := hi.mem_rotation_of v.2 e.2 ((hi.multigraph_inc_iff v e).1 h)
  exact ⟨((i.rotation v).idxOf (e : ℕ) : ZMod 4), Fin.ext (hi.dartEdge_idxOf v.2 hmem)⟩

/- The two darts of an edge. -/
theorem eq_or_eq_α_of_dEdge_eq {d d' : Fin i.1.1 × ZMod 4} (h : hi.dEdge d' = hi.dEdge d) :
    d' = d ∨ d' = hi.toMap.α d := by
  have hinc := hi.inc_dEdge d'
  rw [h, hi.multigraph_inc_iff] at hinc
  have hd := hi.dartEdge_endpoint d.1.2 d.2
  have hk : i.dartEdge d.1 d.2 < i.1.2.1.length := hi.dartEdge_lt d.1.2 d.2
  by_cases hv : (d'.1 : ℕ) = d.1
  · exact Or.inl (hi.dart_eq_of (Fin.ext hv) h)
  · right
    refine hi.dart_eq_of (Fin.ext ?_) (h.trans (hi.dEdge_α d).symm)
    change (d'.1 : ℕ) = i.other d.1 (i.dartEdge d.1 d.2)
    unfold other
    have hne := (hi.edge_lt hk).2.2
    rw [dEdge_val] at hinc
    by_cases h1 : (i.edge (i.dartEdge d.1 d.2)).1 = d.1
    · rw [ite_eq_left h1]
      rcases hinc with h2 | h2
      · exact absurd (h2.symm.trans h1) hv
      · exact h2.symm
    · rw [ite_eq_right h1]
      rcases hinc with h2 | h2
      · exact h2.symm
      · exact absurd (h2.symm.trans (hd.resolve_left h1)) hv

/- **Adjacency in the cyclic order.** -/
theorem adjacentAt_dartEdge_iff (v : Fin i.1.1) (j j' : ZMod 4) :
    i.AdjacentAt v (i.dartEdge v j) (i.dartEdge v j') ↔ j' = j + 1 ∨ j = j' + 1 := by
  have hn : ∀ t : ZMod 4, i.next v (i.dartEdge v t) = i.dartEdge v (t + 1) := by
    intro t
    rw [hi.next_eq v.2 (hi.dartEdge_mem v.2 t), hi.idxOf_dartEdge v.2]
    exact congrArg (fun s => i.dartEdge v (s + 1)) (ZMod.natCast_zmod_val t)
  have hinj : ∀ t t' : ZMod 4, i.dartEdge v t = i.dartEdge v t' → t = t' := fun t t' h =>
    hi.dEdge_inj (v := v) (Fin.ext h)
  unfold AdjacentAt
  rw [hn, hn]
  constructor
  · rintro ⟨-, -, h | h⟩
    · exact Or.inl (hinj _ _ h).symm
    · exact Or.inr (hinj _ _ h).symm
  · rintro (h | h)
    · exact ⟨hi.dartEdge_mem v.2 j, hi.dartEdge_mem v.2 j', Or.inl (by rw [h])⟩
    · exact ⟨hi.dartEdge_mem v.2 j, hi.dartEdge_mem v.2 j', Or.inr (by rw [h])⟩

/-! ### Transition systems of consecutive pairs -/

theorem eq_dEdge_of_mem_rotation {v : Fin i.1.1} {a : Fin i.1.2.1.length}
    (ha : (a : ℕ) ∈ i.rotation v) : ∃ j, hi.dEdge (v, j) = a :=
  ⟨((i.rotation v).idxOf (a : ℕ) : ZMod 4), Fin.ext (hi.dartEdge_idxOf v.2 ha)⟩

/- A pair of consecutive edges at `v` is `{r j, r (j + 1)}` for some `j`. -/
theorem exists_eq_consecutive {v : Fin i.1.1} {a b : Fin i.1.2.1.length}
    (h : i.AdjacentAt v a b) : ∃ j, s(a, b) = s(hi.dEdge (v, j), hi.dEdge (v, j + 1)) := by
  obtain ⟨ja, rfl⟩ := hi.eq_dEdge_of_mem_rotation h.1
  obtain ⟨jb, rfl⟩ := hi.eq_dEdge_of_mem_rotation h.2.1
  rcases (hi.adjacentAt_dartEdge_iff v ja jb).1 h with h' | h'
  · exact ⟨ja, by rw [h']⟩
  · exact ⟨jb, by rw [h', Sym2.eq_swap]⟩

theorem dEdge_ne {v : Fin i.1.1} {j j' : ZMod 4} (h : j ≠ j') :
    hi.dEdge (v, j) ≠ hi.dEdge (v, j') := fun h' => h (hi.dEdge_inj h')

/- **Transition systems of consecutive pairs.** At a vertex `v` of a valid plane instance, a
transition system all of whose pairs are consecutive in the cyclic order is one of the two
non-crossing transition systems: for every `c`, either `{r c, r (c + 1)}` and
`{r (c + 2), r (c + 3)}`, or `{r c, r (c + 3)}` and `{r (c + 2), r (c + 1)}`, where `r j` is the
`j`-th edge around `v`. -/
theorem transition_cases (v : Fin i.1.1) {T : Finset (Sym2 (Fin i.1.2.1.length))}
    (hT : (i.1.multigraph hi.edgesValid).IsTransitionSystem v T)
    (hadj : ∀ s ∈ T, ∃ a b : Fin i.1.2.1.length, s = s(a, b) ∧ i.AdjacentAt v a b)
    (c : ZMod 4) :
    (s(hi.dEdge (v, c), hi.dEdge (v, c + 1)) ∈ T ∧
      s(hi.dEdge (v, c + 2), hi.dEdge (v, c + 3)) ∈ T ∧
      ∀ s ∈ T, s = s(hi.dEdge (v, c), hi.dEdge (v, c + 1)) ∨
        s = s(hi.dEdge (v, c + 2), hi.dEdge (v, c + 3))) ∨
    (s(hi.dEdge (v, c), hi.dEdge (v, c + 3)) ∈ T ∧
      s(hi.dEdge (v, c + 2), hi.dEdge (v, c + 1)) ∈ T ∧
      ∀ s ∈ T, s = s(hi.dEdge (v, c), hi.dEdge (v, c + 3)) ∨
        s = s(hi.dEdge (v, c + 2), hi.dEdge (v, c + 1))) := by
  set r : ZMod 4 → Fin i.1.2.1.length := fun j => hi.dEdge (v, j) with hr
  have hrne : ∀ j j' : ZMod 4, j ≠ j' → r j ≠ r j' := fun j j' h => hi.dEdge_ne h
  -- every pair is consecutive
  have hcons : ∀ s ∈ T, ∃ t, s = s(r t, r (t + 1)) := by
    intro s hs
    obtain ⟨a, b, rfl, hab⟩ := hadj s hs
    exact hi.exists_eq_consecutive hab
  -- the pair containing `r j`
  have huniq : ∀ j : ZMod 4, ∀ s s', s ∈ T → s' ∈ T → r j ∈ s → r j ∈ s' → s = s' := by
    intro j s s' hs hs' h1 h2
    obtain ⟨t, -, ht⟩ := hT.2 (r j) (hi.inc_dEdge (v, j))
    exact (ht s ⟨hs, h1⟩).trans (ht s' ⟨hs', h2⟩).symm
  have hexists : ∀ j : ZMod 4, s(r j, r (j + 1)) ∈ T ∨ s(r (j + 3), r j) ∈ T := by
    intro j
    obtain ⟨s, ⟨hs, hjs⟩, -⟩ := hT.2 (r j) (hi.inc_dEdge (v, j))
    obtain ⟨t, rfl⟩ := hcons s hs
    rcases Sym2.mem_iff.1 hjs with h | h
    · have := hi.dEdge_inj h; subst this; exact Or.inl hs
    · have := hi.dEdge_inj h
      subst this
      right
      rw [zmod4_add_one_add_three]; exact hs
  have hnot1 : ∀ j : ZMod 4, s(r j, r (j + 1)) ∈ T → s(r (j + 3), r j) ∉ T := by
    intro j h1 h2
    have := huniq j _ _ h1 h2 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    rcases Sym2.eq_iff.1 this with ⟨h, -⟩ | ⟨-, h⟩
    · exact hrne j (j + 3) (zmod4_ne_add_three j) h
    · exact hrne (j + 1) (j + 3) (zmod4_add_one_ne_add_three j) h
  have hnot2 : ∀ j : ZMod 4, s(r j, r (j + 1)) ∈ T → s(r (j + 1), r (j + 2)) ∉ T := by
    intro j h1 h2
    have := huniq (j + 1) _ _ h1 h2 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    rcases Sym2.eq_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
    · exact hrne j (j + 1) (zmod4_ne_add_one j) h
    · exact hrne j (j + 2) (zmod4_ne_add_two j) h
  by_cases h0 : s(r c, r (c + 1)) ∈ T
  · left
    have h2 : s(r (c + 2), r (c + 3)) ∈ T := by
      rcases hexists (c + 2) with h | h
      · rwa [zmod4_add_two_add_one c] at h
      · exfalso
        rw [zmod4_add_two_add_three c] at h
        exact hnot2 c h0 h
    refine ⟨h0, h2, fun s hs => ?_⟩
    obtain ⟨t, rfl⟩ := hcons s hs
    rcases zmod4_cases t c with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hs (by rw [zmod4_add_one_add_one c]; exact hnot2 c h0)
    · right; rw [zmod4_add_two_add_one c]
    · exfalso
      rw [zmod4_add_three_add_one c] at hs
      exact hnot1 c h0 hs
  · right
    have h3 : s(r (c + 3), r c) ∈ T := (hexists c).resolve_left h0
    have h1 : s(r (c + 1), r (c + 2)) ∈ T := by
      rcases hexists (c + 1) with h | h
      · rwa [zmod4_add_one_add_one c] at h
      · exfalso
        rw [zmod4_add_one_add_three c] at h
        exact h0 h
    refine ⟨by rw [Sym2.eq_swap]; exact h3, by rw [Sym2.eq_swap]; exact h1, fun s hs => ?_⟩
    obtain ⟨t, rfl⟩ := hcons s hs
    rcases zmod4_cases t c with rfl | rfl | rfl | rfl
    · exact absurd hs h0
    · right; rw [Sym2.eq_swap, zmod4_add_one_add_one c]
    · exfalso
      have h1' : s(r (c + 1), r (c + 1 + 1)) ∈ T := by rw [zmod4_add_one_add_one c]; exact h1
      have hs' : s(r (c + 1 + 1), r (c + 1 + 2)) ∈ T := by
        rw [zmod4_add_one_add_one c, zmod4_add_one_add_two c, ← zmod4_add_two_add_one c]
        exact hs
      exact hnot2 (c + 1) h1' hs'
    · left; rw [Sym2.eq_swap, zmod4_add_three_add_one c]

/-! ### The pairs of a state -/

variable (K : hi.toMap.Colouring)

/- The position of the white dart among `(v, 0)` and `(v, 1)`. -/
def wl (v : Fin i.1.1) : ZMod 4 := (K.whiteLow v).2

theorem col_wl_add (v : Fin i.1.1) (t : ZMod 4) :
    K.col (v, hi.wl K v + t) = decide (t = 1 ∨ t = 3) := by
  have hwl : hi.wl K v = if K.col (v, 0) then 1 else 0 := by
    unfold wl Map.Colouring.whiteLow; split_ifs <;> rfl
  rw [K.col_vi, hwl]
  cases K.col (v, 0) <;> revert t <;> decide

/-- **The pairs of a state at a vertex.** For a face two-colouring and a set $S$ of vertices, the
two transition pairs at $v$: at a vertex of $S$, the edges of the white dart among $(v, 0)$ and
$(v, 1)$ and of the next dart, and the edges of the two other darts; at any other vertex, the
edges of the white dart and of the previous dart, and those of the two other darts.

Source: introduced here. -/
def pairsS (S : Finset (Fin i.1.1)) (v : Fin i.1.1) : Finset (Sym2 (Fin i.1.2.1.length)) :=
  if v ∈ S then
    {s(hi.dEdge (v, hi.wl K v), hi.dEdge (v, hi.wl K v + 1)),
      s(hi.dEdge (v, hi.wl K v + 2), hi.dEdge (v, hi.wl K v + 3))}
  else
    {s(hi.dEdge (v, hi.wl K v), hi.dEdge (v, hi.wl K v + 3)),
      s(hi.dEdge (v, hi.wl K v + 2), hi.dEdge (v, hi.wl K v + 1))}

theorem τ_vertex (S : Finset (Fin i.1.1)) (d : Fin i.1.1 × ZMod 4) : (K.τ S d).1 = d.1 := by
  obtain ⟨v, j⟩ := d
  rw [K.τ_apply]
  split_ifs <;> rfl

/- The transition of a state pairs the edges of a dart and of its image. -/
theorem τ_pair_mem (S : Finset (Fin i.1.1)) (d : Fin i.1.1 × ZMod 4) :
    s(hi.dEdge d, hi.dEdge (K.τ S d)) ∈ hi.pairsS K S d.1 := by
  obtain ⟨v, j⟩ := d
  have hj : j = hi.wl K v + (j - hi.wl K v) := by ring
  generalize hw : hi.wl K v = w at hj
  generalize ht : j - w = t at hj
  subst hj
  rw [K.τ_apply, show K.col (v, w + t) = decide (t = 1 ∨ t = 3) by rw [← hw, hi.col_wl_add]]
  unfold pairsS
  rw [hw]
  by_cases hS : v ∈ S <;> rcases zmod4_cases t 0 with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [hS, iff_true, iff_false, ite_true, ite_false,
      Finset.mem_insert, Finset.mem_singleton, zero_add, add_zero, zmod4_add_one_add_three,
      zmod4_add_two_add_one, zmod4_add_three_add_three, zmod4_add_one_add_one,
      zmod4_add_two_add_three, zmod4_add_three_add_one, true_or, or_true] <;>
    first
      | exact Or.inl Sym2.eq_swap | exact Or.inr Sym2.eq_swap

/-! ### The state of an A-trail -/

/-- **A-trail.** A closed indexed walk of the instance's multigraph is an A-trail when it is
Eulerian and each of its turns pairs two edges consecutive in the cyclic order at their common
vertex.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 5. -/
def IsATrail {u : Fin i.1.1} (p : (i.1.multigraph hi.edgesValid).IndexedWalk u u) : Prop :=
  p.IsEulerian ∧ ∀ t ∈ p.turns, ∃ a b : Fin i.1.2.1.length, t.2 = s(a, b) ∧ i.AdjacentAt t.1 a b

omit hi in
theorem mem_transitionSystem_iff' {V E : Type*} [DecidableEq V] [DecidableEq E]
    {M : EdgeIndexedMultigraph V E} {u v : V} (p : M.IndexedWalk u v) (x : V) (s : Sym2 E) :
    s ∈ p.transitionSystem x ↔ ∃ t ∈ p.turns, t.1 = x ∧ t.2 = s := by
  simp only [IndexedWalk.transitionSystem, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨ht, hx⟩, hs⟩; exact ⟨t, ht, hx, hs⟩
  · rintro ⟨t, ht, hx, hs⟩; exact ⟨t, ⟨ht, hx⟩, hs⟩

/-- **The state of an A-trail.** For a face two-colouring, the set of vertices $v$ at which the
A-trail pairs the edge of the white dart among $(v, 0)$ and $(v, 1)$ with the edge of the next
dart in the cyclic order.

Source: introduced here. -/
def stateOf {u : Fin i.1.1} (p : (i.1.multigraph hi.edgesValid).IndexedWalk u u) :
    Finset (Fin i.1.1) :=
  Finset.univ.filter fun v =>
    s(hi.dEdge (v, hi.wl K v), hi.dEdge (v, hi.wl K v + 1)) ∈ p.transitionSystem v

/- **The transitions of an A-trail are those of its state.** -/
theorem transitionSystem_eq_pairsS {u : Fin i.1.1}
    {p : (i.1.multigraph hi.edgesValid).IndexedWalk u u} (hp : hi.IsATrail p) (v : Fin i.1.1) :
    p.transitionSystem v = hi.pairsS K (hi.stateOf K p) v := by
  have hT := isTransitionSystem_transitionSystem hp.1 v
  have hadj : ∀ s ∈ p.transitionSystem v, ∃ a b : Fin i.1.2.1.length, s = s(a, b) ∧
      i.AdjacentAt v a b := by
    intro s hs
    obtain ⟨t, ht, rfl, rfl⟩ := (mem_transitionSystem_iff' p v s).1 hs
    obtain ⟨a, b, hab, h⟩ := hp.2 t ht
    exact ⟨a, b, hab, h⟩
  set w := hi.wl K v
  have hne : ∀ j j' : ZMod 4, j ≠ j' → hi.dEdge (v, j) ≠ hi.dEdge (v, j') := fun _ _ h =>
    hi.dEdge_ne h
  rcases hi.transition_cases v hT hadj w with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hv : v ∈ hi.stateOf K p := by simp [stateOf, h1, w]
    unfold pairsS
    rw [ite_eq_left hv]
    ext s
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨h3 s, fun h => by rcases h with rfl | rfl; exacts [h1, h2]⟩
  · have hP : s(hi.dEdge (v, w), hi.dEdge (v, w + 1)) ∉ p.transitionSystem v := by
      intro h
      rcases h3 _ h with h' | h'
      · rcases Sym2.eq_iff.1 h' with ⟨-, h''⟩ | ⟨h'', -⟩
        · exact hne _ _ (zmod4_add_one_ne_add_three w) h''
        · exact hne _ _ (zmod4_ne_add_three w) h''
      · rcases Sym2.eq_iff.1 h' with ⟨h'', -⟩ | ⟨h'', -⟩
        · exact hne _ _ (zmod4_ne_add_two w) h''
        · exact hne _ _ (zmod4_ne_add_one w) h''
    have hv : v ∉ hi.stateOf K p := by simp [stateOf, hP, w]
    unfold pairsS
    rw [ite_eq_right hv]
    ext s
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨h3 s, fun h => by rcases h with rfl | rfl; exacts [h1, h2]⟩

/-- **State cost.** For a face two-colouring and a set $S$ of vertices, the sum over all
vertices $v$ of the turning costs at $v$ of the two transition pairs of the state of $S$ at
$v$.

Source: introduced here. -/
def stateCost (S : Finset (Fin i.1.1)) : ℚ≥0 :=
  ∑ v, ∑ s ∈ hi.pairsS K S v, i.1.costs v s

/-- **An A-trail costs as much as its state.** For a valid plane instance with a face two-colouring,
the turning cost of every A-trail equals the state cost of the state of the A-trail.

Source: derived here. -/
theorem turningCost_eq_stateCost {u : Fin i.1.1}
    {p : (i.1.multigraph hi.edgesValid).IndexedWalk u u} (hp : hi.IsATrail p) :
    p.turningCost i.1.costs = hi.stateCost K (hi.stateOf K p) := by
  rw [turningCost_eq_sum_transitionSystem i.1.costs hp.1]
  unfold stateCost
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hi.transitionSystem_eq_pairsS K hp v]

/-! ### Colour classes and orbits -/

theorem card_colour (b : Bool) :
    (Finset.univ.filter fun d : Fin i.1.1 × ZMod 4 => K.col d = b).card = i.1.2.1.length := by
  have hswap : ∀ b : Bool, (Finset.univ.filter fun d : Fin i.1.1 × ZMod 4 => K.col d = b).card =
      (Finset.univ.filter fun d : Fin i.1.1 × ZMod 4 => K.col d = !b).card := by
    intro b
    refine Finset.card_bij (fun d _ => hi.toMap.α d) (fun d hd => ?_) (fun d _ d' _ h => ?_)
      (fun d hd => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [K.col_α, hd]
    · exact hi.toMap.α.injective h
    · refine ⟨hi.toMap.α d, ?_, hi.toMap.α_α d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [K.col_α, hd, Bool.not_not]
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun d : Fin i.1.1 × ZMod 4 => K.col d = true)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card] at htot
  have h2 := hi.two_mul_length
  have hfalse : (Finset.univ.filter fun d : Fin i.1.1 × ZMod 4 => ¬ K.col d = true) =
      Finset.univ.filter fun d => K.col d = false := by
    ext d; simp
  rw [hfalse] at htot
  have hs := hswap true
  simp only [Bool.not_true] at hs
  cases b <;> omega

theorem sameCycle_α_iff (S : Finset (Fin i.1.1)) (x y : Fin i.1.1 × ZMod 4) :
    SameCycle (K.ρ S) (hi.toMap.α x) (hi.toMap.α y) ↔ SameCycle (K.ρ S) x y := by
  have h := sameCycle_conj (f := K.ρ S) (g := hi.toMap.α) (x := x) (y := y)
  rw [hi.toMap.α_inv] at h
  rw [← h, K.α_ρ_α, sameCycle_inv]

/- If all darts of one colour lie in a single orbit of a state permutation, then the state
permutation has exactly two orbits. -/
theorem cycleQuotientCount_ρ_eq_two_of (S : Finset (Fin i.1.1)) (b : Bool)
    (h : ∀ d d', K.col d = b → K.col d' = b → SameCycle (K.ρ S) d d') (hm : 0 < i.1.2.1.length) :
    cycleQuotientCount (K.ρ S) = 2 := by
  have hall : ∀ d d', K.col d = K.col d' → SameCycle (K.ρ S) d d' := by
    intro d d' hdd'
    by_cases hb : K.col d = b
    · exact h d d' hb (hdd' ▸ hb)
    · have h1 : K.col (hi.toMap.α d) = b := by
        rw [K.col_α]; cases hc : K.col d <;> cases b <;> simp_all
      have h2 : K.col (hi.toMap.α d') = b := by
        rw [K.col_α, ← hdd']; cases hc : K.col d <;> cases b <;> simp_all
      exact (hi.sameCycle_α_iff K S d d').1 (h _ _ h1 h2)
  have hn : 0 < i.1.1 := by have := hi.edge_lt hm; omega
  have hB : (SameCycle.setoid (K.ρ S)).numClassesOn (fun d => K.col d = true) = 1 :=
    (Setoid.numClassesOn_eq_one_iff _ _).2 ⟨⟨K.blackLow ⟨0, hn⟩, K.col_blackLow _⟩,
      fun d d' hd hd' => hall d d' (hd.trans hd'.symm)⟩
  have hW : (SameCycle.setoid (K.ρ S)).numClassesOn (fun d => ¬ K.col d = true) = 1 := by
    refine (Setoid.numClassesOn_eq_one_iff _ _).2 ⟨⟨hi.toMap.α (K.blackLow ⟨0, hn⟩), ?_⟩,
      fun d d' hd hd' => hall d d' ?_⟩
    · rw [K.col_α, K.col_blackLow]; simp
    · cases hc : K.col d <;> cases hc' : K.col d' <;> simp_all
  rw [K.cycleQuotientCount_eq_orbB_add_orbW _ (K.col_ρ S)]
  unfold Map.Colouring.orbB Map.Colouring.orbW
  rw [hB, hW]

/-! ### An A-trail traces a single curve -/

theorem length_edges_of_isEulerian {u : Fin i.1.1}
    {p : (i.1.multigraph hi.edgesValid).IndexedWalk u u} (hp : p.IsEulerian) :
    p.edges.length = i.1.2.1.length := by
  rw [← List.toFinset_card_of_nodup hp.1]
  have : p.edges.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun e => List.mem_toFinset.2 (hp.2 e)
  rw [this, Finset.card_univ, Fintype.card_fin]

theorem dEdge_dartAt {v : Fin i.1.1} {e : Fin i.1.2.1.length}
    (h : (i.1.multigraph hi.edgesValid).Inc v e) : hi.dEdge (i.dartAt v e) = e :=
  Fin.ext (hi.dartEdge_idxOf v.2 (hi.mem_rotation_of v.2 e.2 ((hi.multigraph_inc_iff v e).1 h)))

/-- **An A-trail traces a single curve.** For a valid plane instance with at least one edge and a
face two-colouring, the curve permutation of the state of every A-trail has exactly two orbits.

Source: derived here. -/
theorem cycleQuotientCount_ρ_stateOf {u : Fin i.1.1}
    {p : (i.1.multigraph hi.edgesValid).IndexedWalk u u} (hp : hi.IsATrail p)
    (hm : 0 < i.1.2.1.length) : cycleQuotientCount (K.ρ (hi.stateOf K p)) = 2 := by
  have hL := hi.length_edges_of_isEulerian hp.1
  have hc := circuitSeq_of_isEulerian hp.1 (⟨0, hm⟩ : Fin i.1.2.1.length) (by omega)
  have hturns := IndexedWalk.turns_eq_mod p (⟨0, hm⟩ : Fin i.1.2.1.length)
  set S := hi.stateOf K p
  set L := p.edges.length with hLdef
  set X : ℕ → Fin i.1.1 := fun j => p.support.getD (j % L) u with hX
  set Ed : ℕ → Fin i.1.2.1.length := fun j => p.edges.getD (j % L) ⟨0, hm⟩ with hEd
  have hends : ∀ j, (i.1.multigraph hi.edgesValid).ends (Ed j) = s(X j, X (j + 1)) := hc.ends_eq
  have hinc1 : ∀ j, (i.1.multigraph hi.edgesValid).Inc (X j) (Ed j) := fun j => by
    rw [EdgeIndexedMultigraph.Inc, hends]; exact Sym2.mem_mk_left _ _
  have hinc2 : ∀ j, (i.1.multigraph hi.edgesValid).Inc (X (j + 1)) (Ed j) := fun j => by
    rw [EdgeIndexedMultigraph.Inc, hends]; exact Sym2.mem_mk_right _ _
  have hXne : ∀ j, X j ≠ X (j + 1) := fun j h =>
    (i.1.multigraph hi.edgesValid).loopless (Ed j) (X j) (by rw [hends, ← h])
  -- leaving and arriving darts
  set δ : ℕ → Fin i.1.1 × ZMod 4 := fun j => i.dartAt (X j) (Ed j) with hδ
  have hδe : ∀ j, hi.dEdge (δ j) = Ed j := fun j => hi.dEdge_dartAt (hinc1 j)
  have harr : ∀ j, hi.toMap.α (δ j) = i.dartAt (X (j + 1)) (Ed j) := by
    intro j
    have h := (hi.dEdge_dartAt (hinc2 j)).trans (hδe j).symm
    rcases hi.eq_or_eq_α_of_dEdge_eq h with h' | h'
    · exact absurd (congrArg Prod.fst h') (hXne j).symm
    · exact h'.symm
  -- the turns of the walk
  have hturn : ∀ j < L, s(Ed j, Ed (j + 1)) ∈ p.transitionSystem (X (j + 1)) := by
    intro j hj
    rw [mem_transitionSystem_iff']
    refine ⟨(X (j + 1), s(Ed j, Ed (j + 1))), ?_, rfl, rfl⟩
    rw [hturns]
    exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  -- the state permutation follows the walk
  have hstep : ∀ j < L, K.ρ S (δ j) = δ (j + 1) := by
    intro j hj
    have hT := isTransitionSystem_transitionSystem hp.1 (X (j + 1))
    rw [hi.transitionSystem_eq_pairsS K hp] at hT
    have h1 := hturn j hj
    rw [hi.transitionSystem_eq_pairsS K hp] at h1
    have h2 := hi.τ_pair_mem K S (i.dartAt (X (j + 1)) (Ed j))
    rw [hi.dEdge_dartAt (hinc2 j)] at h2
    obtain ⟨t, -, ht⟩ := hT.2 (Ed j) (hinc2 j)
    have h3 := (ht _ ⟨h1, Sym2.mem_mk_left _ _⟩).trans (ht _ ⟨h2, Sym2.mem_mk_left _ _⟩).symm
    have h4 : Ed (j + 1) = hi.dEdge (K.τ S (i.dartAt (X (j + 1)) (Ed j))) :=
      Sym2.congr_right.1 h3
    change K.τ S (hi.toMap.α (δ j)) = δ (j + 1)
    rw [harr j]
    refine hi.dart_eq_of ?_ ?_
    · rw [hi.τ_vertex K]; rfl
    · rw [← h4, hδe]
  have hmod : ∀ k, δ k = δ (k % L) := by
    intro k
    simp only [hδ, hX, hEd, Nat.mod_mod]
  have hstep' : ∀ j, K.ρ S (δ j) = δ (j + 1) := by
    intro j
    rw [hmod j, hstep _ (Nat.mod_lt _ (by omega)), hmod (j + 1), hmod (j % L + 1),
      Nat.add_mod (j % L), Nat.mod_mod, ← Nat.add_mod]
  have hpow : ∀ j, (K.ρ S ^ j) (δ 0) = δ j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Perm.mul_apply, ih, hstep']
  -- all darts of the colour of `δ 0` are on the walk
  set c := K.col (δ 0)
  have hcol : ∀ j, K.col (δ j) = c := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [← hstep', K.col_ρ, ih]
  have hinj : ∀ a b, a < L → b < L → δ a = δ b → a = b := by
    intro a b ha hb h
    have : Ed a = Ed b := by rw [← hδe a, ← hδe b, h]
    exact hc.inj a b ha hb this
  have hcover : ∀ d, K.col d = c → ∃ j < L, δ j = d := by
    have himg : (Finset.range L).image δ = Finset.univ.filter fun d => K.col d = c := by
      refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
        simp [hcol j]
      · rw [hi.card_colour K c, Finset.card_image_of_injOn (fun a ha b hb h =>
          hinj a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) h), Finset.card_range, hL]
    intro d hd
    have : d ∈ (Finset.range L).image δ := by rw [himg]; simp [hd]
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 this
    exact ⟨j, Finset.mem_range.1 hj, rfl⟩
  refine hi.cycleQuotientCount_ρ_eq_two_of K S c (fun d d' hd hd' => ?_) hm
  obtain ⟨j, -, rfl⟩ := hcover d hd
  obtain ⟨k, -, rfl⟩ := hcover d' hd'
  rw [← hpow j, ← hpow k]
  exact (SameCycle.refl _ _).pow_right.symm.pow_right

/-! ### A state with a single curve is traced by an A-trail -/

theorem ends_dEdge (d : Fin i.1.1 × ZMod 4) :
    (i.1.multigraph hi.edgesValid).ends (hi.dEdge d) = s(d.1, (hi.toMap.α d).1) := by
  have hk : i.dartEdge d.1 d.2 < i.1.2.1.length := hi.dartEdge_lt d.1.2 d.2
  have hd := hi.dartEdge_endpoint d.1.2 d.2
  have hne := (hi.edge_lt hk).2.2
  rw [hi.multigraph_ends]
  change s(_, _) = s(d.1, ⟨i.other d.1 (i.dartEdge d.1 d.2), _⟩)
  unfold other
  by_cases h1 : (i.edge (i.dartEdge d.1 d.2)).1 = d.1
  · simp only [dEdge_val, ite_eq_left h1]
    congr 1
    exact Fin.ext h1
  · have h2 := hd.resolve_left h1
    simp only [dEdge_val, ite_eq_right h1]
    rw [Sym2.eq_swap]
    congr 1
    exact Fin.ext h2

theorem mem_pairsS_iff_of_mem {S S' : Finset (Fin i.1.1)} {v : Fin i.1.1}
    {x : Sym2 (Fin i.1.2.1.length)} (h : x ∈ hi.pairsS K S v) (h' : x ∈ hi.pairsS K S' v) :
    (v ∈ S ↔ v ∈ S') := by
  have hne : ∀ j j' : ZMod 4, j ≠ j' → hi.dEdge (v, j) ≠ hi.dEdge (v, j') := fun _ _ h =>
    hi.dEdge_ne h
  set w := hi.wl K v
  have hPQ : ∀ x, x ∈ ({s(hi.dEdge (v, w), hi.dEdge (v, w + 1)),
      s(hi.dEdge (v, w + 2), hi.dEdge (v, w + 3))} : Finset (Sym2 (Fin i.1.2.1.length))) →
      x ∉ ({s(hi.dEdge (v, w), hi.dEdge (v, w + 3)),
      s(hi.dEdge (v, w + 2), hi.dEdge (v, w + 1))} : Finset (Sym2 (Fin i.1.2.1.length))) := by
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
        <;> rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne _ _ (zmod4_add_one_ne_add_three w) h2
    · exact hne _ _ (zmod4_ne_add_three w) h1
    · exact hne _ _ (zmod4_ne_add_two w) h1
    · exact hne _ _ (zmod4_ne_add_one w) h1
    · exact hne _ _ (zmod4_ne_add_two w) h1.symm
    · exact hne _ _ (zmod4_add_two_ne_add_three w) h1
    · exact hne _ _ (zmod4_add_one_ne_add_three w).symm h2
    · exact hne _ _ (zmod4_add_two_ne_add_one w) h1
  unfold pairsS at h h'
  by_cases hS : v ∈ S <;> by_cases hS' : v ∈ S' <;> simp only [hS, hS', ite_true, ite_false] at h h'
  · exact iff_of_true hS hS'
  · exact absurd h' (hPQ x h)
  · exact absurd h (hPQ x h')
  · exact iff_of_false hS hS'

/-- **A state with a single curve is traced by an A-trail.** For a valid plane instance with at
least one edge, a face two-colouring and a set $S$ of vertices whose curve permutation has
exactly two orbits, there is an A-trail whose turning cost is the state cost of $S$.

Source: derived here. -/
theorem exists_aTrail_of_state (S : Finset (Fin i.1.1)) (h : cycleQuotientCount (K.ρ S) = 2)
    (hm : 0 < i.1.2.1.length) :
    ∃ (u : Fin i.1.1) (p : (i.1.multigraph hi.edgesValid).IndexedWalk u u),
      hi.IsATrail p ∧ p.turningCost i.1.costs = hi.stateCost K S := by
  have hn : 0 < i.1.1 := by have := hi.edge_lt hm; omega
  -- the black darts form one orbit
  have hB : K.orbB (K.ρ S) = 1 := by
    have h1 := K.cycleQuotientCount_eq_orbB_add_orbW _ (K.col_ρ S)
    have h2 := K.orbW_ρ_eq_orbB_ρ S
    omega
  have hblack := ((Setoid.numClassesOn_eq_one_iff _ _).1 hB).2
  set δ₀ := K.blackLow ⟨0, hn⟩
  have hδ₀ : K.col δ₀ = true := K.col_blackLow _
  set δ : ℕ → Fin i.1.1 × ZMod 4 := fun j => (K.ρ S ^ j) δ₀ with hδ
  have hcolδ : ∀ j, K.col (δ j) = true := by
    intro j
    induction j with
    | zero => exact hδ₀
    | succ j ih => change K.col ((K.ρ S ^ (j + 1)) δ₀) = true
                   rw [pow_succ', Perm.mul_apply, K.col_ρ]; exact ih
  -- the orbit of `δ₀` is the set of black darts, of size `m`
  have horbit : (Finset.univ.filter fun y => SameCycle (K.ρ S) δ₀ y) =
      Finset.univ.filter fun d => K.col d = true := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy
      obtain ⟨k, rfl⟩ := hy.exists_nat_pow_eq
      exact hcolδ k
    · intro hy
      exact hblack δ₀ y hδ₀ hy
  have hP : Function.minimalPeriod (K.ρ S) δ₀ = i.1.2.1.length := by
    rw [← card_sameCycle_eq_minimalPeriod, horbit, hi.card_colour K true]
  have hperiod : ∀ j, δ (j + i.1.2.1.length) = δ j := by
    intro j
    change (K.ρ S ^ (j + i.1.2.1.length)) δ₀ = (K.ρ S ^ j) δ₀
    rw [pow_add, Perm.mul_apply]
    congr 1
    change (K.ρ S)^[i.1.2.1.length] δ₀ = δ₀
    rw [← hP]
    exact Function.iterate_minimalPeriod
  have hinjδ : ∀ a b, a < i.1.2.1.length → b < i.1.2.1.length → δ a = δ b → a = b := by
    intro a b ha hb hab
    rw [← hP] at ha hb
    exact Function.iterate_injOn_Iio_minimalPeriod ha hb hab
  have hcoverδ : ∀ d, K.col d = true → ∃ j < i.1.2.1.length, δ j = d := by
    intro d hd
    have := hblack δ₀ d hδ₀ hd
    obtain ⟨k, rfl⟩ := this.exists_nat_pow_eq
    refine ⟨k % i.1.2.1.length, Nat.mod_lt _ hm, ?_⟩
    change (K.ρ S)^[k % i.1.2.1.length] δ₀ = (K.ρ S)^[k] δ₀
    rw [← hP]
    exact Function.iterate_mod_minimalPeriod_eq
  -- the circuit
  set X : ℕ → Fin i.1.1 := fun j => (δ j).1
  set Ed : ℕ → Fin i.1.2.1.length := fun j => hi.dEdge (δ j)
  have hnext : ∀ j, δ (j + 1) = K.τ S (hi.toMap.α (δ j)) := by
    intro j
    change (K.ρ S ^ (j + 1)) δ₀ = _
    rw [pow_succ', Perm.mul_apply]
    rfl
  have hc : CircuitSeq (i.1.multigraph hi.edgesValid) i.1.2.1.length X Ed := by
    refine ⟨hm, fun j => by simp only [X, hperiod], fun j => by simp only [Ed, hperiod],
      fun j => ?_, fun a b ha hb hab => ?_, fun f => ?_⟩
    · change (i.1.multigraph hi.edgesValid).ends (hi.dEdge (δ j)) = s((δ j).1, (δ (j + 1)).1)
      rw [hi.ends_dEdge, hnext, hi.τ_vertex K]
    · rcases hi.eq_or_eq_α_of_dEdge_eq (d := δ b) (d' := δ a) hab with h1 | h1
      · exact hinjδ a b ha hb h1
      · exfalso
        have := hcolδ a
        rw [h1, K.col_α, hcolδ b] at this
        exact Bool.false_ne_true this
    · obtain ⟨j₀, hj₀⟩ := hi.exists_dart_of_inc (v := ⟨(i.edge f).1, (hi.edge_lt f.2).1⟩)
        (e := f) ((hi.multigraph_inc_iff _ _).2 (Or.inl rfl))
      by_cases hb : K.col (⟨(i.edge f).1, (hi.edge_lt f.2).1⟩, j₀) = true
      · obtain ⟨j, hj, hjd⟩ := hcoverδ _ hb
        exact ⟨j, hj, by change hi.dEdge (δ j) = f; rw [hjd, hj₀]⟩
      · have hb' : K.col (hi.toMap.α (⟨(i.edge f).1, (hi.edge_lt f.2).1⟩, j₀)) = true := by
          rw [K.col_α]; simpa using hb
        obtain ⟨j, hj, hjd⟩ := hcoverδ _ hb'
        exact ⟨j, hj, by change hi.dEdge (δ j) = f; rw [hjd, hi.dEdge_α, hj₀]⟩
  obtain ⟨p, hpE, hpturns⟩ := hc.exists_walk
  -- the turns are consecutive pairs
  have hadj : ∀ t ∈ p.turns, ∃ a b : Fin i.1.2.1.length, t.2 = s(a, b) ∧ i.AdjacentAt t.1 a b := by
    intro t ht
    rw [hpturns] at ht
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
    refine ⟨Ed j, Ed (j + 1), rfl, ?_⟩
    change i.AdjacentAt (X (j + 1)) (Ed j) (Ed (j + 1))
    generalize hva : hi.toMap.α (δ j) = d
    obtain ⟨v, a⟩ := d
    have h1 : Ed j = hi.dEdge (v, a) := by
      change hi.dEdge (δ j) = _; rw [← hi.dEdge_α, hva]
    have h2 : Ed (j + 1) = hi.dEdge (K.τ S (v, a)) := by
      change hi.dEdge (δ (j + 1)) = _; rw [hnext, hva]
    have h3 : X (j + 1) = v := by
      change (δ (j + 1)).1 = v; rw [hnext, hi.τ_vertex K, hva]
    rw [h1, h2, h3, dEdge_val, dEdge_val, K.τ_apply]
    split_ifs
    · exact (hi.adjacentAt_dartEdge_iff v a (a + 3)).2 (Or.inr (zmod4_add_three_add_one a).symm)
    · exact (hi.adjacentAt_dartEdge_iff v a (a + 1)).2 (Or.inl rfl)
  have hA : hi.IsATrail p := ⟨hpE, hadj⟩
  refine ⟨X 0, p, hA, ?_⟩
  rw [hi.turningCost_eq_stateCost K hA]
  -- the state of the A-trail is `S`
  congr 1
  ext v
  -- a turn of the A-trail at `v`
  obtain ⟨j, hj, hjv⟩ : ∃ j < i.1.2.1.length, X (j + 1) = v := by
    obtain ⟨k, hk, hkd⟩ := hcoverδ (K.blackLow v) (K.col_blackLow v)
    have hXk : X k = v := by
      change (δ k).1 = v; rw [hkd]; unfold Map.Colouring.blackLow; split_ifs <;> rfl
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨i.1.2.1.length - 1, by omega, ?_⟩
      rw [show i.1.2.1.length - 1 + 1 = 0 + i.1.2.1.length by omega]
      change (δ (0 + i.1.2.1.length)).1 = v
      rw [hperiod]; exact hXk
    · exact ⟨k - 1, by omega, by rw [show k - 1 + 1 = k by omega]; exact hXk⟩
  have hturn : s(Ed j, Ed (j + 1)) ∈ p.transitionSystem v := by
    rw [mem_transitionSystem_iff']
    refine ⟨(X (j + 1), s(Ed j, Ed (j + 1))), ?_, hjv, rfl⟩
    rw [hpturns]
    exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  rw [hi.transitionSystem_eq_pairsS K hA] at hturn
  have hS : s(Ed j, Ed (j + 1)) ∈ hi.pairsS K S v := by
    have h1 := hi.τ_pair_mem K S (hi.toMap.α (δ j))
    have hv : (hi.toMap.α (δ j)).1 = v := by
      rw [← hjv]; change _ = (δ (j + 1)).1; rw [hnext, hi.τ_vertex K]
    rw [hv, hi.dEdge_α, ← hnext] at h1
    exact h1
  exact hi.mem_pairsS_iff_of_mem K hturn hS

end Valid

end PlaneTurningCostInstance

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
