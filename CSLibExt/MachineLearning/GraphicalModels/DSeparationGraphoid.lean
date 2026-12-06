/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.GraphicalModels.DSeparation

/-!
# Composition and weak transitivity of d-separation

Let `G` be a digraph, `A`, `B` and `C` sets of vertices, `S` a finite set of vertices and `k` a
vertex. D-separation (`DSeparated`, over trails that may revisit vertices) satisfies:

* composition (`DSeparated.union_right`): if `S` d-separates `A` from `B` and from `C`, then it
  d-separates `A` from `B ∪ C`;
* weak transitivity (`DSeparated.weak_transitivity`): if `S` and `insert k S` both d-separate `A`
  from `B`, then `S` d-separates `A` from `{k}` or `{k}` from `B`.

Neither needs `G` to be acyclic, nor any disjointness of `A`, `B`, `S` and `k`.

For weak transitivity, suppose that trails from `A` to `k` and from `k` to `B` are active given
`S`. Cut the first at its first visit to `k` and the second at its last visit to `k`, and join
them at `k`. If `k` is not a collider at the junction, the joined trail is active given `S`. If it
is, the joined trail is active given `insert k S`, since `k` then occurs on it only at the
junction, where it is its own descendant in `insert k S`.

## Main results

* `DSeparated.union_right`: composition.
* `DSeparated.weak_transitivity`: weak transitivity.

Source: derived here. Peña, Nilsson, Björkegren and Tegnér, *Identifying the relevant nodes
without learning the model*, Proc. UAI 2006, pp. 367–374, numbering of
[arXiv:1206.6847v1](https://arxiv.org/abs/1206.6847v1) (the version read), §2, p. 2, state that
probability distributions faithful to a DAG satisfy composition and weak transitivity.
-/

public section

namespace Cslib.MachineLearning.GraphicalModels

variable {V : Type*} {G : Digraph V}

/-! ### Activity position by position -/

-- The activity condition at one position of a trail: the vertex `u`, with previous vertex `p` and
-- next vertex `n`.
private def PosActive (G : Digraph V) (S : Finset V) (p : Option V) (u : V) (n : Option V) :
    Prop :=
  (IsCollider G p u n → ∃ s ∈ S, Relation.ReflTransGen G.Adj u s) ∧
    (¬IsCollider G p u n → u ∉ S)

-- The activity condition at every position of a trail but the last, when the vertex before the
-- trail is `p`.
private def Trail.InitActive (S : Finset V) : Option V → {u w : V} → Trail G u w → Prop
  | _, _, _, .nil => True
  | p, u, _, .cons (v := x) _ t => PosActive G S p u (some x) ∧ Trail.InitActive S (some u) t

-- The vertex before the last vertex of a trail, when the vertex before the trail is `p`.
private def Trail.penult : Option V → {u w : V} → Trail G u w → Option V
  | p, _, _, .nil => p
  | _, u, _, .cons _ t => Trail.penult (some u) t

private theorem posActive_none {S : Finset V} {p : Option V} {u : V} :
    PosActive G S p u none ↔ u ∉ S := by
  simp [PosActive, IsCollider]

-- Activity of a joined trail: the first part but its last position, the junction, whose
-- neighbours come from both parts, and the second part after its first position.
private theorem activeFrom_append {S : Finset V} {u v w : V} (t₁ : Trail G u v)
    (t₂ : Trail G v w) {p : Option V} :
    Trail.ActiveFrom S p (t₁.append t₂) ↔
      Trail.InitActive S p t₁ ∧ PosActive G S (Trail.penult p t₁) v (Trail.next t₂) ∧
        Trail.TailActive S t₂ := by
  induction t₁ generalizing p with
  | nil =>
    rw [SimpleGraph.Walk.nil_append, Trail.activeFrom_iff]
    simp only [Trail.InitActive, Trail.penult, PosActive, true_and, and_assoc]
  | cons h t ih =>
    rw [SimpleGraph.Walk.cons_append]
    simp only [Trail.ActiveFrom, Trail.InitActive, Trail.penult, PosActive, ih, and_assoc]

private theorem activeFrom_iff_initActive {S : Finset V} {u w : V} (t : Trail G u w)
    {p : Option V} : Trail.ActiveFrom S p t ↔ Trail.InitActive S p t ∧ w ∉ S := by
  have h := activeFrom_append (S := S) (p := p) t (SimpleGraph.Walk.nil : Trail G w w)
  rw [SimpleGraph.Walk.append_nil] at h
  rw [h]
  simp only [Trail.next, Trail.TailActive, posActive_none, and_true]

/-- The last vertex of an active trail is outside the conditioning set. -/
private theorem notMem_of_isActive {S : Finset V} {u w : V} {t : Trail G u w}
    (ht : Trail.IsActive S t) : w ∉ S :=
  ((activeFrom_iff_initActive t).1 ht).2

/-! ### Cutting a trail at a vertex -/

variable [DecidableEq V]

-- The part of an active trail up to its first visit to a vertex outside `S` is active.
private theorem isActive_takeUntil {S : Finset V} {u w k : V} (t : Trail G u w)
    (hk : k ∈ t.support) (ht : Trail.IsActive S t) (hkS : k ∉ S) :
    Trail.IsActive S (t.takeUntil k hk) := by
  rw [Trail.IsActive, ← SimpleGraph.Walk.take_spec t hk, activeFrom_append] at ht
  exact (activeFrom_iff_initActive _).2 ⟨ht.1, hkS⟩

omit [DecidableEq V] in
-- An active trail from `k` can be cut to one that visits `k` only at its start.
private theorem exists_isActive_notMem_tail {S : Finset V} {k b : V} (t : Trail G k b)
    (ht : Trail.IsActive S t) :
    ∃ t' : Trail G k b, Trail.IsActive S t' ∧ k ∉ t'.support.tail := by
  classical
  induction h : t.length using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases t with
    | nil => exact ⟨.nil, ht, by simp⟩
    | @cons _ x _ hadj t₃ =>
      by_cases hk : k ∈ t₃.support
      · have hkS : k ∉ S := ((Trail.isActive_iff _).1 ht).1
        have htail : Trail.ActiveFrom S (some k) t₃ := ((Trail.isActive_iff _).1 ht).2
        rw [← SimpleGraph.Walk.take_spec t₃ hk, activeFrom_append] at htail
        refine ih (t₃.dropUntil k hk).length ?_ (t₃.dropUntil k hk)
          ((Trail.isActive_iff _).2 ⟨hkS, htail.2.2⟩) rfl
        rw [← h, SimpleGraph.Walk.length_cons]
        exact Nat.lt_succ_of_le (SimpleGraph.Walk.length_dropUntil_le_length t₃ hk)
      · exact ⟨.cons hadj t₃, ht, by simpa using hk⟩

/-! ### Adding a vertex to the conditioning set -/

private theorem posActive_insert {S : Finset V} {p : Option V} {u k : V} {n : Option V}
    (h : PosActive G S p u n) (hu : u ≠ k) : PosActive G (insert k S) p u n := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨s, hs, hus⟩ := h.1 hc
    exact ⟨s, Finset.mem_insert_of_mem hs, hus⟩
  · rw [Finset.mem_insert, not_or]
    exact ⟨hu, h.2 hc⟩

-- A trail that avoids `k` and is active given `S` is active given `insert k S`.
private theorem activeFrom_insert {S : Finset V} {k : V} {u w : V} (t : Trail G u w)
    {p : Option V} (ht : Trail.ActiveFrom S p t) (hk : k ∉ t.support) :
    Trail.ActiveFrom (insert k S) p t := by
  induction t generalizing p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hk
    simp only [Trail.ActiveFrom, Finset.mem_insert, not_or] at ht ⊢
    exact ⟨Ne.symm hk, ht⟩
  | cons h t ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hk
    have hpos := posActive_insert (G := G) (k := k) ⟨ht.1, ht.2.1⟩ (Ne.symm hk.1)
    exact ⟨hpos.1, hpos.2, ih ht.2.2 hk.2⟩

-- If the last vertex `k` of a trail occurs on it only once, every other position keeps its
-- activity when `k` is added to the conditioning set.
private theorem initActive_insert {S : Finset V} {k : V} {u w : V} (t : Trail G u w)
    (hw : w = k) {p : Option V} (ht : Trail.InitActive S p t) (hk : t.support.count k = 1) :
    Trail.InitActive (insert k S) p t := by
  induction t generalizing p with
  | nil => trivial
  | @cons u x w hadj t ih =>
    have hpos : 0 < t.support.count k := List.count_pos_iff.2 (hw ▸ t.end_mem_support)
    rw [SimpleGraph.Walk.support_cons] at hk
    have hu : u ≠ k := by
      rintro rfl
      rw [List.count_cons_self] at hk
      omega
    rw [List.count_cons_of_ne hu] at hk
    exact ⟨posActive_insert ht.1 hu, ih hw ht.2 hk⟩

/-! ### Composition and weak transitivity -/

omit [DecidableEq V] in
/-- **D-separation is compositional.** In a digraph `G`, if a finite set `S` d-separates a set of
vertices `A` from a set `B` and from a set `C`, then it d-separates `A` from `B ∪ C`.

Source: derived here. Peña, Nilsson, Björkegren and Tegnér (Proc. UAI 2006, numbering of
arXiv:1206.6847v1, the version read, §2, p. 2) state that probability distributions faithful to a
DAG satisfy composition. -/
theorem DSeparated.union_right {A B C : Set V} {S : Finset V} (hB : DSeparated G A B S)
    (hC : DSeparated G A C S) : DSeparated G A (B ∪ C) S := by
  rintro a ha b (hb | hb)
  · exact hB a ha b hb
  · exact hC a ha b hb

/-- **D-separation is weakly transitive.** In a digraph `G`, let `A` and `B` be sets of vertices,
`S` a finite set of vertices and `k` a vertex. If both `S` and `insert k S` d-separate `A` from
`B`, then `S` d-separates `A` from `{k}` or `{k}` from `B`.

Source: derived here. Peña, Nilsson, Björkegren and Tegnér (Proc. UAI 2006, numbering of
arXiv:1206.6847v1, the version read, §2, p. 2) state that probability distributions faithful to a
DAG satisfy weak transitivity. -/
theorem DSeparated.weak_transitivity {A B : Set V} {S : Finset V} {k : V}
    (h : DSeparated G A B S) (hk : DSeparated G A B (insert k S)) :
    DSeparated G A {k} S ∨ DSeparated G {k} B S := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h₁, h₂⟩ := hcon
  simp only [DSeparated, Set.mem_singleton_iff, not_forall, not_not, exists_prop] at h₁ h₂
  obtain ⟨a, ha, x, hx, t₁, ht₁⟩ := h₁
  subst x
  obtain ⟨y, hy, b, hb, t₂, ht₂⟩ := h₂
  subst y
  have hkS : k ∉ S := notMem_of_isActive ht₁
  -- The trail from `a`, cut at its first visit to `k`.
  set s₁ := t₁.takeUntil k t₁.end_mem_support
  have hs₁ : Trail.IsActive S s₁ := isActive_takeUntil t₁ _ ht₁ hkS
  have hc₁ : s₁.support.count k = 1 := SimpleGraph.Walk.count_support_takeUntil_eq_one _ _
  have hi₁ : Trail.InitActive S none s₁ := ((activeFrom_iff_initActive s₁).1 hs₁).1
  -- The trail to `b`, cut at its last visit to `k`.
  obtain ⟨s₂, hs₂, hc₂⟩ := exists_isActive_notMem_tail t₂ ht₂
  have hT₂ : Trail.TailActive S s₂ := ((Trail.isActive_iff s₂).1 hs₂).2
  by_cases hc : IsCollider G (Trail.penult none s₁) k (Trail.next s₂)
  · -- `k` is a collider at the junction: the joined trail is active given `insert k S`.
    refine hk a ha b hb (s₁.append s₂) ?_
    rw [Trail.IsActive, activeFrom_append]
    refine ⟨initActive_insert s₁ rfl hi₁ hc₁,
      ⟨fun _ => ⟨k, Finset.mem_insert_self k S, .refl⟩, fun h' => absurd hc h'⟩, ?_⟩
    cases s₂ with
    | nil => trivial
    | cons _ t =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hc₂
      exact activeFrom_insert t hT₂ hc₂
  · -- `k` is not a collider at the junction: the joined trail is active given `S`.
    refine h a ha b hb (s₁.append s₂) ?_
    rw [Trail.IsActive, activeFrom_append]
    exact ⟨hi₁, ⟨fun h' => absurd h' hc, fun _ => hkS⟩, hT₂⟩

end Cslib.MachineLearning.GraphicalModels
