/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.BetweennessCentrality
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Sym
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Brandes's dependency accumulation for undirected betweenness

The paths in the counting proofs are stored from the target back to the source. Thus
removing the first edge of the stored walk removes its last edge in breadth-first order.

`sigma_recurrence` partitions those walks by predecessor. `successor_sum` proves the
backward recurrence for dependencies. `centrality_eq` identifies their sum with the
unordered-pair definition; `allScores_spec` verifies the executable distance, count and
dependency passes against that same definition. Brandes assumes connected graphs in §2; the
zero contribution from unreachable pairs here is the componentwise extension.
-/
namespace SimpleGraph.Brandes
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def marked {t s : V} (v : Option V) (p : G.Walk t s) : Bool :=
  match v with
  | none => true
  | some x => decide (x ∈ p.support)

private def countLen (s t : V) (n : ℕ) (v : Option V) :=
  ((G.finsetWalkLength n t s).filter fun p => marked G v p).card

private lemma split_count (s t : V) (n : ℕ) (v : Option V) (skip : v ≠ some t) :
    countLen G s t (n + 1) v = ∑ u : G.neighborSet t, countLen G s u n v := by
  classical
  rw [countLen, finsetWalkLength, filter_biUnion, card_biUnion]
  · apply sum_congr rfl; intro u _; rw [filter_map, card_map]; unfold countLen
    congr 1; ext p; simp only [mem_filter]
    cases v with
    | none => rfl
    | some x =>
      have ne : x ≠ t := fun e => skip (congrArg some e)
      simp only [Function.comp_apply, marked, decide_eq_true_eq, and_congr_right_iff]
      intro _; change x ∈ t :: p.support ↔ _; simp [ne]
  · intro a _ b _ ne; apply Finset.disjoint_left.mpr; intro p pa pb
    obtain ⟨w, _, eq⟩ := mem_map.mp (mem_filter.mp pa).1
    obtain ⟨z, _, eq'⟩ := mem_map.mp (mem_filter.mp pb).1
    have same : Walk.cons a.prop w = Walk.cons b.prop z := eq.trans eq'.symm
    exact ne (Subtype.ext ((Walk.cons.injEq ..).mp same).1)

/-- **Shortest-path multiplicity.** Count the walks of minimum length between two
vertices. The empty walk counts once at the source; an unreachable target has count zero,
even though the natural-valued graph distance also takes the value zero there.

Source: Ulrik Brandes, [*A Faster Algorithm for Betweenness Centrality*, §3, Lemma 3, pp. 5–6](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=6). -/
public noncomputable def sigma (s t : V) : ℕ := countLen G s t (G.dist t s) none

private noncomputable def hits (s t v : V) := countLen G s t (G.dist t s) (some v)

/-- **Predecessors in the shortest-path DAG.** An edge from `u` to `t` belongs to the
DAG rooted at `s` when it advances the distance from `s` by exactly one. Unreachable
vertices contribute no such edges.

Source: Brandes, [§3, pp. 5–6](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=5), predecessor sets. -/
@[expose] public def Pred (s u t : V) : Prop := G.Adj t u ∧ G.dist u s + 1 = G.dist t s

private theorem no_walk {s t : V} {n} (small : n < G.dist t s) (v : Option V) :
    countLen G s t n v = 0 := by
  rw [countLen, card_eq_zero, eq_empty_iff_forall_notMem]; intro p m
  exact small.not_ge ((G.dist_le p).trans_eq (mem_finsetWalkLength_iff.mp (mem_filter.mp m).1))

private lemma zero_count {s t : V} (ne : t ≠ s) (v : Option V) : countLen G s t 0 v = 0 := by
  simp [countLen, finsetWalkLength, ne]

private lemma count_rec (s t : V) (ne : t ≠ s) (v : Option V) (skip : v ≠ some t) :
    countLen G s t (G.dist t s) v = ∑ u, if G.Adj t u ∧ G.dist u s + 1 = G.dist t s then
      countLen G s u (G.dist u s) v else 0 := by
  classical
  cases d : G.dist t s with
  | zero => simp [zero_count G ne]
  | succ n =>
    rw [split_count G s t n v skip,
      ← sum_subtype (p := fun x => x ∈ G.neighborSet t) (G.neighborFinset t)
        (fun u => G.mem_neighborFinset t u) (fun u => countLen G s u n v)]
    have nb : G.neighborFinset t = univ.filter (G.Adj t) := by ext u; simp
    rw [nb, sum_filter]; apply sum_congr rfl
    intro u _; by_cases e : G.Adj t u
    · have near := e.diff_dist_adj (u := s)
      rw [G.dist_comm (u := s) (v := t), G.dist_comm (u := s) (v := u), d] at near
      by_cases eq : G.dist u s = n
      · simp [e, eq]
      · have small : n < G.dist u s := by rcases near with h | h | h <;> omega
        simp [e, eq, no_walk G small v]
    · simp [e]

/-- **Forward shortest-path count recurrence.** At a vertex other than the source,
partition the shortest paths by their penultimate vertex. This holds also for unreachable
vertices, where the sum and the multiplicity both vanish.

Source: Brandes, [§3, Lemma 3, p. 6](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=6). -/
public theorem sigma_recurrence (s t : V) (ne : t ≠ s) :
    sigma G s t = ∑ u, if G.Adj t u ∧ G.dist u s + 1 = G.dist t s then sigma G s u else 0 :=
  count_rec G s t ne none (by simp)

/-- **Source multiplicity.** There is exactly one shortest walk from a source to itself.

Source: Brandes, [Algorithm 1, p. 10](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=10), initialization. -/
public theorem sigma_self (s : V) : sigma G s s = 1 := by
  simp [sigma, countLen, marked, finsetWalkLength]

/-- **Positive count precisely on the reachable component.** This justifies divisions by
the target multiplicity on genuine shortest-path edges.

Source: Brandes, [§3, pp. 5–6](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=5), for shortest-path counts. -/
public theorem sigma_pos (s t : V) : 0 < sigma G s t ↔ G.Reachable t s := by
  simp only [sigma, countLen, marked, card_pos]
  constructor
  · rintro ⟨p, _⟩; exact ⟨p⟩
  · intro r; obtain ⟨p, eq⟩ := r.exists_walk_length_eq_dist
    exact ⟨p, mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr eq, trivial⟩⟩

/-- **Fraction of shortest paths credited to a vertex.** The target does not earn credit
for itself. A source acting as the measured vertex is permitted here for the internal
accumulator, but it is excluded when computing that vertex's betweenness.

Source: Brandes, [§§2–4, pp. 3–7](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7), for interior vertices; the source-inclusive convention here describes Algorithm 1's internal accumulator. -/
public noncomputable def credit (s v t : V) : ℚ :=
  if v = t then 0 else (hits G s t v : ℚ) / sigma G s t

/-- **Single-source dependency.** Sum the fractions of shortest paths from `s` to targets
other than `v` that pass through `v`. Unreachable pairs contribute zero.

Source: Brandes, [§4, pp. 6–7](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7), for single-source accumulation; the unreachable-case convention is the extension here. -/
public noncomputable def dependency (s v : V) : ℚ := ∑ t, credit G s v t

/-- **Predecessor's share of a target.** If `v` is a predecessor of `w`, the fraction
of shortest paths reaching `w` from `v` is the ratio of the two path multiplicities.
All other entries are zero.

Source: Brandes, [§4, Theorem 6, pp. 7–8](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7). -/
public noncomputable def weight (s v w : V) : ℚ :=
  if G.Adj w v ∧ G.dist v s + 1 = G.dist w s then (sigma G s v : ℚ) / sigma G s w else 0

private lemma hits_self (s t : V) : hits G s t t = sigma G s t := by
  simp [hits, sigma, countLen, marked, Walk.start_mem_support]
private lemma hits_zero {s t v : V} (no : sigma G s t = 0) : hits G s t v = 0 := by
  have sub : hits G s t v ≤ sigma G s t := by
    unfold hits sigma countLen; apply card_le_card
    exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, rfl⟩
  omega
private lemma hits_far {s t v : V} (far : G.dist t s < G.dist v s) : hits G s t v = 0 := by
  apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro p hp
  obtain ⟨walk, visit⟩ := mem_filter.mp hp
  have m : v ∈ p.support := of_decide_eq_true visit
  exact far.not_ge (((G.dist_le (p.dropUntil v m)).trans (p.length_dropUntil_le_length m)).trans_eq
    (mem_finsetWalkLength_iff.mp walk))
private lemma hits_at_source {s v : V} (ne : v ≠ s) : hits G s s v = 0 := by
  suffices ∀ p : G.Walk s s, p.Nil → v ∉ p.support by
    simpa [hits, countLen, marked, finsetWalkLength] using this
  rintro _ ⟨⟩; simpa using ne

-- Include the endpoint on the diagonal. Even an unreachable vertex gets an auxiliary
-- diagonal one; it has no incident predecessor edges, so this never creates real credit.
private noncomputable def visits (s : V) : Matrix V V ℚ :=
  fun v t => if v = t then 1 else (hits G s t v : ℚ) / sigma G s t
private noncomputable def transition (s : V) : Matrix V V ℚ := fun v w => weight G s v w
private lemma visits_times (s v t : V) : visits G s v t * sigma G s t = hits G s t v := by
  by_cases eq : v = t; · subst v; simp [visits, hits_self]
  by_cases zero : sigma G s t = 0; · simp [visits, eq, hits_zero G zero, zero]
  rw [visits, ite_eq_right eq]; exact div_mul_cancel₀ _ (by exact_mod_cast zero)
private lemma visits_eq (s v t : V) :
    visits G s v t = (if v = t then 1 else 0) + credit G s v t := by
  by_cases eq : v = t <;> simp [visits, credit, eq]

private lemma product_entry (s v t : V) : (visits G s * transition G s) v t =
    (∑ u, if G.Adj t u ∧ G.dist u s + 1 = G.dist t s then (hits G s u v : ℚ) else 0) /
      sigma G s t := by
  rw [Matrix.mul_apply, div_eq_mul_inv, Finset.sum_mul]; apply sum_congr rfl; intro u _
  by_cases ok : G.Adj t u ∧ G.dist u s + 1 = G.dist t s
  · simp only [transition, weight, ite_eq_left ok]; rw [div_eq_mul_inv, ← mul_assoc, visits_times]
  · simp [transition, weight, ok]

private lemma forward_matrix (s : V) : visits G s = 1 + visits G s * transition G s := by
  ext v t; rw [Matrix.add_apply, Matrix.one_apply, product_entry]
  by_cases eq : v = t
  · subst v
    have vanish : (∑ u, if G.Adj t u ∧ G.dist u s + 1 = G.dist t s then
        (hits G s u t : ℚ) else 0) = 0 := by
      apply sum_eq_zero; intro u _; split_ifs with h
      · rw [hits_far G (by omega : G.dist u s < G.dist t s), Nat.cast_zero]
      · rfl
    simp [visits, vanish]
  by_cases src : t = s
  · subst t; simp [visits, eq, hits_at_source G eq]
  have count := count_rec G s t src (some v) (fun e => eq (Option.some.inj e))
  have split : (hits G s t v : ℚ) = ∑ u, if G.Adj t u ∧ G.dist u s + 1 = G.dist t s then
      (hits G s u v : ℚ) else 0 := by
    unfold hits; rw [count, Nat.cast_sum]; apply sum_congr rfl; intro u _; split_ifs <;> simp
  simp [visits, eq, split]

-- The forward identity A = I + A P gives A (I-P) = I. For finite square matrices a
-- left inverse is also a right inverse, hence A = I + P A. This exchanges the last-edge
-- count for the first-successor accumulation without choosing a unique shortest path.
private lemma backward_matrix (s : V) : visits G s = 1 + transition G s * visits G s := by
  have left : visits G s * (1 - transition G s) = 1 := by
    rw [mul_sub, mul_one, sub_eq_iff_eq_add]; exact forward_matrix G s
  have right := mul_eq_one_comm.mp left
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at right; exact right

/-- **Brandes's reverse dependency recurrence.** Multiply each successor's dependency
plus one by the predecessor's share of its shortest paths, then add. A farthest reachable
vertex has an empty successor sum; multiple shortest paths split the credit by their
multiplicities rather than by the number of immediate predecessors.

Source: Brandes, [§4, Theorem 6, pp. 7–8](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7). -/
public theorem recurrence (s v : V) :
    dependency G s v = ∑ w, weight G s v w * (1 + dependency G s w) := by
  have e (t : V) : credit G s v t = ∑ w, weight G s v w * visits G s w t := by
    have h := congrArg (fun M : Matrix V V ℚ => M v t) (backward_matrix G s)
    change visits G s v t = (1 + transition G s * visits G s) v t at h
    rw [visits_eq, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply] at h
    exact add_left_cancel h
  unfold dependency; simp_rw [e]; rw [Finset.sum_comm]; apply sum_congr rfl; intro w _
  rw [← Finset.mul_sum]; congr 1; simp_rw [visits_eq]; rw [Finset.sum_add_distrib]; simp

private def term (v a b : V) : ℚ :=
  match (List.range (Fintype.card V)).find? (fun n => (G.finsetWalkLength n a b).Nonempty) with
  | none => 0
  | some n => ((G.finsetWalkLength n a b).filter fun p => v ∈ p.support).card /
      ((G.finsetWalkLength n a b).card : ℚ)

private lemma term_eq (v a b : V) : term G v a b = (hits G b a v : ℚ) / sigma G b a := by
  unfold term hits sigma countLen
  by_cases reach : G.Reachable a b
  · obtain ⟨p, hp⟩ := reach.exists_walk_length_eq_dist
    have below := (p.isPath_of_length_eq_dist hp).length_lt_natCard
    rw [Nat.card_eq_fintype_card, hp] at below
    have found : (List.range (Fintype.card V)).find?
        (fun n => decide (G.finsetWalkLength n a b).Nonempty) = some (G.dist a b) := by
      apply List.find?_range_eq_some.mpr
      refine ⟨decide_eq_true ⟨p, mem_finsetWalkLength_iff.mpr hp⟩, List.mem_range.mpr below, ?_⟩
      intro j lt; simp only [Bool.not_eq_true', decide_eq_false_iff_not]; rintro ⟨q, m⟩
      exact lt.not_ge ((G.dist_le q).trans_eq (mem_finsetWalkLength_iff.mp m))
    rw [found]; simp [marked]
  · have empty (n) : G.finsetWalkLength n a b = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun p _ => reach ⟨p⟩
    simp [empty]; split <;> rfl

private lemma count_reverse (s t : V) (v : Option V) :
    countLen G s t (G.dist t s) v = countLen G t s (G.dist s t) v := by
  let e : G.Walk t s ≃ G.Walk s t :=
    ⟨Walk.reverse, Walk.reverse, Walk.reverse_reverse, Walk.reverse_reverse⟩
  apply Finset.card_equiv e; intro p; simp only [mem_filter, mem_finsetWalkLength_iff]
  change (_ ∧ _) ↔ p.reverse.length = _ ∧ marked G v p.reverse = true
  rw [Walk.length_reverse, G.dist_comm (u := t) (v := s)]; cases v <;> simp [marked]

private lemma term_symm (v s t : V) : term G v s t = term G v t s := by
  rw [term_eq, term_eq]; unfold hits sigma
  rw [count_reverse G t s (some v), count_reverse G t s none]

-- For an arbitrary function on unordered pairs, splitting the off-diagonal square
-- into its two strict triangles gives the factor of two without choosing orientations.
omit [Fintype V] in
private lemma twice_unordered (ord : LinearOrder V) (S : Finset V) (F : Sym2 V → ℚ) :
    2 * (∑ p ∈ S.sym2 with ¬p.IsDiag, F p) = ∑ a ∈ S, ∑ b ∈ S, if a = b then 0 else F s(a, b) := by
  classical
  let _ : LinearOrder V := ord
  let f (a b : V) : ℚ := if a < b then F s(a, b) else 0
  have sets : (S.offDiag.filter (fun p => p.1 < p.2)) = ((S ×ˢ S).filter fun p => p.1 < p.2) := by
    ext ⟨a, b⟩; simp [mem_offDiag]; grind
  have one : (∑ p ∈ S.sym2 with ¬p.IsDiag, F p) = ∑ a ∈ S, ∑ b ∈ S, f a b := by
    calc
      _ = ∑ p ∈ S.offDiag with p.1 < p.2, F s(p.1, p.2) := by
        convert! sum_sym2_filter_not_isDiag S F using 2; ext; simp only [mem_filter]
      _ = _ := by rw [sets, sum_filter, sum_product]
  have swap : (∑ a ∈ S, ∑ b ∈ S, f a b) = ∑ a ∈ S, ∑ b ∈ S, f b a := sum_comm
  rw [two_mul, one]; conv_lhs => rhs; rw [swap]
  rw [← sum_add_distrib]; apply sum_congr rfl; intro a _
  rw [← sum_add_distrib]; apply sum_congr rfl; intro b _
  rcases lt_trichotomy a b with lt | rfl | gt
  · simp [f, lt, lt.ne, lt.asymm]
  · simp [f]
  · simp [f, gt, gt.ne.symm, gt.asymm, Sym2.eq_swap]

/-- **Accumulating to the existing undirected betweenness centrality.** Each source other
than the measured vertex contributes its dependency. The sum is twice the unnormalized
betweenness in `SimpleGraph.betweennessCentrality`, because that definition uses unordered
endpoint pairs, excludes both endpoints, and gives disconnected pairs no credit.

Source: Brandes, [§4, pp. 7–9](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=9), undirected double counting following Theorem 6. -/
public theorem centrality_eq (v : V) :
    G.betweennessCentrality v = (∑ s ∈ univ.erase v, dependency G s v) / 2 := by
  let S := (univ : Finset V).erase v
  let F := Sym2.lift ⟨term G v, term_symm G v⟩
  apply (eq_div_iff (by decide : (2:ℚ) ≠ 0)).mpr
  change (∑ p ∈ S.sym2 with ¬p.IsDiag, F p) * 2 = ∑ s ∈ S, dependency G s v
  let ord := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  rw [mul_comm, twice_unordered ord]; apply sum_congr rfl; intro s sm
  have sv := (mem_erase.mp sm).1
  unfold dependency; rw [← sum_erase univ (a := v) (f := credit G s v) (by simp [credit])]
  apply sum_congr rfl; intro t tm; have vt := (mem_erase.mp tm).1.symm
  by_cases eq : s = t
  · subst t; simp [credit, vt, hits_at_source G sv.symm]
  · rw [ite_eq_right eq]; change term G v s t = _; rw [term_symm, term_eq, credit, ite_eq_right vt]

section Layers

/-- **Breadth-first balls.** Start with the singleton source. Each round retains old
vertices and adds every vertex with a neighbor already seen. This uses only adjacency;
it does not enumerate walks.

Source: Brandes, [§3, pp. 5–6](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=6), breadth-first discovery in unweighted graphs. -/
@[expose] public def seen (s : V) : ℕ → Finset V
  | 0 => {s}
  | n + 1 => let prev := seen s n; prev ∪ univ.filter fun t => ∃ u ∈ prev, G.Adj t u

/-- **Breadth-first discovery radius.** A vertex is seen in at most `n` steps exactly
when it has a walk to the source of length at most `n`. This equivalence also characterizes
non-discovery in a disconnected graph.

Source: Brandes, [§3, pp. 5–6](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=6); the finite ball invariant is proved here. -/
public theorem seen_spec (s t : V) (n : ℕ) : t ∈ seen G s n ↔ ∃ p : G.Walk t s, p.length ≤ n := by
  induction n generalizing t with
  | zero =>
    rw [seen, mem_singleton]; constructor
    · rintro rfl; exact ⟨.nil, le_rfl⟩
    · rintro ⟨p, h⟩; exact p.eq_of_length_eq_zero (by omega)
  | succ n ih =>
    simp only [seen, mem_union, mem_filter, mem_univ, true_and]; constructor
    · rintro (old | ⟨u, old, e⟩)
      · obtain ⟨p, h⟩ := (ih t).mp old; exact ⟨p, by omega⟩
      · obtain ⟨p, h⟩ := (ih u).mp old; exact ⟨.cons e p, Nat.succ_le_succ h⟩
    · rintro ⟨p, h⟩; cases p with
      | nil => exact Or.inl ((ih _).mpr ⟨.nil, Nat.zero_le _⟩)
      | @cons u w z e q => exact Or.inr ⟨w, (ih w).mpr ⟨q, Nat.le_of_succ_le_succ h⟩, e⟩

/-- **Finite distance label.** Find the first breadth-first ball containing the vertex;
use zero when no ball contains it, matching Mathlib's natural-valued graph distance.
The forward count distinguishes this fallback from the true source.

Source: Brandes, [§3, pp. 5–6](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=6); the disconnected-case convention is Mathlib's. -/
@[expose] public def level (s t : V) : ℕ :=
  ((List.range (Fintype.card V)).find? fun n => decide (t ∈ seen G s n)).getD 0

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma dist_bound (s t : V) : G.dist t s < Fintype.card V := by
  by_cases r : G.Reachable t s
  · obtain ⟨p, h⟩ := r.exists_walk_length_eq_dist
    simpa [h, Nat.card_eq_fintype_card] using (p.isPath_of_length_eq_dist h).length_lt_natCard
  · rw [dist_eq_zero_of_not_reachable r]; exact Fintype.card_pos_iff.mpr ⟨s⟩

/-- **Distance-label correctness.** The finite breadth-first label equals graph distance
on all inputs, including vertices outside the source component.

Source: Brandes, [§3, pp. 5–6](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=6), for the distance layers. -/
public theorem level_spec (s t : V) : level G s t = G.dist t s := by
  unfold level; by_cases r : G.Reachable t s
  · obtain ⟨p, eq⟩ := r.exists_walk_length_eq_dist
    have find : (List.range (Fintype.card V)).find? (fun n => decide (t ∈ seen G s n)) =
        some (G.dist t s) := by
      apply List.find?_range_eq_some.mpr
      refine ⟨decide_eq_true ((seen_spec ..).mpr ⟨p, eq.le⟩),
        List.mem_range.mpr (dist_bound G s t), ?_⟩
      intro j lt; simp only [Bool.not_eq_true', decide_eq_false_iff_not]; intro m
      obtain ⟨q, h⟩ := (seen_spec ..).mp m; exact lt.not_ge ((G.dist_le q).trans h)
    rw [find]; rfl
  · have find : (List.range (Fintype.card V)).find? (fun n => decide (t ∈ seen G s n)) = none := by
      apply List.find?_eq_none.mpr; intro j _; simp only [decide_eq_true_eq]; intro m
      obtain ⟨q, _⟩ := (seen_spec ..).mp m; exact r ⟨q⟩
    rw [find, dist_eq_zero_of_not_reachable r]; rfl

end Layers

-- A materialized row prevents a recursive table lookup from expanding into a new
-- shortest-path search. The input list determines storage order only; sums use finsets.
local notation "row" => fun (xs : List V) (f : V → _) => List.map (fun x => (x, f x)) xs
local notation "get" => fun (r : List (V × _)) (x : V) => Option.getD (List.lookup x r) 0
omit [Fintype V] in
private lemma lookup_row {A : Type*} [Zero A] (xs : List V) (f : V → A) {v : V} (m : v ∈ xs) :
    get (row xs f) v = f v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x = v
    · subst x; simp
    · have h : (v == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
      simpa [List.lookup_cons, h] using
        ih ((List.mem_cons.mp m).resolve_left (Ne.symm eq))

/-- **Shared distance pass for one source.** Each round expands the current ball once
and records its index for newly discovered vertices. Already discovered labels are kept;
vertices never discovered retain the natural-distance fallback value zero.

Source: Brandes, [§3 and Algorithm 1, pp. 6, 10](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=10), breadth-first discovery; the implementation here stores whole layers. -/
@[expose] public def breadth (xs : List V) (s : V) : ℕ → Finset V × List (V × ℕ)
  | 0 => ({s}, row xs fun _ => 0)
  | n + 1 =>
    let prev := breadth xs s n
    let now := prev.1 ∪ univ.filter fun t => ∃ u ∈ prev.1, G.Adj t u
    (now, row xs fun t => if t ∈ now ∧ t ∉ prev.1 then n + 1 else get prev.2 t)

private lemma breadth_seen (xs : List V) (s : V) (n : ℕ) : (breadth G xs s n).1 = seen G s n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [breadth, seen, ih]

private lemma breadth_invariant (xs : List V) (full : ∀ x, x ∈ xs) (s t : V) (n : ℕ) :
    get (breadth G xs s n).2 t = if t ∈ seen G s n then G.dist t s else 0 := by
  induction n with
  | zero => rw [breadth, lookup_row _ _ (full t), seen]; split_ifs with h
            · obtain rfl := mem_singleton.mp h; simp
            · rfl
  | succ n ih =>
    rw [breadth, lookup_row _ _ (full t)]; simp only [breadth_seen]
    change (if t ∈ seen G s (n + 1) ∧ t ∉ seen G s n then n + 1 else _) = _
    dsimp only at ih
    rw [ih]; by_cases old : t ∈ seen G s n
    · have now : t ∈ seen G s (n + 1) := mem_union_left _ old
      simp [now, old]
    · by_cases now : t ∈ seen G s (n + 1)
      · obtain ⟨p, h⟩ := (seen_spec ..).mp now
        have le := (G.dist_le p).trans h
        obtain ⟨q, eq⟩ := (show G.Reachable t s from ⟨p⟩).exists_walk_length_eq_dist
        have gt : n < G.dist t s := by
          by_contra! bad; exact old ((seen_spec ..).mpr ⟨q, eq.le.trans bad⟩)
        simp [now, old, show G.dist t s = n + 1 by omega]
      · simp [now, old]

/-- **Distance pass correctness.** If the storage list contains every vertex, then after $|V|$
rounds, looking up a vertex in the distance table (with default zero) gives its graph distance to
the source. The computation uses only adjacency and membership.

Source: Brandes, [§3 and Algorithm 1, pp. 6, 10](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=10); correctness for disconnected inputs is derived here. -/
public theorem breadth_spec (xs : List V) (full : ∀ x, x ∈ xs) (s t : V) :
    (((breadth G xs s (Fintype.card V)).2).lookup t).getD 0 = G.dist t s := by
  change get _ _ = _; rw [breadth_invariant G xs full]; split_ifs with m; · rfl
  suffices no : ¬G.Reachable t s from (dist_eq_zero_of_not_reachable no).symm
  intro r; obtain ⟨p, h⟩ := r.exists_walk_length_eq_dist
  exact m ((seen_spec ..).mpr ⟨p, h.le.trans (dist_bound G s t).le⟩)

/-- **Forward layer sweep.** Store one natural count per entry of the vertex list. The initial row
assigns one to the source and zero elsewhere. With any supplied labeling, round $n+1$ updates
vertices labeled $n+1$ by summing the stored counts of adjacent vertices one layer earlier; other
entries are kept.

Source: Brandes, [§3, Lemma 3, p. 6 and Algorithm 1, p. 10](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=6). -/
@[expose] public def forward (xs : List V) (s : V) (d : V → ℕ) : ℕ → List (V × ℕ)
  | 0 => row xs (fun x => if x = s then 1 else 0)
  | n + 1 =>
    let prev := forward xs s d n
    row xs fun t => if d t = n + 1 then
      ∑ u, if G.Adj t u ∧ d u + 1 = d t then get prev u else 0
    else get prev t

/-- **Forward sweep invariant.** Assume the storage list contains all vertices and the supplied
labels are the graph distances to the source. After round $n$, every vertex at distance at most
$n$ has its exact shortest-path count. At label zero an unreachable vertex has count zero, unlike
the source.

Source: Brandes, [§3, Lemma 3, p. 6](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=6); the stored-row invariant is derived here. -/
public theorem forward_spec (xs : List V) (full : ∀ x, x ∈ xs) (s : V) (d : V → ℕ)
    (hd : ∀ x, d x = G.dist x s) (n : ℕ) (t : V) (le : d t ≤ n) :
    ((forward G xs s d n).lookup t).getD 0 = sigma G s t := by
  change get (forward G xs s d n) t = _
  induction n generalizing t with
  | zero =>
    rw [forward, lookup_row _ _ (full _)]; by_cases eq : t = s
    · subst t; simp [sigma_self]
    · have z : G.dist t s = 0 := by rw [← hd]; omega
      simp [eq, sigma, z, zero_count G eq]
  | succ n ih =>
    rw [forward, lookup_row _ _ (full _)]; split_ifs with layer
    · have ne : t ≠ s := by rintro rfl; rw [hd, dist_self] at layer; omega
      rw [sigma_recurrence G s t ne]; apply sum_congr rfl; intro u _
      simp_rw [← hd]; split_ifs with e; · exact ih u (by omega)
      rfl
    · exact ih t (by omega)

/-- **Reverse layer sweep.** Starting from zero, round $k+1$ updates stored vertices at label
$|V|-(k+1)$, using natural subtraction. It sums over neighbors one label deeper, weighting one
plus their stored value by the ratio of the two supplied counts. Other entries are kept. Exact
distance labels and multiplicities give the dependency computation (`backward_spec`).

Source: Brandes, [§4, Theorem 6 and Algorithm 1, pp. 7–10](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7). -/
@[expose] public def backward (xs : List V) (d c : V → ℕ) : ℕ → List (V × ℚ)
  | 0 => row xs fun _ => 0
  | k + 1 =>
    let prev := backward xs d c k
    row xs fun v => if d v = Fintype.card V - (k + 1) then
      ∑ w, if G.Adj w v ∧ d v + 1 = d w then (c v : ℚ) / c w * (1 + get prev w) else 0
    else get prev v

/-- **Reverse sweep invariant.** Assume the storage list contains every vertex and that the labels
and counts are the true distances and shortest-path counts from the source. After $k\le |V|$
backward rounds, every vertex $v$ with $|V|\le k+d(v)$ has its exact dependency, where $d(v)$ is
its distance label.

Source: Brandes, [§4, Theorem 6, pp. 7–9](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7); the invariant verifies the implementation here. -/
public theorem backward_spec (xs : List V) (full : ∀ x, x ∈ xs) (s : V) (d c : V → ℕ)
    (hd : ∀ x, d x = G.dist x s) (hc : ∀ x, c x = sigma G s x)
    (k : ℕ) (bound : k ≤ Fintype.card V) (v : V) (processed : Fintype.card V ≤ k + d v) :
    ((backward G xs d c k).lookup v).getD 0 = dependency G s v := by
  change get (backward G xs d c k) v = _
  induction k generalizing v with
  | zero => have lt := dist_bound G s v; rw [← hd] at lt; omega
  | succ k ih =>
    rw [backward, lookup_row _ _ (full _)]; split_ifs with layer
    · rw [recurrence]; apply sum_congr rfl; intro w _; unfold weight; simp_rw [← hd, ← hc]
      split_ifs with step
      · dsimp only at ih
        rw [ih (by omega) w (by omega)]
      · simp
    · exact ih (by omega) v (by omega)

/-- **Executable per-source computation.** Materialize distances, sweep counts forward,
then sweep dependencies backward. Inputs are a full list of vertices and an adjacency
decider; the implementation never lists shortest paths. It is a reference layer algorithm,
not a claim of the running time of Brandes's sparse adjacency-list implementation.

Source: Brandes, [§4, Algorithm 1, p. 10](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=10), forward counting followed by reverse accumulation. -/
@[expose] public def sourceTable (xs : List V) (s : V) : List (V × ℚ) :=
  let d := (breadth G xs s (Fintype.card V)).2
  let c := forward G xs s (get d) (Fintype.card V)
  backward G xs (get d) (get c) (Fintype.card V)

/-- **Per-source table correctness.** Every lookup in a full enumeration recovers the
mathematical dependency, including an exact zero for an unreachable vertex.

Source: Brandes, [§4, pp. 7–10](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7). -/
public theorem source_spec (xs : List V) (full : ∀ x, x ∈ xs) (s v : V) :
    ((sourceTable G xs s).lookup v).getD 0 = dependency G s v := by
  let d := get (breadth G xs s (Fintype.card V)).2
  have hd (x) : d x = G.dist x s := breadth_spec G xs full s x
  apply backward_spec G xs full s d _ hd _ _ le_rfl v (by omega)
  intro x; apply forward_spec G xs full s d hd; rw [hd]; exact (dist_bound G s x).le

/-- **Executable vertex betweenness.** Accumulate the per-source scores other than the
measured vertex's own row, then divide by two for unordered pairs.

Source: Brandes, [§4, pp. 9–10](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=9), undirected normalization. -/
@[expose] public def evaluate (xs : List V) (v : V) : ℚ :=
  (∑ s ∈ univ.erase v, ((sourceTable G xs s).lookup v).getD 0) / 2

/-- **End-to-end equality with undirected betweenness.** If the storage list contains every vertex
of a finite simple graph, the adjacency-based layer computation at each vertex equals
`SimpleGraph.betweennessCentrality` there. The list need not be duplicate-free for this
single-vertex computation.

Source: Brandes, [§4, Theorem 6 and Algorithm 1, pp. 7–10](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7); the identification with the library definition is proved here. -/
public theorem evaluate_spec (xs : List V) (full : ∀ x, x ∈ xs) (v : V) :
    evaluate G xs v = G.betweennessCentrality v := by
  rw [centrality_eq]; unfold evaluate; simp_rw [source_spec G xs full]

/-- **Successor set for dependency accumulation.** These are adjacent vertices exactly
one distance layer farther from the source. Edges within a layer have no effect.

Source: Brandes, [§4, Theorem 6, p. 7](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7), the successors indexed by their predecessor sets. -/
public noncomputable def successors (s v : V) :=
  univ.filter fun w => G.Adj w v ∧ G.dist v s + 1 = G.dist w s

omit [DecidableEq V] in
/-- **Successors are exactly the reverse predecessor relation.** This relates iteration
over the finite set to an edge of the shortest-path DAG.

Source: Brandes, [§3, pp. 5–6 and §4, p. 7](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7). -/
public theorem mem_successors (s v w : V) : w ∈ successors G s v ↔ Pred G s v w := by
  simp [successors, Pred]

/-- **Brandes's successor-sum formula.** The multiplicity in the numerator is that of
the current vertex. The denominator is the successor's multiplicity, not its degree or
the number of predecessors. This includes endpoints and disconnected components under
the accumulator convention above.

Source: Brandes, [§4, Theorem 6, pp. 7–8](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7). -/
public theorem successor_sum (s v : V) : dependency G s v =
    ∑ w ∈ successors G s v, (sigma G s v : ℚ) / sigma G s w * (1 + dependency G s w) := by
  rw [recurrence, successors, sum_filter]; apply sum_congr rfl; intro w _
  unfold weight; split_ifs <;> simp

/-- **Unit mass at a reachable nonsource target.** Summing the predecessor shares for
a target gives one: the shortest paths into it are partitioned by their final edge.

Source: Brandes, [§3, Lemma 3 and §4, Theorem 6, pp. 6–8](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=6). -/
public theorem incoming_sum (s t : V) (ne : t ≠ s) (r : G.Reachable t s) :
    ∑ u, weight G s u t = 1 := by
  have nz : (sigma G s t : ℚ) ≠ 0 := by exact_mod_cast ((sigma_pos G s t).mpr r).ne'
  have sum : (∑ u, if G.Adj t u ∧ G.dist u s + 1 = G.dist t s then (sigma G s u : ℚ) else 0) =
      sigma G s t := by
    exact_mod_cast (sigma_recurrence G s t ne).symm
  rw [← div_self nz, ← sum]; rw [div_eq_mul_inv, Finset.sum_mul]; apply sum_congr rfl; intro u _
  rw [sum]; unfold weight; split_ifs <;> simp [div_eq_mul_inv]

/-- **Uniqueness of the backward sweep.** Any rational table satisfying the successor
equations for a fixed source equals its dependency table. This does not assume a tie order
within any distance layer.

Source: Brandes, [§4, Theorem 6 and Corollary 7, pp. 7–9](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7); uniqueness is derived by reverse-layer induction. -/
public theorem unique_dependency (s : V) (f : V → ℚ) (spec : ∀ v, f v =
    ∑ w ∈ successors G s v, (sigma G s v : ℚ) / sigma G s w * (1 + f w)) (v : V) :
    f v = dependency G s v := by
  rw [spec v, successor_sum]; apply sum_congr rfl; intro w wm
  have h := ((mem_successors G s v w).mp wm).2; have bound := dist_bound G s w
  have dec : Fintype.card V - G.dist w s < Fintype.card V - G.dist v s := by omega
  rw [unique_dependency s f spec w]
termination_by Fintype.card V - G.dist v s

/-- **No credit outside the source component.** A shortest walk can visit only vertices
that can reach the source. This includes the case of an isolated measured vertex.

Source: Brandes, [§§3–4, pp. 5–9](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=7); the disconnected-case extension is proved here. -/
public theorem dependency_unreachable (s v : V) (no : ¬ G.Reachable v s) :
    dependency G s v = 0 := by
  apply sum_eq_zero; intro t _
  have zero : hits G s t v = 0 := by
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro p m
    exact no ⟨p.dropUntil v (of_decide_eq_true (mem_filter.mp m).2)⟩
  simp [credit, zero]

/-- **Source-row total.** The internal source accumulator counts the other reachable
vertices. This value is deliberately not added to the source vertex's betweenness.

Source: Brandes, [§4 and Algorithm 1, pp. 9–10](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=10), exclusion of the source from accumulation; the identity is derived here. -/
public theorem source_total (s : V) :
    dependency G s s = ((univ.erase s).filter fun t => 0 < sigma G s t).card := by
  unfold dependency; rw [← sum_erase univ (a := s) (f := credit G s s) (by simp [credit])]
  have eq (t : V) (m : t ∈ univ.erase s) : credit G s s t = if 0 < sigma G s t then 1 else 0 := by
    have hit : hits G s t s = sigma G s t := by
      simp [hits, sigma, countLen, marked, Walk.end_mem_support]
    rw [credit, ite_eq_right (Ne.symm (mem_erase.mp m).1), hit]; split_ifs with pos
    · exact div_self (by exact_mod_cast pos.ne')
    · simp [show sigma G s t = 0 by omega]
  rw [sum_congr rfl eq]; simp

/-- **All undirected centralities in one table.** Run the single-source computation once per
occurrence in the supplied vertex list. Each pass adds that source’s dependency at each listed
vertex other than the source, and the final table divides by two. The result gives the undirected
centralities when the list contains every vertex exactly once (`allScores_spec`).

Source: Brandes, [§4, Algorithm 1 and undirected normalization, pp. 9–10](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=9). -/
@[expose] public def allScores (xs : List V) : List (V × ℚ) :=
  let total := accumulate xs
  row xs fun v => get total v / 2
where
  /-- Accumulate the unhalved scores over the given list of sources. -/
  accumulate : List V → List (V × ℚ)
    | [] => row xs fun _ => 0
    | s :: rest =>
      let prev := accumulate rest
      let dep := sourceTable G xs s
      row xs fun v => get prev v + if s = v then 0 else get dep v

private lemma aggregate_spec (xs : List V) (full : ∀ x, x ∈ xs) (sources : List V)
    (nd : sources.Nodup) (v : V) : get (allScores.accumulate G xs sources) v =
      ∑ s ∈ sources.toFinset, if s = v then 0 else dependency G s v := by
  induction sources with
  | nil => simp [allScores.accumulate, lookup_row _ _ (full v)]
  | cons s rest ih =>
    rw [allScores.accumulate, lookup_row _ _ (full v)]
    dsimp only at ih ⊢
    rw [ih (List.nodup_cons.mp nd).2, List.toFinset_cons,
      sum_insert (by simpa using (List.nodup_cons.mp nd).1), add_comm]
    congr 1; split_ifs; · rfl
    exact source_spec G xs full s v

/-- **Correctness of the simultaneous computation.** Every entry in the final table
is the existing unnormalized centrality, for any ordering that lists all vertices once.

Source: Brandes, [§4, pp. 9–10](https://snap.stanford.edu/class/cs224w-readings/brandes01centrality.pdf#page=9); this finite-table statement is derived here. -/
public theorem allScores_spec (xs : List V) (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (v : V) :
    ((allScores G xs).lookup v).getD 0 = G.betweennessCentrality v := by
  change get (allScores G xs) v = _
  rw [allScores, lookup_row _ _ (full v), aggregate_spec G xs full xs nd v, centrality_eq]
  have all : xs.toFinset = univ := eq_univ_of_forall fun x => List.mem_toFinset.mpr (full x)
  rw [all]; congr 1
  rw [← sum_erase univ (a := v) (f := fun s => if s = v then 0 else dependency G s v) (by simp)]
  apply sum_congr rfl; intro s m; simp [(mem_erase.mp m).1]

end SimpleGraph.Brandes
