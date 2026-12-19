/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MetricTSP
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Shortest bitonic tour in a prescribed vertex order

The vertex indices are the input order. A tour leaves zero along an increasing chain,
then returns from the largest index along a decreasing chain. It need not be shortest
among unrestricted tours. The rolling table keeps chain witnesses as shared reverse
lists and compares cached costs, not recursively recomputed subproblems.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.BitonicTour

open MetricTSP

variable {W : Type*} [AddCommMonoid W]

/-- **Two monotone partial chains covering a prefix.** Store the nonzero indices of
both chains in decreasing order. They are disjoint and together contain exactly the
indices `1,…,n`. Both have implicit origin zero; either may be empty.

Source: de Berg, Buchin, Jansen and Woeginger, [§2, pp. 3–4](https://arxiv.org/pdf/1607.02725v1#page=5),
for two-path partial pyramidal tours. -/
structure Split (n : ℕ) (p q : List ℕ) : Prop where
  /-- The first chain in reverse travel order. -/
  left : p.Pairwise (· > ·)
  /-- The second chain in reverse travel order. -/
  right : q.Pairwise (· > ·)
  /-- No nonzero city occurs on both chains. -/
  disjoint : ∀ x ∈ p, x ∉ q
  /-- Exact coverage, in both directions. -/
  cover : ∀ x, (x ∈ p ∨ x ∈ q) ↔ 0 < x ∧ x ≤ n

private lemma Split.swap {n p q} (h : Split n p q) : Split n q p :=
  ⟨h.right, h.left, fun x hx hx' => h.disjoint x hx' hx, fun x => or_comm.trans (h.cover x)⟩

private lemma zero_empty {p q} (h : Split 0 p q) : p = [] ∧ q = [] := by
  have go (l : List ℕ) (mem : ∀ x ∈ l, 0 < x ∧ x ≤ 0) : l = [] := by
    cases l with
    | nil => rfl
    | cons x l => have := mem x List.mem_cons_self; omega
  exact ⟨go p (fun x hx => (h.cover x).mp (Or.inl hx)),
    go q (fun x hx => (h.cover x).mp (Or.inr hx))⟩

private lemma cons_split {n p q} (h : Split n p q) : Split (n + 1) ((n + 1) :: p) q := by
  have hp (x) (hx : x ∈ p) := (h.cover x).mp (Or.inl hx)
  have hq (x) (hx : x ∈ q) := (h.cover x).mp (Or.inr hx)
  refine ⟨List.pairwise_cons.mpr ⟨fun x hx => by have := hp x hx; omega,h.left⟩,h.right,?_,?_⟩
  · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · intro hx; have := hq _ hx; omega
    · exact h.disjoint _ hx
  · intro x; simp only [List.mem_cons]; rw [or_assoc,h.cover]; omega

private lemma peel {n p q} (h : Split (n + 1) ((n + 1) :: p) q) : Split n p q := by
  obtain ⟨below,ord⟩ := List.pairwise_cons.mp h.left
  refine ⟨ord,h.right,fun x hx => h.disjoint x (List.mem_cons_of_mem _ hx),?_⟩
  intro x; have all := h.cover x; simp only [List.mem_cons] at all
  have no := h.disjoint _ List.mem_cons_self
  constructor
  · rintro (hp | hq)
    · exact ⟨(all.mp (Or.inl (Or.inr hp))).1,by have := below _ hp; omega⟩
    · have info := all.mp (Or.inr hq); have : x ≠ n + 1 := fun eq => no (eq ▸ hq); omega
  · intro hx; rcases all.mpr (by omega) with (he | hp) | hq
    · omega
    · exact Or.inl hp
    · exact Or.inr hq

private lemma head_of_mem_max {n p q} (h : Split n p q) (hn : n ∈ p) : p.headD 0 = n := by
  cases p with
  | nil => simp at hn
  | cons x xs =>
    have le := ((h.cover x).mp (Or.inl List.mem_cons_self)).2
    rcases List.mem_cons.mp hn with rfl | hn
    · rfl
    · have := (List.pairwise_cons.mp h.left).1 _ hn; omega

/-- **A bitonic tour in index order.** Root the cyclic word at zero. Its outward arm
visits increasing indices up to the largest index `n`; the rest is decreasing, and
the return edge to zero is implicit. Require disjoint arms and exact vertex coverage.

Source: de Berg et al., [p. 2](https://arxiv.org/pdf/1607.02725v1#page=3), for pyramidal tours
with respect to a given order. -/
def IsBitonic (n : ℕ) (tour : List ℕ) : Prop :=
  ∃ p q, Split n p q ∧ p.headD 0 = n ∧ tour = 0 :: (p.reverse ++ q)

/-- **A bitonic tour visits every city exactly once.** The returned list omits the
repeated final zero, in the convention of `MetricTSP.tourCost`.

Source: de Berg et al., [§2, pp. 3–4](https://arxiv.org/pdf/1607.02725v1#page=5). -/
theorem IsBitonic.perm_range {n l} (h : IsBitonic n l) : l.Perm (List.range (n + 1)) := by
  obtain ⟨p,q,s,_,rfl⟩ := h
  have mem (x : ℕ) : x ∈ 0 :: (p.reverse ++ q) ↔ x ∈ List.range (n + 1) := by
    simp only [List.mem_cons,List.mem_append,List.mem_reverse,s.cover,List.mem_range]; omega
  have ndp := s.left.imp (fun {_ _} h => ne_of_gt h)
  have ndq := s.right.imp (fun {_ _} h => ne_of_gt h)
  have nd : (p.reverse ++ q).Nodup := List.nodup_append.mpr
    ⟨List.nodup_reverse.mpr ndp,ndq,fun x hx _ hy eq =>
      s.disjoint x (List.mem_reverse.mp hx) (eq ▸ hy)⟩
  apply (List.perm_ext_iff_of_nodup _ List.nodup_range).mpr mem
  apply List.nodup_cons.mpr; refine ⟨?_,nd⟩
  simp only [List.mem_append,List.mem_reverse,s.cover]; omega

/-- **Cached state with two reconstructible arms.** The lists store reverse chains,
without their common origin zero. A table row orients the chain ending at the largest
processed index first. `cost` is the sum of both open path costs, without a closing edge.

Source: de Berg et al., [§2, Eq. (1)](https://arxiv.org/pdf/1607.02725v1#page=5), for the
endpoint state; this implementation carries witnesses alongside its value. -/
structure Cell (W : Type*) where
  /-- Reverse arm ending at the largest processed vertex. -/
  lead : List ℕ
  /-- Reverse arm ending at the other endpoint. -/
  side : List ℕ
  /-- Cached cost of the two outward arms. -/
  cost : W
  deriving Repr

private abbrev arm (d : ℕ → ℕ → W) (p : List ℕ) := pathFrom d 0 p.reverse

private theorem arm_cons (d : ℕ → ℕ → W) (x : ℕ) (p : List ℕ) :
    arm d (x :: p) = arm d p + d (p.headD 0) x := by
  simp [arm,List.reverse_cons,pathFrom_append,pathFrom]

variable [LinearOrder W]

/-- **One row of the bitonic dynamic program.** Row `k` has greatest visited vertex
`k + 1` and one cell per second endpoint `0,…,k`. Extending the leading arm keeps that
endpoint. Extending the other arm leaves the old leader as second endpoint; for this
single new cell minimize over all previous cells. Both extensions prepend one index.

Source: de Berg et al., [§2, Eq. (1), p. 4](https://arxiv.org/pdf/1607.02725v1#page=5). -/
def row (d : ℕ → ℕ → W) : ℕ → List (Cell W)
  | 0 => [⟨[1],[],d 0 1⟩]
  | k + 1 =>
    let prev := row d k
    let price (c : Cell W) := c.cost + d (c.side.headD 0) (k + 2)
    let best := (prev.minOn? price).getD ⟨[],[],0⟩
    ⟨(k + 2) :: best.side,best.lead,price best⟩ ::
      prev.map (fun c => ⟨(k + 2) :: c.lead,c.side,c.cost + d (k + 1) (k + 2)⟩)

private lemma row_ne_nil (d : ℕ → ℕ → W) (k : ℕ) : row d k ≠ [] := by cases k <;> simp [row]

private lemma best_mem {l : List (Cell W)} (score : Cell W → W) (non : l ≠ []) :
    (l.minOn? score).getD ⟨[],[],0⟩ ∈ l := by
  rw [List.minOn?_eq_some_minOn non]; exact List.minOn_mem

private lemma best_le {l : List (Cell W)} (score : Cell W → W) (non : l ≠ []) {x} (hx : x ∈ l) :
    score ((l.minOn? score).getD ⟨[],[],0⟩) ≤ score x := by
  rw [List.minOn?_eq_some_minOn non]; exact List.apply_minOn_le_of_mem hx

private def Valid (d : ℕ → ℕ → W) (n : ℕ) (c : Cell W) : Prop :=
  Split n c.lead c.side ∧ c.lead.headD 0 = n ∧ c.cost = arm d c.lead + arm d c.side

private theorem row_valid (d : ℕ → ℕ → W) (k : ℕ) : ∀ c ∈ row d k, Valid d (k + 1) c := by
  induction k with
  | zero =>
    intro c hc; simp only [row,List.mem_singleton] at hc; subst c
    refine ⟨cons_split (n := 0) (p := []) (q := []) ?_,rfl,by simp [arm,pathFrom]⟩
    exact ⟨List.Pairwise.nil,List.Pairwise.nil,by simp,by simp; omega⟩
  | succ k ih =>
    let pr (c : Cell W) := c.cost + d (c.side.headD 0) (k + 2)
    let best := ((row d k).minOn? pr).getD ⟨[],[],0⟩
    have bv : Valid d (k + 1) best := ih _ (best_mem pr (row_ne_nil d k))
    intro c hc; rcases List.mem_cons.mp hc with rfl | h
    · exact ⟨cons_split bv.1.swap,rfl,by
        change pr best = arm d ((k + 2) :: best.side) + arm d best.lead
        rw [arm_cons]; dsimp [pr]; rw [bv.2.2]; ac_rfl⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h; have v := ih z hz
      exact ⟨cons_split v.1,rfl,by
        change z.cost + d (k + 1) (k + 2) = arm d ((k + 2) :: z.lead) + arm d z.side
        rw [arm_cons,v.2.1,v.2.2]; ac_rfl⟩

private lemma drop_head {k : ℕ} {l : List ℕ} (eq : l.headD 0 = k + 1) : l = (k + 1) :: l.tail := by
  cases l with
  | nil => simp at eq
  | cons x xs => change x = k + 1 at eq; simp [eq]

variable [IsOrderedAddMonoid W]

private theorem dominates (d : ℕ → ℕ → W) (k : ℕ) {p q : List ℕ} (s : Split (k + 1) p q)
    (peak : p.headD 0 = k + 1) : ∃ c ∈ row d k,
      c.side.headD 0 = q.headD 0 ∧ c.cost ≤ arm d p + arm d q := by
  induction k generalizing p q with
  | zero =>
    obtain ⟨t, rfl⟩ : ∃ t, p = 1 :: t := ⟨_,drop_head peak⟩
    obtain ⟨rfl,rfl⟩ := zero_empty (peel s)
    exact ⟨_,List.mem_cons_self,rfl,by simp [arm,pathFrom]⟩
  | succ k ih =>
    obtain ⟨t, rfl⟩ : ∃ t, p = (k + 2) :: t := ⟨_,drop_head peak⟩
    have prev := peel s
    let pr (c : Cell W) := c.cost + d (c.side.headD 0) (k + 2)
    let best := ((row d k).minOn? pr).getD ⟨[],[],0⟩
    have bv : Valid d (k + 1) best := row_valid d k _ (best_mem pr (row_ne_nil d k))
    rcases (prev.cover (k + 1)).mpr ⟨by omega,le_rfl⟩ with hp | hq
    · have ht := head_of_mem_max prev hp
      obtain ⟨z,hz,side,le⟩ := ih prev ht
      let c : Cell W := ⟨(k + 2) :: z.lead,z.side,z.cost + d (k + 1) (k + 2)⟩
      refine ⟨c, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩),side,?_⟩
      change z.cost + d (k + 1) (k + 2) ≤ _
      rw [arm_cons,ht]; exact (add_le_add_left le (d (k + 1) (k + 2))).trans_eq (by ac_rfl)
    · have ht := head_of_mem_max prev.swap hq
      obtain ⟨z,hz,side,le⟩ := ih prev.swap ht
      refine ⟨_,List.mem_cons_self,bv.2.1.trans ht.symm,?_⟩
      change pr best ≤ _
      apply (best_le pr (row_ne_nil d k) hz).trans
      dsimp [pr]; rw [side,arm_cons]
      exact (add_le_add_left le (d (t.headD 0) (k + 2))).trans_eq (by ac_rfl)

omit [IsOrderedAddMonoid W] in
/-- **Exactly one state per second endpoint.** The row for largest index `k + 1` holds
`k + 1` cells. Their second endpoints are `k,k-1,…,0` in that order, despite ties in
predecessor choice. The row replaces the previous one rather than enumerating tours.

Source: de Berg et al., [§2, Eq. (1), p. 4](https://arxiv.org/pdf/1607.02725v1#page=5). -/
theorem row_endpoints (d : ℕ → ℕ → W) (k : ℕ) :
    (row d k).map (fun c => c.side.headD 0) = (List.range (k + 1)).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let pr (c : Cell W) := c.cost + d (c.side.headD 0) (k + 2)
    let best := ((row d k).minOn? pr).getD ⟨[],[],0⟩
    have tip := (row_valid d k best (best_mem pr (row_ne_nil d k))).2.1
    change best.lead.headD 0 :: _ = _
    rw [tip,List.range_succ,List.reverse_append]
    simp only [List.reverse_singleton,List.singleton_append]
    congr 1; simpa only [List.map_map,Function.comp_def] using ih

private lemma key_inj {α β : Type*} {f : α → β} {l : List α} (nd : (l.map f).Nodup) :
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => simp
  | cons h l ih =>
    have sep := List.nodup_cons.mp nd
    intro a ha b hb eq
    rcases List.mem_cons.mp ha with ea | ha
    · subst a; rcases List.mem_cons.mp hb with eb | hb
      · exact eb.symm
      · exact (sep.1 (eq ▸ List.mem_map_of_mem hb)).elim
    · rcases List.mem_cons.mp hb with eb | hb
      · subst b; exact (sep.1 (eq ▸ List.mem_map_of_mem ha)).elim
      · exact ih sep.2 a ha b hb eq

/-- **Each cached cell attains its endpoint-constrained minimum.** Its stored chains
realize the cached value and exactly cover the prefix. Every other such pair with
the same two endpoints costs at least as much, using the existing TSP path cost.

Source: de Berg et al., [§2, Eq. (1), p. 4](https://arxiv.org/pdf/1607.02725v1#page=5). -/
theorem row_spec (d : ℕ → ℕ → W) (k : ℕ) {c : Cell W} (hc : c ∈ row d k) :
    Split (k + 1) c.lead c.side ∧ c.lead.headD 0 = k + 1 ∧
    c.cost = pathFrom d 0 c.lead.reverse + pathFrom d 0 c.side.reverse ∧
    ∀ p q, Split (k + 1) p q → p.headD 0 = k + 1 → q.headD 0 = c.side.headD 0 →
      c.cost ≤ pathFrom d 0 p.reverse + pathFrom d 0 q.reverse := by
  have v := row_valid d k c hc
  refine ⟨v.1,v.2.1,v.2.2,?_⟩
  intro p q hs hp hq; obtain ⟨z,hz,tip,le⟩ := dominates d k hs hp
  have nd : ((row d k).map (fun c => c.side.headD 0)).Nodup := by
    rw [row_endpoints]; exact List.nodup_reverse.mpr List.nodup_range
  have eq := key_inj nd z hz c hc (tip.trans hq); exact eq ▸ le

private def finish (d : ℕ → ℕ → W) (i : ℕ) (c : Cell W) := c.cost + d i (c.side.headD 0)

omit [LinearOrder W] [IsOrderedAddMonoid W] in
private lemma return_cost (d : ℕ → ℕ → W) (sym : ∀ x y, d x y = d y x) (x : ℕ) (q : List ℕ) :
    pathFrom d x (q ++ [0]) = d x (q.headD 0) + arm d q := by
  induction q generalizing x with
  | nil => simp [pathFrom,arm]
  | cons a q ih =>
    simp only [List.cons_append,pathFrom,List.headD_cons,arm_cons]
    rw [ih,sym a (q.headD 0)]; ac_rfl

omit [LinearOrder W] [IsOrderedAddMonoid W] in
private lemma cycle_cost (d : ℕ → ℕ → W) (sym : ∀ x y, d x y = d y x) (p q : List ℕ) :
    tourCost d (0 :: (p.reverse ++ q)) = arm d p + arm d q + d (p.headD 0) (q.headD 0) := by
  rw [tourCost,List.append_assoc,pathFrom_append,return_cost d sym]
  simp [arm,add_left_comm,add_comm]

/-- **Close the bitonic table and reconstruct its cyclic word.** `solve d k` visits
`0,…,k + 1`, so even `k=0` denotes two vertices. Add the edge between the two endpoints
and choose the least closing value. For symmetric costs this is the cost of the returned
word and the bitonic minimum; the word omits the repeated closing zero.

Source: de Berg et al., [§2, p. 4](https://arxiv.org/pdf/1607.02725v1#page=5), for closing the
row by one edge. The returned word reconstructs the minimizing chains. -/
def solve (d : ℕ → ℕ → W) (k : ℕ) : W × List ℕ :=
  let price (c : Cell W) := c.cost + d (k + 1) (c.side.headD 0)
  let z := ((row d k).minOn? price).getD ⟨[],[],0⟩
  (price z,0 :: (z.lead.reverse ++ z.side))

/-- **Exact bitonic optimum over all admissible tours.** For symmetric costs, the
returned word visits every ordered city exactly once and its actual `MetricTSP.tourCost`
is minimal among all bitonic tours. Costs may tie or be negative; no triangle inequality
or geometric assumptions are needed. This is not an unrestricted TSP optimum.

Source: de Berg et al., [§2, pp. 3–4](https://arxiv.org/pdf/1607.02725v1#page=5), for the
Euclidean recurrence. The proof here allows signed symmetric costs. -/
theorem solve_spec (d : ℕ → ℕ → W) (sym : ∀ x y, d x y = d y x) (k : ℕ) :
    let z := solve d k
    IsBitonic (k + 1) z.2 ∧ z.2.Perm (List.range (k + 2)) ∧
      tourCost d z.2 = z.1 ∧ IsLeast {v | ∃ l, IsBitonic (k + 1) l ∧ tourCost d l = v} z.1 := by
  let pr := finish d (k + 1)
  let z := ((row d k).minOn? pr).getD ⟨[],[],0⟩
  let l := 0 :: (z.lead.reverse ++ z.side)
  have hz : z ∈ row d k := best_mem pr (row_ne_nil d k)
  obtain ⟨s,tip,len⟩ := row_valid d k z hz
  have good : IsBitonic (k + 1) l := ⟨z.lead,z.side,s,tip,rfl⟩
  have eq : tourCost d l = pr z := by rw [cycle_cost d sym,← len,tip]; rfl
  refine ⟨good,good.perm_range,eq,⟨l,good,eq⟩,?_⟩
  rintro _ ⟨_,⟨p,q,sp,hp,rfl⟩,rfl⟩
  obtain ⟨c,hc,hq,le⟩ := dominates d k sp hp
  apply (best_le pr (row_ne_nil d k) hc).trans
  change c.cost + d (k + 1) (c.side.headD 0) ≤ _
  rw [cycle_cost d sym,hp,hq]; exact add_le_add_left le _

omit [IsOrderedAddMonoid W] in
/-- **Number of cells in the triangular dynamic program.** Summing row lengths
through row `k` counts `(k+1)(k+2)/2` states. The implementation keeps the preceding
row, computes one minimum over it and maps it once per extension. This count is of
states, not a machine-time bound on arbitrary cost arithmetic.

Source: de Berg et al., [§2, Eq. (1), p. 4](https://arxiv.org/pdf/1607.02725v1#page=5), for the
quadratic table and the two sorts of updates. -/
theorem table_cells (d : ℕ → ℕ → W) (k : ℕ) :
    2 * (∑ i ∈ Finset.range (k + 1), (row d i).length) = (k + 1) * (k + 2) := by
  have size (i : ℕ) : (row d i).length = i + 1 := by
    simpa using congrArg List.length (row_endpoints d i)
  induction k with
  | zero => simp [size]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih, size]
    ring

variable {α : Type*}

omit [LinearOrder W] [IsOrderedAddMonoid W] in
private lemma path_map (d : α → α → W) (f : ℕ → α) (s : ℕ) (l : List ℕ) :
    pathFrom d (f s) (l.map f) = pathFrom (fun x y => d (f x) (f y)) s l := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,pathFrom,ih]

omit [LinearOrder W] [IsOrderedAddMonoid W] in
private lemma tour_map (d : α → α → W) (f : ℕ → α) (l : List ℕ) :
    tourCost d (l.map f) = tourCost (fun x y => d (f x) (f y)) l := by
  cases l with
  | nil => rfl
  | cons s xs =>
    simpa only [tourCost,List.map_cons,List.map_append,List.map_nil] using
      path_map d f s (xs ++ [s])

private lemma map_range (cities : List α) (a : α) :
    (List.range cities.length).map (fun i => cities.getD i a) = cities := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂; simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₂]

/-- **Bitonic tours on a supplied list of cities.** Use positions in the list as the
prescribed order, so no order, finiteness or decidable equality on the label type is
required. If labels repeat they denote separate positions. The empty list has the
empty tour only; a singleton tour closes at its own label.

Source: de Berg et al., [p. 2](https://arxiv.org/pdf/1607.02725v1#page=3), for pyramidal tours
relative to a given order. The empty and singleton conventions follow `MetricTSP.tourCost`. -/
def Admissible : List α → List α → Prop
  | [], l => l = []
  | a :: xs, l => ∃ t, IsBitonic xs.length t ∧ l = t.map (fun i => (a :: xs).getD i a)

/-- **Compute a bitonic tour on a list of city labels.** For symmetric costs, return a
minimum-cost bitonic ordering and its closed-tour cost. Symmetry matters because the
second outward chain is traversed in reverse. No coordinates are needed; Euclidean points
supplied in left-to-right order give the classical bitonic-tour problem.

Source: de Berg et al., [§2, pp. 3–4](https://arxiv.org/pdf/1607.02725v1#page=5), for the
standard two-endpoint algorithm rather than the paper's geometric acceleration. -/
def solveOn (d : α → α → W) : List α → W × List α
  | [] => (0,[])
  | [a] => (d a a,[a])
  | a :: b :: xs =>
    let city (i : ℕ) := (a :: b :: xs).getD i a
    let result := solve (fun i j => d (city i) (city j)) xs.length
    (result.1,result.2.map city)

private lemma only_zero {l : List ℕ} (h : IsBitonic 0 l) : l = [0] := by
  obtain ⟨p,q,s,_,rfl⟩ := h; obtain ⟨rfl,rfl⟩ := zero_empty s; rfl

/-- **Correct cost and optimality of a labeled bitonic tour for symmetric costs.** The
output is a permutation of the supplied city labels, bitonic in their input positions.
Its measured closed-tour cost equals the reported value and is no larger than the cost
of any admissible competitor. Repeated labels do not merge positions.

Source: de Berg et al., [§2, pp. 3–4](https://arxiv.org/pdf/1607.02725v1#page=5), for optimal
pyramidal tours; the labeled witness and boundary conventions are checked here. -/
theorem solveOn_spec (d : α → α → W) (sym : ∀ x y, d x y = d y x) (cities : List α) :
    let z := solveOn d cities
    Admissible cities z.2 ∧ z.2.Perm cities ∧ tourCost d z.2 = z.1 ∧
      ∀ l, Admissible cities l → z.1 ≤ tourCost d l := by
  cases cities with
  | nil =>
    refine ⟨rfl,List.Perm.nil,rfl,?_⟩
    intro l h; obtain rfl : l = [] := h; exact le_rfl
  | cons a xs =>
    cases xs with
    | nil =>
      have h : IsBitonic 0 [0] := ⟨[],[],⟨.nil,.nil,by simp,by simp; omega⟩,rfl,rfl⟩
      refine ⟨⟨[0],h,rfl⟩,.refl _,by simp [solveOn,tourCost,pathFrom],?_⟩
      rintro l ⟨t,ht,rfl⟩; rw [only_zero ht]; simp [solveOn,tourCost,pathFrom]
    | cons b xs =>
      let city (i : ℕ) := (a :: b :: xs).getD i a
      let dist (i j : ℕ) := d (city i) (city j)
      let z := solve dist xs.length
      obtain ⟨bit,perm,price,least⟩ := solve_spec dist (fun i j => sym _ _) xs.length
      change Admissible (a :: b :: xs) (z.2.map city) ∧ _
      refine ⟨⟨z.2,bit,rfl⟩,(perm.map city).trans ?_,(tour_map d city z.2).trans price,?_⟩
      · rw [show List.map city (List.range (xs.length + 2)) = a :: b :: xs from map_range _ a]
      · rintro _ ⟨t,ht,rfl⟩; rw [tour_map]; exact least.2 ⟨t,ht,rfl⟩

end Cslib.Algorithms.Lean.BitonicTour
