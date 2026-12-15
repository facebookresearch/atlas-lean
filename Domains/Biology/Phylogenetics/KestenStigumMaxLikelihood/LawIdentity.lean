/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Battery

/-!
# The joint law of a co-hanging test pair

For a co-hanging test pair `(y, z)` with leaf sets `SY`, `SZ` in a phylogeny `T`, the joint law of
the states on `SY ∪ SZ` is the law of the two test subtrees joined at their roots by a path of
length `d(y, z)`, with a uniform root state at `y`: every edge of `T` meets an even set of the
pair's labels oddly exactly when the corresponding edge of the joined tree does. The moment
formulas and the character expansion turn this into an identity of expectations.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution RTreeU

variable {X : Type*} [DecidableEq X]

/-! ### Edges of a rooted tree by address -/

-- The nonempty paths of a rooted tree: the edges, each named by its lower endpoint.
def raddrs : RTree X → List (List Bool)
  | .leaf _ => []
  | .node _ l _ r =>
      [false] :: [true] :: ((raddrs l).map (false :: ·) ++ (raddrs r).map (true :: ·))

-- The labels below an address.
def rbelow (t : RTree X) (p : List Bool) : Finset X :=
  match rsub t p with
  | some s => rtreeLeafset s
  | none => ∅

omit [DecidableEq X] in
theorem ne_nil_of_mem_raddrs {t : RTree X} {p : List Bool} (h : p ∈ raddrs t) : p ≠ [] := by
  cases t with
  | leaf _ => simp [raddrs] at h
  | node a l b r =>
    simp only [raddrs, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with rfl | rfl | ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩ <;> simp

theorem rbelow_node_false (a : ℝ) (l : RTree X) (b : ℝ) (r : RTree X) (p : List Bool) :
    rbelow (.node a l b r) (false :: p) = rbelow l p := rfl

theorem rbelow_node_true (a : ℝ) (l : RTree X) (b : ℝ) (r : RTree X) (p : List Bool) :
    rbelow (.node a l b r) (true :: p) = rbelow r p := rfl

omit [DecidableEq X] in
theorem rsub_nil (t : RTree X) : rsub t [] = some t := by cases t <;> rfl

theorem rbelow_nil (t : RTree X) : rbelow t [] = rtreeLeafset t := by
  simp only [rbelow, rsub_nil]

omit [DecidableEq X] in
theorem redgeLen_node_false (a : ℝ) (l : RTree X) (b : ℝ) (r : RTree X) {p : List Bool}
    (hp : p ≠ []) : redgeLen (.node a l b r) (false :: p) = redgeLen l p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons c q => rfl

omit [DecidableEq X] in
theorem redgeLen_node_true (a : ℝ) (l : RTree X) (b : ℝ) (r : RTree X) {p : List Bool}
    (hp : p ≠ []) : redgeLen (.node a l b r) (true :: p) = redgeLen r p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons c q => rfl

/- `oddW` over the edges of a rooted tree, as a sum over their addresses. -/
theorem oddW_rtreeEdges_eq (t : RTree X) (A : Finset X) :
    oddW (rtreeEdges t) A =
      ((raddrs t).map fun p => if Odd (A ∩ rbelow t p).card then redgeLen t p else 0).sum := by
  induction t with
  | leaf _ => simp [rtreeEdges, raddrs, oddW]
  | node a l b r ihl ihr =>
    set F := fun p => if Odd (A ∩ rbelow (.node a l b r) p).card then
      redgeLen (.node a l b r) p else 0 with hF
    have key : ((raddrs (.node a l b r)).map F).sum = F [false] + (F [true] +
        (((raddrs l).map fun p => F (false :: p)).sum +
          ((raddrs r).map fun p => F (true :: p)).sum)) := by
      simp [raddrs, Function.comp_def]
    rw [key, List.map_congr_left (fun p hp => show F (false :: p) =
        (if Odd (A ∩ rbelow l p).card then redgeLen l p else 0) by
          rw [hF]; dsimp only
          rw [rbelow_node_false, redgeLen_node_false a l b r (ne_nil_of_mem_raddrs hp)]),
      List.map_congr_left (fun p hp => show F (true :: p) =
        (if Odd (A ∩ rbelow r p).card then redgeLen r p else 0) by
          rw [hF]; dsimp only
          rw [rbelow_node_true, redgeLen_node_true a l b r (ne_nil_of_mem_raddrs hp)]),
      ← ihl, ← ihr]
    simp only [rtreeEdges, oddW_cons, oddW_append, hF]
    have e1 : rbelow (.node a l b r) [false] = rtreeLeafset l := by
      rw [rbelow_node_false, rbelow_nil]
    have e2 : rbelow (.node a l b r) [true] = rtreeLeafset r := by
      rw [rbelow_node_true, rbelow_nil]
    have e3 : redgeLen (.node a l b r) [false] = a := rfl
    have e4 : redgeLen (.node a l b r) [true] = b := rfl
    rw [e1, e2, e3, e4]

/-! ### Pruning -/

theorem prune_eq_none_iff (S : Finset X) (t : RTree X) :
    prune S t = none ↔ S ∩ rtreeLeafset t = ∅ := by
  induction t with
  | leaf x =>
    simp only [prune, rtreeLeafset, RTree.leaves, List.map_cons, List.map_nil,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    by_cases hx : x ∈ S <;> simp [hx, Finset.inter_singleton_of_notMem]
  | node a l b r ihl ihr =>
    rw [rtreeLeafset_node, Finset.inter_union_distrib_left, Finset.union_eq_empty, ← ihl, ← ihr]
    simp only [prune]
    cases prune S l <;> cases prune S r <;> simp

theorem prune_labels {S : Finset X} {t : RTree X} {R : RTreeU X} (h : prune S t = some R) :
    R.labels.toFinset = S ∩ rtreeLeafset t := by
  induction t generalizing R with
  | leaf x =>
    simp only [prune] at h
    split_ifs at h with hx
    cases h
    simp [RTreeU.labels, RTreeU.leaves, rtreeLeafset, RTree.leaves, hx]
  | node a l b r ihl ihr =>
    rw [rtreeLeafset_node, Finset.inter_union_distrib_left]
    simp only [prune] at h
    rcases hl : prune S l with _ | l' <;> rcases hr : prune S r with _ | r' <;>
      rw [hl, hr] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
    · rw [labels_unary, ihr hr, (prune_eq_none_iff S l).mp hl, Finset.empty_union]
    · rw [labels_unary, ihl hl, (prune_eq_none_iff S r).mp hr, Finset.union_empty]
    · rw [labels_node, List.toFinset_append, ihl hl, ihr hr]

theorem rbelow_subset (t : RTree X) (p : List Bool) : rbelow t p ⊆ rtreeLeafset t := by
  induction t generalizing p with
  | leaf x =>
    cases p with
    | nil => rw [rbelow_nil]
    | cons c q => simp [rbelow, rsub]
  | node a l b r ihl ihr =>
    rw [rtreeLeafset_node]
    cases p with
    | nil => rw [rbelow_nil, rtreeLeafset_node]
    | cons c q =>
      cases c
      · rw [rbelow_node_false]; exact (ihl q).trans Finset.subset_union_left
      · rw [rbelow_node_true]; exact (ihr q).trans Finset.subset_union_right

-- The address sum vanishes on a subtree carrying none of the labels of `A`.
theorem sum_raddrs_eq_zero {t : RTree X} {A : Finset X} (h : A ∩ rtreeLeafset t = ∅) :
    ((raddrs t).map fun p => if Odd (A ∩ rbelow t p).card then redgeLen t p else 0).sum = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  have : A ∩ rbelow t p = ∅ :=
    Finset.subset_empty.mp (h ▸ Finset.inter_subset_inter_left (rbelow_subset t p))
  simp [this]

/- **Pruning keeps the odd-side sums** of subsets of the kept labels. -/
theorem oddW_prune {S : Finset X} {t : RTree X} {R : RTreeU X} (h : prune S t = some R)
    {A : Finset X} (hA : A ⊆ S) :
    oddW (edgesU R) A =
      ((raddrs t).map fun p => if Odd (A ∩ rbelow t p).card then redgeLen t p else 0).sum := by
  induction t generalizing R with
  | leaf x =>
    simp only [prune] at h
    split_ifs at h
    cases h
    simp [edgesU, raddrs, oddW]
  | node a l b r ihl ihr =>
    have hAl : ∀ C : Finset X, A ∩ C = A ∩ (S ∩ C) := fun C => by
      rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr hA]
    set F := fun p => if Odd (A ∩ rbelow (.node a l b r) p).card then
      redgeLen (.node a l b r) p else 0 with hF
    have key : ((raddrs (.node a l b r)).map F).sum = F [false] + (F [true] +
        (((raddrs l).map fun p => F (false :: p)).sum +
          ((raddrs r).map fun p => F (true :: p)).sum)) := by
      simp [raddrs, Function.comp_def]
    rw [key, List.map_congr_left (fun p hp => show F (false :: p) =
        (if Odd (A ∩ rbelow l p).card then redgeLen l p else 0) by
          rw [hF]; dsimp only
          rw [rbelow_node_false, redgeLen_node_false a l b r (ne_nil_of_mem_raddrs hp)]),
      List.map_congr_left (fun p hp => show F (true :: p) =
        (if Odd (A ∩ rbelow r p).card then redgeLen r p else 0) by
          rw [hF]; dsimp only
          rw [rbelow_node_true, redgeLen_node_true a l b r (ne_nil_of_mem_raddrs hp)])]
    have e1 : F [false] = if Odd (A ∩ rtreeLeafset l).card then a else 0 := by
      rw [hF]; dsimp only; rw [rbelow_node_false, rbelow_nil]; rfl
    have e2 : F [true] = if Odd (A ∩ rtreeLeafset r).card then b else 0 := by
      rw [hF]; dsimp only; rw [rbelow_node_true, rbelow_nil]; rfl
    rw [e1, e2]
    simp only [prune] at h
    rcases hl : prune S l with _ | l' <;> rcases hr : prune S r with _ | r' <;>
      rw [hl, hr] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
    · have h0 := (prune_eq_none_iff S l).mp hl
      have hA0 : A ∩ rtreeLeafset l = ∅ := by rw [hAl, h0, Finset.inter_empty]
      simp only [edgesU, oddW_cons, ihr hr, sum_raddrs_eq_zero hA0, prune_labels hr, ← hAl,
        hA0, Finset.card_empty]
      simp
    · have h0 := (prune_eq_none_iff S r).mp hr
      have hA0 : A ∩ rtreeLeafset r = ∅ := by rw [hAl, h0, Finset.inter_empty]
      simp only [edgesU, oddW_cons, ihl hl, sum_raddrs_eq_zero hA0, prune_labels hl, ← hAl,
        hA0, Finset.card_empty]
      simp
    · simp only [edgesU, oddW_cons, oddW_append, ihl hl, ihr hr, prune_labels hl,
        prune_labels hr, ← hAl]

/-! ### Addresses of leaves -/

omit [DecidableEq X] in
theorem mem_raddrs_iff (t : RTree X) (p : List Bool) :
    p ∈ raddrs t ↔ p ≠ [] ∧ (rsub t p).isSome := by
  induction t generalizing p with
  | leaf x =>
    cases p with
    | nil => simp [raddrs]
    | cons c q => simp [raddrs, rsub]
  | node a l b r ihl ihr =>
    simp only [raddrs, List.mem_cons, List.mem_append, List.mem_map]
    cases p with
    | nil => simp
    | cons c q =>
      cases c
      · constructor
        · rintro (h | h | ⟨q', hq', h⟩ | ⟨q', _, h⟩)
          · cases h; simp [rsub, rsub_nil]
          · cases h
          · cases h; exact ⟨by simp, ((ihl q).mp hq').2⟩
          · cases h
        · rintro ⟨-, h⟩
          by_cases hq : q = []
          · left; rw [hq]
          · right; right; left; exact ⟨q, (ihl q).mpr ⟨hq, h⟩, rfl⟩
      · constructor
        · rintro (h | h | ⟨q', _, h⟩ | ⟨q', hq', h⟩)
          · cases h
          · cases h; simp [rsub, rsub_nil]
          · cases h
          · cases h; exact ⟨by simp, ((ihr q).mp hq').2⟩
        · rintro ⟨-, h⟩
          by_cases hq : q = []
          · right; left; rw [hq]
          · right; right; right; exact ⟨q, (ihr q).mpr ⟨hq, h⟩, rfl⟩

omit [DecidableEq X] in
theorem raddrs_nodup (t : RTree X) : (raddrs t).Nodup := by
  induction t with
  | leaf _ => simp [raddrs]
  | node a l b r ihl ihr =>
    simp only [raddrs, List.nodup_cons, List.mem_cons, List.mem_append, List.mem_map]
    refine ⟨?_, ?_, ?_⟩
    · rintro (h | ⟨q, hq, h⟩ | ⟨q, _, h⟩)
      · cases h
      · cases h; exact ne_nil_of_mem_raddrs hq rfl
      · cases h
    · rintro (⟨q, _, h⟩ | ⟨q, hq, h⟩)
      · cases h
      · cases h; exact ne_nil_of_mem_raddrs hq rfl
    · refine List.Nodup.append (ihl.map fun _ _ h => by cases h; rfl)
        (ihr.map fun _ _ h => by cases h; rfl) ?_
      intro x hx hy
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q', _, h⟩ := List.mem_map.mp hy
      cases h

theorem mem_of_raddr {t : RTree X} {x : X} {q : List Bool} (h : raddr t x = some q) :
    x ∈ rlabels t := by
  induction t generalizing q with
  | leaf y =>
    simp only [raddr] at h
    split_ifs at h with hxy
    simp [rlabels, RTree.leaves, hxy]
  | node a l b r ihl ihr =>
    rw [rlabels, leaves_node_map_fst, List.mem_append]
    simp only [raddr] at h
    rcases hl : raddr l x with _ | q'
    · rw [hl] at h
      obtain ⟨q'', hq'', -⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr (ihr hq'')
    · exact Or.inl (ihl hl)

/- A label lies below an address exactly when the address is a prefix of the label's
address (distinct labels). -/
theorem mem_rbelow_iff {t : RTree X} (hnd : (rlabels t).Nodup) {x : X} (hx : x ∈ rlabels t)
    (p : List Bool) : x ∈ rbelow t p ↔ ∃ q, raddr t x = some q ∧ p <+: q := by
  induction t generalizing p with
  | leaf y =>
    have hxy : x = y := by simpa [rlabels, RTree.leaves] using hx
    subst hxy
    cases p with
    | nil => simp [rbelow_nil, raddr, rtreeLeafset, RTree.leaves]
    | cons c q => simp [rbelow, rsub, raddr]
  | node a l b r ihl ihr =>
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    rw [rlabels, leaves_node_map_fst, List.mem_append] at hx
    rcases hx with hxl | hxr
    · obtain ⟨q₀, hq₀⟩ : ∃ q, raddr l x = some q := by
        rcases h : raddr l x with _ | q
        · exfalso
          have := (ihl hndl hxl []).mp (by rw [rbelow_nil]; exact mem_rtreeLeafset.mpr hxl)
          obtain ⟨q, hq, -⟩ := this
          rw [h] at hq; cases hq
        · exact ⟨q, rfl⟩
      have hraddr : raddr (.node a l b r) x = some (false :: q₀) := by simp [raddr, hq₀]
      rw [hraddr]
      cases p with
      | nil =>
        simp only [rbelow_nil, rtreeLeafset_node, Finset.mem_union, Option.some.injEq,
          exists_eq_left', List.nil_prefix, iff_true]
        exact Or.inl (mem_rtreeLeafset.mpr hxl)
      | cons c q =>
        cases c
        · rw [rbelow_node_false, ihl hndl hxl q, hq₀]
          simp
        · have hxr : x ∉ r.leaves.map Prod.fst := fun h => hdisj _ hxl _ h rfl
          simp only [rbelow_node_true, Option.some.injEq, exists_eq_left', List.cons_prefix_cons,
            Bool.true_eq_false, false_and, iff_false]
          intro hmem
          exact hxr (mem_rtreeLeafset.mp (rbelow_subset r q hmem))
    · have hxl : x ∉ l.leaves.map Prod.fst := fun h => hdisj _ h _ hxr rfl
      have hnl : raddr l x = none := by
        rcases h : raddr l x with _ | q
        · rfl
        · exact absurd (mem_of_raddr h) hxl
      obtain ⟨q₀, hq₀⟩ : ∃ q, raddr r x = some q := by
        rcases h : raddr r x with _ | q
        · exfalso
          have := (ihr hndr hxr []).mp (by rw [rbelow_nil]; exact mem_rtreeLeafset.mpr hxr)
          obtain ⟨q, hq, -⟩ := this
          rw [h] at hq; cases hq
        · exact ⟨q, rfl⟩
      have hraddr : raddr (.node a l b r) x = some (true :: q₀) := by simp [raddr, hnl, hq₀]
      rw [hraddr]
      cases p with
      | nil =>
        simp only [rbelow_nil, rtreeLeafset_node, Finset.mem_union, Option.some.injEq,
          exists_eq_left', List.nil_prefix, iff_true]
        exact Or.inr (mem_rtreeLeafset.mpr hxr)
      | cons c q =>
        cases c
        · simp only [rbelow_node_false, Option.some.injEq, exists_eq_left', List.cons_prefix_cons,
            Bool.false_eq_true, false_and, iff_false]
          intro hmem
          exact hxl (mem_rtreeLeafset.mp (rbelow_subset l q hmem))
        · rw [rbelow_node_true, ihr hndr hxr q, hq₀]
          simp

/-! ### Edges of an unrooted tree by address -/

-- The edges of an unrooted tree, named by the addresses of their lower endpoints (the root
-- is the left root `[false]`).
def uaddrs (T : UTree X) : List (List Bool) :=
  [true] :: ((raddrs T.left).map (false :: ·) ++ (raddrs T.right).map (true :: ·))

-- The labels below an address of an unrooted tree.
def ubelow (T : UTree X) : List Bool → Finset X
  | false :: p => rbelow T.left p
  | true :: p => rbelow T.right p
  | [] => ∅

omit [DecidableEq X] in
theorem uaddrs_nodup (T : UTree X) : (uaddrs T).Nodup := by
  simp only [uaddrs, List.nodup_cons, List.mem_append, List.mem_map]
  refine ⟨?_, ?_⟩
  · rintro (⟨q, _, h⟩ | ⟨q, hq, h⟩)
    · cases h
    · cases h; exact ne_nil_of_mem_raddrs hq rfl
  · refine List.Nodup.append ((raddrs_nodup _).map fun _ _ h => by cases h; rfl)
      ((raddrs_nodup _).map fun _ _ h => by cases h; rfl) ?_
    intro x hx hy
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q', _, h⟩ := List.mem_map.mp hy
    cases h

/- A label of an unrooted tree lies below an address exactly when the address is a prefix of
the label's address. -/
theorem mem_ubelow_iff {T : UTree X} (hnd : T.labels.Nodup) {x : X} (hx : x ∈ T.labels)
    {e : List Bool} (he : e ≠ []) : x ∈ ubelow T e ↔ e <+: uaddr T x := by
  rw [UTree.labels, List.nodup_append] at hnd
  obtain ⟨hndl, hndr, hdisj⟩ := hnd
  rw [UTree.labels, List.mem_append] at hx
  rcases hx with hxl | hxr
  · obtain ⟨q, hq⟩ : ∃ q, raddr T.left x = some q := by
      obtain ⟨q, hq, -⟩ := (mem_rbelow_iff hndl hxl []).mp
        (by rw [rbelow_nil]; exact mem_rtreeLeafset.mpr hxl)
      exact ⟨q, hq⟩
    have hu : uaddr T x = false :: q := by simp [uaddr, hq]
    rw [hu]
    have hxr : x ∉ rlabels T.right := fun h => hdisj _ hxl _ h rfl
    rcases e with _ | ⟨c, p⟩
    · exact absurd rfl he
    · cases c
      · simp only [ubelow, mem_rbelow_iff hndl hxl p, hq, Option.some.injEq, exists_eq_left',
          List.cons_prefix_cons, true_and]
      · simp only [ubelow, List.cons_prefix_cons, Bool.true_eq_false, false_and, iff_false]
        exact fun h => hxr (mem_rtreeLeafset.mp (rbelow_subset _ p h))
  · have hxl : x ∉ rlabels T.left := fun h => hdisj _ h _ hxr rfl
    have hnl : raddr T.left x = none := by
      rcases h : raddr T.left x with _ | q
      · rfl
      · exact absurd (mem_of_raddr h) hxl
    obtain ⟨q, hq⟩ : ∃ q, raddr T.right x = some q := by
      obtain ⟨q, hq, -⟩ := (mem_rbelow_iff hndr hxr []).mp
        (by rw [rbelow_nil]; exact mem_rtreeLeafset.mpr hxr)
      exact ⟨q, hq⟩
    have hu : uaddr T x = true :: q := by simp [uaddr, hnl, hq]
    rw [hu]
    rcases e with _ | ⟨c, p⟩
    · exact absurd rfl he
    · cases c
      · simp only [ubelow, List.cons_prefix_cons, Bool.false_eq_true, false_and, iff_false]
        exact fun h => hxl (mem_rtreeLeafset.mp (rbelow_subset _ p h))
      · simp only [ubelow, mem_rbelow_iff hndr hxr p, hq, Option.some.injEq, exists_eq_left',
          List.cons_prefix_cons, true_and]

/- `oddW` over the edges of an unrooted tree, for an even set of its labels, as a sum over
the addresses of the edges. -/
theorem oddW_utreeEdges_eq {T : UTree X} (hnd : T.labels.Nodup) {A : Finset X}
    (hA : A ⊆ labelSet T) (hev : Even A.card) :
    oddW (utreeEdges T) A =
      ((uaddrs T).map fun e => if Odd (A ∩ ubelow T e).card then uw T e else 0).sum := by
  rw [UTree.labels, List.nodup_append] at hnd
  obtain ⟨-, -, hdisj⟩ := hnd
  set g := fun e => if Odd (A ∩ ubelow T e).card then uw T e else 0 with hg
  have key : ((uaddrs T).map g).sum = g [true] +
      (((raddrs T.left).map fun p => g (false :: p)).sum +
        ((raddrs T.right).map fun p => g (true :: p)).sum) := by
    simp [uaddrs, Function.comp_def]
  rw [key, List.map_congr_left (fun p _ => show g (false :: p) =
      (if Odd (A ∩ rbelow T.left p).card then redgeLen T.left p else 0) by rfl),
    List.map_congr_left (fun p hp => show g (true :: p) =
      (if Odd (A ∩ rbelow T.right p).card then redgeLen T.right p else 0) by
        rw [hg]; dsimp only
        obtain ⟨c, q, rfl⟩ : ∃ c q, p = c :: q := by
          cases p with
          | nil => exact absurd rfl (ne_nil_of_mem_raddrs hp)
          | cons c q => exact ⟨c, q, rfl⟩
        rfl),
    ← oddW_rtreeEdges_eq, ← oddW_rtreeEdges_eq]
  simp only [utreeEdges, oddW_cons, oddW_append]
  congr 1
  have hgt : g [true] = if Odd (A ∩ rtreeLeafset T.right).card then T.len else 0 := by
    rw [hg]; dsimp only; rw [show ubelow T [true] = rbelow T.right [] from rfl, rbelow_nil]; rfl
  rw [hgt]
  -- the two sides of the root edge meet `A` with the same parity
  have hsplit : (A ∩ rtreeLeafset T.left).card + (A ∩ rtreeLeafset T.right).card = A.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      rw [← Finset.inter_union_distrib_left]
      refine Finset.inter_eq_left.mpr fun x hx => ?_
      have := hA hx
      rw [labelSet, List.mem_toFinset, UTree.labels, List.mem_append] at this
      rcases this with h | h
      · exact Finset.mem_union_left _ (mem_rtreeLeafset.mpr h)
      · exact Finset.mem_union_right _ (mem_rtreeLeafset.mpr h)
    · refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      exact hdisj _ (mem_rtreeLeafset.mp (Finset.mem_inter.mp hx1).2) _
        (mem_rtreeLeafset.mp (Finset.mem_inter.mp hx2).2) rfl
  have hpar : Odd (A ∩ rtreeLeafset T.left).card ↔ Odd (A ∩ rtreeLeafset T.right).card := by
    rw [← hsplit] at hev
    constructor
    · intro h
      exact Nat.not_even_iff_odd.mp fun h' => Nat.not_even_iff_odd.mpr h
        ((Nat.even_add.mp hev).mpr h')
    · intro h
      exact Nat.not_even_iff_odd.mp fun h' => Nat.not_even_iff_odd.mpr h
        ((Nat.even_add.mp hev).mp h')
  simp only [hpar]

/-! ### Prefixes and validity -/

omit [DecidableEq X] in
theorem rsub_append (u : RTree X) (q p : List Bool) :
    rsub u (q ++ p) = (rsub u q).bind fun s => rsub s p := by
  induction q generalizing u with
  | nil => simp [rsub_nil]
  | cons c q ih =>
    cases u with
    | leaf _ => rfl
    | node a l b r => cases c <;> exact ih _

omit [DecidableEq X] in
theorem redgeLen_append {u s : RTree X} {q : List Bool} (h : rsub u q = some s) {p : List Bool}
    (hp : p ≠ []) : redgeLen u (q ++ p) = redgeLen s p := by
  induction q generalizing u with
  | nil => rw [rsub_nil] at h; cases h; rfl
  | cons c q ih =>
    cases u with
    | leaf _ => cases h
    | node a l b r =>
      have hqp : q ++ p ≠ [] := by simp [hp]
      cases c
      · rw [List.cons_append, redgeLen_node_false a l b r hqp]; exact ih h
      · rw [List.cons_append, redgeLen_node_true a l b r hqp]; exact ih h

theorem rbelow_append {u s : RTree X} {q : List Bool} (h : rsub u q = some s) (p : List Bool) :
    rbelow u (q ++ p) = rbelow s p := by
  simp only [rbelow, rsub_append, h, Option.bind_some]

omit [DecidableEq X] in
-- Prefixes of a valid path are valid.
theorem rsub_isSome_of_prefix {u : RTree X} {q p : List Bool} (h : q <+: p)
    (hp : (rsub u p).isSome) : (rsub u q).isSome := by
  obtain ⟨r, rfl⟩ := h
  rw [rsub_append] at hp
  cases hq : rsub u q with
  | none => rw [hq] at hp; simp at hp
  | some s => simp

theorem rsub_raddr {t : RTree X} {x : X} {q : List Bool} (h : raddr t x = some q) :
    rsub t q = some (.leaf x) := by
  induction t generalizing q with
  | leaf y =>
    simp only [raddr] at h
    split_ifs at h with hxy
    cases h; rw [hxy]; rfl
  | node a l b r ihl ihr =>
    simp only [raddr] at h
    rcases hl : raddr l x with _ | q'
    · rw [hl] at h
      obtain ⟨q'', hq'', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ihr hq''
    · rw [hl] at h; cases h; exact ihl hl

omit [DecidableEq X] in
-- The vertices of an unrooted tree: addresses with a subtree below.
theorem mem_uaddrs_iff (T : UTree X) (e : List Bool) :
    e ∈ uaddrs T ↔ e ≠ [] ∧ e ≠ [false] ∧ (usub T e).isSome := by
  unfold uaddrs
  rw [List.mem_cons, List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · simp [usub, rsub_nil]
    · refine ⟨by simp, by simp [ne_nil_of_mem_raddrs hq], ((mem_raddrs_iff _ _).mp hq).2⟩
    · exact ⟨by simp, by simp, ((mem_raddrs_iff _ _).mp hq).2⟩
  · rintro ⟨h1, h2, h3⟩
    rcases e with _ | ⟨c, p⟩
    · exact absurd rfl h1
    · cases c
      · right; left
        exact ⟨p, (mem_raddrs_iff _ _).mpr ⟨fun hp => h2 (by rw [hp]), h3⟩, rfl⟩
      · by_cases hp : p = []
        · left; rw [hp]
        · right; right; exact ⟨p, (mem_raddrs_iff _ _).mpr ⟨hp, h3⟩, rfl⟩

omit [DecidableEq X] in
theorem usub_isSome_of_prefix {T : UTree X} {e y : List Bool} (h : e <+: y) (he : e ≠ [])
    (hy : (usub T y).isSome) : (usub T e).isSome := by
  rcases y with _ | ⟨c, p⟩
  · simp [usub] at hy
  · rcases e with _ | ⟨c', q⟩
    · exact absurd rfl he
    · obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp h
      cases c' <;> exact rsub_isSome_of_prefix hq hy

theorem raddr_isSome_of_mem {t : RTree X} {x : X} (hx : x ∈ rlabels t) : (raddr t x).isSome := by
  induction t with
  | leaf y =>
    have : x = y := by simpa [rlabels, RTree.leaves] using hx
    simp [raddr, this]
  | node a l b r ihl ihr =>
    rw [rlabels, leaves_node_map_fst, List.mem_append] at hx
    simp only [raddr]
    rcases hl : raddr l x with _ | q
    · rcases hx with h | h
      · have := ihl h; rw [hl] at this; simp at this
      · simpa using ihr h
    · simp

theorem usub_uaddr {T : UTree X} {x : X} (hx : x ∈ T.labels) :
    usub T (uaddr T x) = some (.leaf x) := by
  rw [UTree.labels, List.mem_append] at hx
  unfold uaddr
  rcases hl : raddr T.left x with _ | q
  · have hxr : x ∈ rlabels T.right := by
      rcases hx with h | h
      · have := raddr_isSome_of_mem h; rw [hl] at this; simp at this
      · exact h
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp (raddr_isSome_of_mem hxr)
    simp [usub, hq', rsub_raddr hq']
  · simp [usub, rsub_raddr hl]

/-! ### Paths and test-subtree edges by prefixes -/

theorem mem_ancE_iff {y : List Bool} (hy : y ≠ []) {e : List Bool} :
    e ∈ ancE y ↔ e <+: y ∧ e ≠ [] ∧ e ≠ [false] := by
  rcases y with _ | ⟨c, p⟩
  · exact absurd rfl hy
  · cases c
    · simp only [ancE, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_inits]
      constructor
      · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
        refine ⟨List.cons_prefix_cons.mpr ⟨rfl, hq⟩, by simp, ?_⟩
        simpa using hq0
      · rintro ⟨h, h0, h1⟩
        rcases e with _ | ⟨c', q⟩
        · exact absurd rfl h0
        · obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp h
          exact ⟨q, ⟨hq, by simpa using fun hq' => h1 (by rw [hq'])⟩, rfl⟩
    · simp only [ancE, List.mem_toFinset, List.mem_map, List.mem_inits]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨List.cons_prefix_cons.mpr ⟨rfl, hq⟩, by simp, by simp⟩
      · rintro ⟨h, h0, -⟩
        rcases e with _ | ⟨c', q⟩
        · exact absurd rfl h0
        · obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp h
          exact ⟨q, hq, rfl⟩

theorem mem_edgesBelow_iff {T : UTree X} {y : List Bool} {S : Finset X} {e : List Bool} :
    e ∈ edgesBelow T y S ↔ y <+: e ∧ e ≠ y ∧ ∃ x ∈ S, e <+: uaddr T x := by
  simp only [edgesBelow, Finset.mem_biUnion, List.mem_toFinset, List.mem_filter, List.mem_inits,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, he, hye, hne⟩; exact ⟨hye, hne, x, hx, he⟩
  · rintro ⟨hye, hne, x, hx, he⟩; exact ⟨x, hx, he, hye, hne⟩

theorem prefix_or_prefix {a b c : List Bool} (ha : a <+: c) (hb : b <+: c) :
    a <+: b ∨ b <+: a := by
  rcases le_total a.length b.length with h | h
  · exact Or.inl (List.prefix_of_prefix_length_le ha hb h)
  · exact Or.inr (List.prefix_of_prefix_length_le hb ha h)

/-! ### The odd-side sums of a co-hanging pair -/

omit [DecidableEq X] in
theorem ne_nil_of_usub {T : UTree X} {y : List Bool} {t : RTree X} (h : usub T y = some t) :
    y ≠ [] := by
  rintro rfl; simp [usub] at h

theorem ubelow_of_usub {T : UTree X} {y : List Bool} {t : RTree X} (h : usub T y = some t) :
    ubelow T y = rtreeLeafset t := by
  rcases y with _ | ⟨c, q⟩
  · simp [usub] at h
  · cases c <;> simp only [usub] at h <;> simp only [ubelow, rbelow, h]

theorem ubelow_subset_labels (T : UTree X) (e : List Bool) : ubelow T e ⊆ labelSet T := by
  intro x hx
  rcases e with _ | ⟨c, q⟩
  · simp [ubelow] at hx
  · rw [labelSet, List.mem_toFinset, UTree.labels, List.mem_append]
    cases c
    · exact Or.inl (mem_rtreeLeafset.mp (rbelow_subset _ q hx))
    · exact Or.inr (mem_rtreeLeafset.mp (rbelow_subset _ q hx))

/- The leaves of a test subtree lie below its root. -/
theorem below_of_prune {T : UTree X} (hnd : T.labels.Nodup) {y : List Bool} {t : RTree X}
    (hy : usub T y = some t) {S : Finset X} {R : RTreeU X} (hR : prune S t = some R)
    (hS : R.labels.toFinset = S) : ∀ x ∈ S, x ∈ T.labels ∧ y <+: uaddr T x := by
  intro x hx
  have hxt : x ∈ rtreeLeafset t := by
    have := prune_labels hR
    rw [hS] at this
    exact (Finset.mem_inter.mp (this ▸ hx)).2
  rw [← ubelow_of_usub hy] at hxt
  have hxl : x ∈ T.labels := List.mem_toFinset.mp (ubelow_subset_labels T y hxt)
  exact ⟨hxl, (mem_ubelow_iff hnd hxl (ne_nil_of_usub hy)).mp hxt⟩

theorem ubelow_append {T : UTree X} {y : List Bool} {t : RTree X} (hy : usub T y = some t)
    (p : List Bool) : ubelow T (y ++ p) = rbelow t p := by
  rcases y with _ | ⟨c, q⟩
  · simp [usub] at hy
  · cases c <;> simp only [usub] at hy <;> simp only [List.cons_append, ubelow, rbelow_append hy]

omit [DecidableEq X] in
theorem uw_append {T : UTree X} {y : List Bool} {t : RTree X} (hy : usub T y = some t)
    {p : List Bool} (hp : p ≠ []) : uw T (y ++ p) = redgeLen t p := by
  rcases y with _ | ⟨c, q⟩
  · simp [usub] at hy
  · have hqp : q ++ p ≠ [] := by simp [hp]
    cases c
    · simp only [usub] at hy; simp only [List.cons_append, uw]; exact redgeLen_append hy hp
    · simp only [usub] at hy
      rcases hq : q ++ p with _ | ⟨d, r⟩
      · exact absurd hq hqp
      · simp only [List.cons_append, hq, uw]; rw [← hq]; exact redgeLen_append hy hp

/- The address sum over a test subtree is the sum over the edges of `T` strictly below its
root towards its leaves. -/
theorem sum_raddrs_testTree {T : UTree X} (hnd : T.labels.Nodup) {y : List Bool} {t : RTree X}
    (hy : usub T y = some t) {S : Finset X} {R : RTreeU X} (hR : prune S t = some R)
    (hS : R.labels.toFinset = S) {B : Finset X} (hB : B ⊆ S) :
    ((raddrs t).map fun p => if Odd (B ∩ rbelow t p).card then redgeLen t p else 0).sum =
      ∑ e ∈ edgesBelow T y S, if Odd (B ∩ ubelow T e).card then uw T e else 0 := by
  have hbelow := below_of_prune hnd hy hR hS
  set G : List Bool → ℝ := fun e => if Odd (B ∩ ubelow T e).card then uw T e else 0 with hG
  -- reindex the address sum by `p ↦ y ++ p`
  have hinj : Set.InjOn (y ++ ·) (raddrs t).toFinset := fun p _ q _ h => List.append_cancel_left h
  have h1 : ((raddrs t).map fun p => if Odd (B ∩ rbelow t p).card then redgeLen t p else 0).sum =
      ∑ e ∈ (raddrs t).toFinset.image (y ++ ·), G e := by
    rw [Finset.sum_image hinj, ← List.sum_toFinset _ (raddrs_nodup t)]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 := ne_nil_of_mem_raddrs (List.mem_toFinset.mp hp)
    simp only [hG, ubelow_append hy, uw_append hy hp0]
  rw [h1]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro e he
    obtain ⟨hye, hne, x, hx, hex⟩ := mem_edgesBelow_iff.mp he
    obtain ⟨p, rfl⟩ := hye
    have hp0 : p ≠ [] := fun h => hne (by simp [h])
    refine Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr ((mem_raddrs_iff t p).mpr ⟨hp0, ?_⟩),
      rfl⟩
    obtain ⟨hxl, -⟩ := hbelow x hx
    have hv := usub_isSome_of_prefix hex (by simp [ne_nil_of_usub hy]) (by
      rw [usub_uaddr hxl]; rfl)
    rcases y with _ | ⟨c, q⟩
    · exact absurd rfl (ne_nil_of_usub hy)
    · cases c <;> simp only [usub] at hy hv <;> simpa [rsub_append, hy] using hv
  · intro e he hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hp0 := ne_nil_of_mem_raddrs (List.mem_toFinset.mp hp)
    have hempty : B ∩ ubelow T (y ++ p) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => hne ?_
      obtain ⟨hxB, hxe⟩ := Finset.mem_inter.mp hx
      obtain ⟨hxl, -⟩ := hbelow x (hB hxB)
      have := (mem_ubelow_iff hnd hxl (by simp [ne_nil_of_usub hy])).mp hxe
      exact mem_edgesBelow_iff.mpr ⟨List.prefix_append _ _, by simpa using hp0, x, hB hxB, this⟩
    simp [hempty]

theorem notMem_ancE_of_edgesBelow {T : UTree X} {y : List Bool} {S : Finset X} {e : List Bool}
    (he : e ∈ edgesBelow T y S) : e ∉ ancE y := by
  obtain ⟨hye, hne, -⟩ := mem_edgesBelow_iff.mp he
  intro h
  rcases y with _ | ⟨c, q⟩
  · simp [ancE] at h
  · exact hne (List.IsPrefix.eq_of_length ((mem_ancE_iff (by simp)).mp h).1
      (le_antisymm ((mem_ancE_iff (by simp)).mp h).1.length_le hye.length_le))

/- **The odd-side sums of a co-hanging test pair.** For an even set `A` of the pair's labels,
the edges of `T` meeting `A` oddly carry the same total length as those of the two test
subtrees joined by a path of length `d(y, z)`. -/
theorem oddW_twoCluster {T : UTree X} (hnd : T.labels.Nodup) {y z : List Bool}
    {SY SZ : Finset X} {tY tZ : RTree X} {RY RZ : RTreeU X}
    (hy : usub T y = some tY) (hz : usub T z = some tZ)
    (hRY : prune SY tY = some RY) (hRZ : prune SZ tZ = some RZ)
    (hSY : RY.labels.toFinset = SY) (hSZ : RZ.labels.toFinset = SZ)
    (hYZ : Disjoint (edgesBelow T y SY) (edgesBelow T z SZ))
    (hco : Disjoint (pathE y z) (edgesBelow T y SY ∪ edgesBelow T z SZ))
    (hS : Disjoint SY SZ) {A : Finset X} (hA : A ⊆ SY ∪ SZ) (hev : Even A.card) :
    oddW (utreeEdges T) A = oddW (edgesU (RTreeU.node (edist T y z) RY 0 RZ)) A := by
  have bY := below_of_prune hnd hy hRY hSY
  have bZ := below_of_prune hnd hz hRZ hSZ
  have hy0 := ne_nil_of_usub hy
  have hz0 := ne_nil_of_usub hz
  have hAL : A ⊆ labelSet T := fun x hx => by
    rcases Finset.mem_union.mp (hA hx) with h | h
    · exact List.mem_toFinset.mpr (bY x h).1
    · exact List.mem_toFinset.mpr (bZ x h).1
  set AY := A ∩ SY with hAY
  set AZ := A ∩ SZ with hAZ
  set EY := edgesBelow T y SY
  set EZ := edgesBelow T z SZ
  set P := pathE y z
  have hcard : A.card = AY.card + AZ.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hS)),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA]
  have hpar : Odd AY.card ↔ Odd AZ.card := by
    rw [hcard] at hev
    constructor
    · intro h; exact Nat.not_even_iff_odd.mp fun h' => Nat.not_even_iff_odd.mpr h
        ((Nat.even_add.mp hev).mpr h')
    · intro h; exact Nat.not_even_iff_odd.mp fun h' => Nat.not_even_iff_odd.mpr h
        ((Nat.even_add.mp hev).mp h')
  -- membership below an edge, for labels of the pair
  have hub : ∀ x ∈ SY ∪ SZ, ∀ e, e ≠ [] → (x ∈ ubelow T e ↔ e <+: uaddr T x) := by
    intro x hx e he
    rcases Finset.mem_union.mp hx with h | h
    · exact mem_ubelow_iff hnd (bY x h).1 he
    · exact mem_ubelow_iff hnd (bZ x h).1 he
  -- the pointwise classification
  have hpt : ∀ e ∈ (uaddrs T).toFinset,
      (if Odd (A ∩ ubelow T e).card then uw T e else 0) =
        (if e ∈ EY then (if Odd (AY ∩ ubelow T e).card then uw T e else 0) else 0) +
        (if e ∈ EZ then (if Odd (AZ ∩ ubelow T e).card then uw T e else 0) else 0) +
        (if e ∈ P then (if Odd AY.card then uw T e else 0) else 0) := by
    intro e heU
    obtain ⟨he0, he1, -⟩ := (mem_uaddrs_iff T e).mp (List.mem_toFinset.mp heU)
    by_cases hEY : e ∈ EY
    · have hnZ : e ∉ EZ := Finset.disjoint_left.mp hYZ hEY
      have hnP : e ∉ P := fun h => Finset.disjoint_left.mp hco h (Finset.mem_union_left _ hEY)
      have hnancY := notMem_ancE_of_edgesBelow hEY
      have hsub : A ∩ ubelow T e = AY ∩ ubelow T e := by
        ext x
        simp only [Finset.mem_inter, hAY]
        constructor
        · rintro ⟨hxA, hxe⟩
          refine ⟨⟨hxA, ?_⟩, hxe⟩
          rcases Finset.mem_union.mp (hA hxA) with h | h
          · exact h
          · exfalso
            have hex := (hub x (hA hxA) e he0).mp hxe
            rcases prefix_or_prefix hex (bZ x h).2 with hez | hze
            · exact hnP (Finset.mem_symmDiff.mpr (Or.inr
                ⟨(mem_ancE_iff hz0).mpr ⟨hez, he0, he1⟩, hnancY⟩))
            · by_cases hzeq : z = e
              · subst hzeq
                exact hnP (Finset.mem_symmDiff.mpr (Or.inr
                  ⟨(mem_ancE_iff hz0).mpr ⟨List.prefix_refl _, he0, he1⟩, hnancY⟩))
              · exact hnZ (mem_edgesBelow_iff.mpr ⟨hze, Ne.symm hzeq, x, h, hex⟩)
        · rintro ⟨⟨hxA, -⟩, hxe⟩; exact ⟨hxA, hxe⟩
      simp only [hEY, hnZ, hnP, ite_true, ite_false, add_zero, hsub]
    by_cases hEZ : e ∈ EZ
    · have hnP : e ∉ P := fun h => Finset.disjoint_left.mp hco h (Finset.mem_union_right _ hEZ)
      have hnancZ := notMem_ancE_of_edgesBelow hEZ
      have hsub : A ∩ ubelow T e = AZ ∩ ubelow T e := by
        ext x
        simp only [Finset.mem_inter, hAZ]
        constructor
        · rintro ⟨hxA, hxe⟩
          refine ⟨⟨hxA, ?_⟩, hxe⟩
          rcases Finset.mem_union.mp (hA hxA) with h | h
          · exfalso
            have hex := (hub x (hA hxA) e he0).mp hxe
            rcases prefix_or_prefix hex (bY x h).2 with hey | hye
            · exact hnP (Finset.mem_symmDiff.mpr (Or.inl
                ⟨(mem_ancE_iff hy0).mpr ⟨hey, he0, he1⟩, hnancZ⟩))
            · by_cases hyeq : y = e
              · subst hyeq
                exact hnP (Finset.mem_symmDiff.mpr (Or.inl
                  ⟨(mem_ancE_iff hy0).mpr ⟨List.prefix_refl _, he0, he1⟩, hnancZ⟩))
              · exact hEY (mem_edgesBelow_iff.mpr ⟨hye, Ne.symm hyeq, x, h, hex⟩)
          · exact h
        · rintro ⟨⟨hxA, -⟩, hxe⟩; exact ⟨hxA, hxe⟩
      simp only [hEY, hEZ, hnP, ite_true, ite_false, zero_add, add_zero, hsub]
    by_cases hP : e ∈ P
    · rcases Finset.mem_symmDiff.mp hP with ⟨hay, hnaz⟩ | ⟨haz, hnay⟩
      · have hey := ((mem_ancE_iff hy0).mp hay).1
        have hsub : A ∩ ubelow T e = AY := by
          ext x
          simp only [Finset.mem_inter, hAY]
          constructor
          · rintro ⟨hxA, hxe⟩
            refine ⟨hxA, ?_⟩
            rcases Finset.mem_union.mp (hA hxA) with h | h
            · exact h
            · exfalso
              have hex := (hub x (hA hxA) e he0).mp hxe
              rcases prefix_or_prefix hex (bZ x h).2 with hez | hze
              · exact hnaz ((mem_ancE_iff hz0).mpr ⟨hez, he0, he1⟩)
              · by_cases hzeq : z = e
                · subst hzeq; exact hnaz ((mem_ancE_iff hz0).mpr ⟨List.prefix_refl _, he0, he1⟩)
                · exact hEZ (mem_edgesBelow_iff.mpr ⟨hze, Ne.symm hzeq, x, h, hex⟩)
          · rintro ⟨hxA, hxS⟩
            exact ⟨hxA, (hub x (hA hxA) e he0).mpr (hey.trans (bY x hxS).2)⟩
        simp only [hEY, hEZ, hP, ite_true, ite_false, zero_add, hsub]
      · have hez := ((mem_ancE_iff hz0).mp haz).1
        have hsub : A ∩ ubelow T e = AZ := by
          ext x
          simp only [Finset.mem_inter, hAZ]
          constructor
          · rintro ⟨hxA, hxe⟩
            refine ⟨hxA, ?_⟩
            rcases Finset.mem_union.mp (hA hxA) with h | h
            · exfalso
              have hex := (hub x (hA hxA) e he0).mp hxe
              rcases prefix_or_prefix hex (bY x h).2 with hey | hye
              · exact hnay ((mem_ancE_iff hy0).mpr ⟨hey, he0, he1⟩)
              · by_cases hyeq : y = e
                · subst hyeq; exact hnay ((mem_ancE_iff hy0).mpr ⟨List.prefix_refl _, he0, he1⟩)
                · exact hEY (mem_edgesBelow_iff.mpr ⟨hye, Ne.symm hyeq, x, h, hex⟩)
            · exact h
          · rintro ⟨hxA, hxS⟩
            exact ⟨hxA, (hub x (hA hxA) e he0).mpr (hez.trans (bZ x hxS).2)⟩
        simp only [hEY, hEZ, hP, ite_true, ite_false, zero_add, hsub, hpar]
    -- an edge off the linkage meets `A` in nothing or all of it
    have heven : Even (A ∩ ubelow T e).card := by
      by_cases hne : (A ∩ ubelow T e).Nonempty
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨hxA, hxe⟩ := Finset.mem_inter.mp hx
        have hex := (hub x (hA hxA) e he0).mp hxe
        have hboth : e <+: y ∧ e <+: z := by
          rcases Finset.mem_union.mp (hA hxA) with h | h
          · have hey : e <+: y := by
              rcases prefix_or_prefix hex (bY x h).2 with hey | hye
              · exact hey
              · by_cases hyeq : y = e
                · rw [hyeq]
                · exact absurd (mem_edgesBelow_iff.mpr ⟨hye, Ne.symm hyeq, x, h, hex⟩) hEY
            have hay := (mem_ancE_iff hy0).mpr ⟨hey, he0, he1⟩
            have haz : e ∈ ancE z := by
              by_contra hnaz; exact hP (Finset.mem_symmDiff.mpr (Or.inl ⟨hay, hnaz⟩))
            exact ⟨hey, ((mem_ancE_iff hz0).mp haz).1⟩
          · have hez : e <+: z := by
              rcases prefix_or_prefix hex (bZ x h).2 with hez | hze
              · exact hez
              · by_cases hzeq : z = e
                · rw [hzeq]
                · exact absurd (mem_edgesBelow_iff.mpr ⟨hze, Ne.symm hzeq, x, h, hex⟩) hEZ
            have haz := (mem_ancE_iff hz0).mpr ⟨hez, he0, he1⟩
            have hay : e ∈ ancE y := by
              by_contra hnay; exact hP (Finset.mem_symmDiff.mpr (Or.inr ⟨haz, hnay⟩))
            exact ⟨((mem_ancE_iff hy0).mp hay).1, hez⟩
        have hall : A ∩ ubelow T e = A := by
          refine Finset.inter_eq_left.mpr fun x' hx' => (hub x' (hA hx') e he0).mpr ?_
          rcases Finset.mem_union.mp (hA hx') with h | h
          · exact hboth.1.trans (bY x' h).2
          · exact hboth.2.trans (bZ x' h).2
        rw [hall]; exact hev
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    simp [hEY, hEZ, hP, Nat.not_odd_iff_even.mpr heven]
  -- assemble
  rw [oddW_utreeEdges_eq hnd hAL hev, ← List.sum_toFinset _ (uaddrs_nodup T),
    Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- the three edge sets are edges of `T`
  have hbelowU : ∀ (w : List Bool) (S : Finset X), w ≠ [] →
      (∀ x ∈ S, x ∈ T.labels ∧ w <+: uaddr T x) →
      edgesBelow T w S ⊆ (uaddrs T).toFinset := fun w S hw0 hb e he => by
    obtain ⟨hwe, hne, x, hx, hex⟩ := mem_edgesBelow_iff.mp he
    have hlen : w.length < e.length := lt_of_le_of_ne hwe.length_le fun h =>
      hne (hwe.eq_of_length h).symm
    have hw1 : 1 ≤ w.length := List.length_pos_of_ne_nil hw0
    refine List.mem_toFinset.mpr ((mem_uaddrs_iff T e).mpr ⟨?_, ?_, ?_⟩)
    · intro h; rw [h] at hlen; simp at hlen
    · intro h; rw [h] at hlen; simp only [List.length_cons, List.length_nil] at hlen; omega
    · exact usub_isSome_of_prefix hex (fun h => by rw [h] at hlen; simp at hlen)
        (by rw [usub_uaddr (hb x hx).1]; rfl)
  have hEYU := hbelowU y SY hy0 bY
  have hEZU := hbelowU z SZ hz0 bZ
  have hancU : ∀ (w : List Bool) (tw : RTree X), usub T w = some tw →
      ancE w ⊆ (uaddrs T).toFinset := fun w tw hw e he => by
    obtain ⟨hew, he0, he1⟩ := (mem_ancE_iff (ne_nil_of_usub hw)).mp he
    exact List.mem_toFinset.mpr ((mem_uaddrs_iff T e).mpr ⟨he0, he1,
      usub_isSome_of_prefix hew he0 (by rw [hw]; rfl)⟩)
  have hPU : P ⊆ (uaddrs T).toFinset := fun e he => by
    rcases Finset.mem_symmDiff.mp he with ⟨h, -⟩ | ⟨h, -⟩
    · exact hancU y tY hy h
    · exact hancU z tZ hz h
  rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hEYU, Finset.inter_eq_right.mpr hEZU,
    Finset.inter_eq_right.mpr hPU]
  -- the joined tree
  simp only [edgesU, oddW_cons, oddW_append, hSY, hSZ]
  rw [oddW_inter (edgesU_sides_subset (t := RY)), oddW_inter (edgesU_sides_subset (t := RZ)),
    hSY, hSZ, oddW_prune hRY Finset.inter_subset_right, oddW_prune hRZ Finset.inter_subset_right,
    sum_raddrs_testTree hnd hy hRY hSY Finset.inter_subset_right,
    sum_raddrs_testTree hnd hz hRZ hSZ Finset.inter_subset_right]
  have hPsum : ∑ e ∈ P, (if Odd AY.card then uw T e else 0) =
      if Odd AY.card then edist T y z else 0 := by
    split_ifs <;> simp [edist, P]
  rw [hPsum]
  simp only [ite_self, zero_add]
  ring

/-! ### The law identity -/

omit [DecidableEq X] in
theorem redgeLen_mem {t : RTree X} {p : List Bool} (hp : p ∈ raddrs t) :
    redgeLen t p ∈ rtreeEdgeLengths t := by
  induction t generalizing p with
  | leaf _ => simp [raddrs] at hp
  | node a l b r ihl ihr =>
    simp only [raddrs, List.mem_cons, List.mem_append, List.mem_map] at hp
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append]
    rcases hp with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rw [redgeLen_node_false a l b r (ne_nil_of_mem_raddrs hq)]
      exact Or.inr (Or.inr (Or.inl (ihl hq)))
    · rw [redgeLen_node_true a l b r (ne_nil_of_mem_raddrs hq)]
      exact Or.inr (Or.inr (Or.inr (ihr hq)))

omit [DecidableEq X] in
theorem uw_mem {T : UTree X} {e : List Bool} (he : e ∈ uaddrs T) :
    uw T e ∈ utreeEdgeLengths T := by
  simp only [uaddrs, List.mem_cons, List.mem_append, List.mem_map] at he
  simp only [utreeEdgeLengths, List.mem_cons, List.mem_append]
  rcases he with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (redgeLen_mem hq))
  · obtain ⟨c, r, rfl⟩ : ∃ c r, q = c :: r := by
      cases q with
      | nil => exact absurd rfl (ne_nil_of_mem_raddrs hq)
      | cons c r => exact ⟨c, r, rfl⟩
    exact Or.inr (Or.inr (redgeLen_mem hq))

omit [DecidableEq X] in
theorem pathE_subset_uaddrs {T : UTree X} {y z : List Bool} {tY tZ : RTree X}
    (hy : usub T y = some tY) (hz : usub T z = some tZ) :
    pathE y z ⊆ (uaddrs T).toFinset := by
  have hancU : ∀ (w : List Bool) (tw : RTree X), usub T w = some tw →
      ancE w ⊆ (uaddrs T).toFinset := fun w tw hw e he => by
    obtain ⟨hew, he0, he1⟩ := (mem_ancE_iff (ne_nil_of_usub hw)).mp he
    exact List.mem_toFinset.mpr ((mem_uaddrs_iff T e).mpr ⟨he0, he1,
      usub_isSome_of_prefix hew he0 (by rw [hw]; rfl)⟩)
  intro e he
  rcases Finset.mem_symmDiff.mp he with ⟨h, -⟩ | ⟨h, -⟩
  · exact hancU y tY hy h
  · exact hancU z tZ hz h

omit [DecidableEq X] in
theorem edist_nonneg {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) {y z : List Bool}
    {tY tZ : RTree X} (hy : usub T y = some tY) (hz : usub T z = some tZ) :
    0 ≤ edist T y z :=
  Finset.sum_nonneg fun _ he => hT _ (uw_mem (List.mem_toFinset.mp (pathE_subset_uaddrs hy hz he)))

omit [DecidableEq X] in
theorem rsub_lengths_subset {t s : RTree X} {q : List Bool} (h : rsub t q = some s) :
    ∀ w ∈ rtreeEdgeLengths s, w ∈ rtreeEdgeLengths t := by
  induction q generalizing t with
  | nil => rw [rsub_nil] at h; cases h; exact fun w hw => hw
  | cons c q ih =>
    cases t with
    | leaf _ => cases h
    | node a l b r =>
      intro w hw
      simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append]
      cases c
      · exact Or.inr (Or.inr (Or.inl (ih h w hw)))
      · exact Or.inr (Or.inr (Or.inr (ih h w hw)))

omit [DecidableEq X] in
theorem rsub_labels_sublist {t s : RTree X} {q : List Bool} (h : rsub t q = some s) :
    (rlabels s).Sublist (rlabels t) := by
  induction q generalizing t with
  | nil => rw [rsub_nil] at h; cases h; exact List.Sublist.refl _
  | cons c q ih =>
    cases t with
    | leaf _ => cases h
    | node a l b r =>
      rw [show rlabels (RTree.node a l b r) = rlabels l ++ rlabels r from
        leaves_node_map_fst a l b r]
      cases c
      · exact (ih h).trans (List.sublist_append_left _ _)
      · exact (ih h).trans (List.sublist_append_right _ _)

theorem prune_lengths_subset {S : Finset X} {t : RTree X} {R : RTreeU X}
    (h : prune S t = some R) : ∀ w ∈ R.lengths, w ∈ rtreeEdgeLengths t := by
  induction t generalizing R with
  | leaf x =>
    simp only [prune] at h; split_ifs at h; cases h; simp [RTreeU.lengths]
  | node a l b r ihl ihr =>
    simp only [prune] at h
    rcases hl : prune S l with _ | l' <;> rcases hr : prune S r with _ | r' <;>
      rw [hl, hr] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      intro w hw <;> simp only [RTreeU.lengths, List.mem_cons, List.mem_append] at hw <;>
      simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append]
    · rcases hw with rfl | hw
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (ihr hr w hw)))
    · rcases hw with rfl | hw
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (ihl hl w hw)))
    · rcases hw with rfl | rfl | hw | hw
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (ihl hl w hw)))
      · exact Or.inr (Or.inr (Or.inr (ihr hr w hw)))

theorem prune_labels_nodup {S : Finset X} {t : RTree X} {R : RTreeU X}
    (h : prune S t = some R) (hnd : (rlabels t).Nodup) : R.labels.Nodup := by
  induction t generalizing R with
  | leaf x =>
    simp only [prune] at h; split_ifs at h; cases h; simp [RTreeU.labels, RTreeU.leaves]
  | node a l b r ihl ihr =>
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    simp only [prune] at h
    rcases hl : prune S l with _ | l' <;> rcases hr : prune S r with _ | r' <;>
      rw [hl, hr] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
    · rw [labels_unary]; exact ihr hr hndr
    · rw [labels_unary]; exact ihl hl hndl
    · rw [labels_node, List.nodup_append]
      refine ⟨ihl hl hndl, ihr hr hndr, fun x hx y hy hxy => ?_⟩
      have hx' : x ∈ rtreeLeafset l := by
        have := prune_labels hl
        exact (Finset.mem_inter.mp (this ▸ List.mem_toFinset.mpr hx)).2
      have hy' : y ∈ rtreeLeafset r := by
        have := prune_labels hr
        exact (Finset.mem_inter.mp (this ▸ List.mem_toFinset.mpr hy)).2
      exact hdisj _ (mem_rtreeLeafset.mp hx') _ (mem_rtreeLeafset.mp hy') hxy

omit [DecidableEq X] in
theorem usub_labels_nodup {T : UTree X} (hnd : T.labels.Nodup) {y : List Bool} {t : RTree X}
    (h : usub T y = some t) : (rlabels t).Nodup := by
  rw [UTree.labels, List.nodup_append] at hnd
  rcases y with _ | ⟨c, q⟩
  · simp [usub] at h
  · cases c <;> simp only [usub] at h
    · exact (rsub_labels_sublist h).nodup hnd.1
    · exact (rsub_labels_sublist h).nodup hnd.2.1

omit [DecidableEq X] in
theorem usub_lengths_subset {T : UTree X} {y : List Bool} {t : RTree X}
    (h : usub T y = some t) : ∀ w ∈ rtreeEdgeLengths t, w ∈ utreeEdgeLengths T := by
  intro w hw
  rcases y with _ | ⟨c, q⟩
  · simp [usub] at h
  · simp only [utreeEdgeLengths, List.mem_cons, List.mem_append]
    cases c <;> simp only [usub] at h
    · exact Or.inr (Or.inl (rsub_lengths_subset h w hw))
    · exact Or.inr (Or.inr (rsub_lengths_subset h w hw))

theorem sum_boolPMF_half_spin_pow' (m : ℕ) :
    ∑ c, (boolPMF (1 / 2) c).toReal * spin c ^ m = if Even m then 1 else 0 := by
  simp only [Fintype.sum_bool, boolPMF_half_toReal, spin, ite_true, Bool.false_eq_true,
    ite_false, one_pow]
  split_ifs with h
  · rw [h.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; norm_num

/- **The joint law of a co-hanging test pair.** In a tree with nonnegative branch lengths and
distinct labels, for a co-hanging test pair with disjoint leaf sets, every statistic of the
states on `SY ∪ SZ` has the same expectation as under the two test subtrees joined at their
roots by a path of length `d(y, z)`, with a uniform state at one end. -/
theorem pmfExp_leafLaw_eq_twoCluster [Fintype X] {T : UTree X}
    (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hnd : T.labels.Nodup) {y z : List Bool}
    {SY SZ : Finset X} {tY tZ : RTree X} {RY RZ : RTreeU X}
    (hy : usub T y = some tY) (hz : usub T z = some tZ)
    (hRY : prune SY tY = some RY) (hRZ : prune SZ tZ = some RZ)
    (hSY : RY.labels.toFinset = SY) (hSZ : RZ.labels.toFinset = SZ)
    (hYZ : Disjoint (edgesBelow T y SY) (edgesBelow T z SZ))
    (hco : Disjoint (pathE y z) (edgesBelow T y SY ∪ edgesBelow T z SZ))
    (hS : Disjoint SY SZ) {f : (X → Bool) → ℝ}
    (hf : ∀ σ σ' : X → Bool, (∀ x ∈ SY ∪ SZ, σ x = σ' x) → f σ = f σ') :
    pmfExp (leafLaw T) f =
      pmfExp ((boolPMF (1 / 2)).bind (RTreeU.node (edist T y z) RY 0 RZ).law) f := by
  have bY := below_of_prune hnd hy hRY hSY
  have bZ := below_of_prune hnd hz hRZ hSZ
  have hlen : ∀ w ∈ (RTreeU.node (edist T y z) RY 0 RZ).lengths, 0 ≤ w := by
    intro w hw
    simp only [RTreeU.lengths, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hw | hw
    · exact edist_nonneg hT hy hz
    · exact le_rfl
    · exact hT w (usub_lengths_subset hy w (prune_lengths_subset hRY w hw))
    · exact hT w (usub_lengths_subset hz w (prune_lengths_subset hRZ w hw))
  have hndR : (RTreeU.node (edist T y z) RY 0 RZ).labels.Nodup := by
    rw [labels_node, List.nodup_append]
    refine ⟨prune_labels_nodup hRY (usub_labels_nodup hnd hy),
      prune_labels_nodup hRZ (usub_labels_nodup hnd hz), fun x hx x' hx' hxx => ?_⟩
    subst hxx
    exact Finset.disjoint_left.mp hS (hSY ▸ List.mem_toFinset.mpr hx)
      (hSZ ▸ List.mem_toFinset.mpr hx')
  rw [pmfExp_eq_sum_chiCoeff _ (SY ∪ SZ) hf, pmfExp_eq_sum_chiCoeff _ (SY ∪ SZ) hf]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hA' := Finset.mem_powerset.mp hA
  congr 1
  have hAL : A ⊆ labelSet T := fun x hx => by
    rcases Finset.mem_union.mp (hA' hx) with h | h
    · exact List.mem_toFinset.mpr (bY x h).1
    · exact List.mem_toFinset.mpr (bZ x h).1
  have hAR : A ⊆ (RTreeU.node (edist T y z) RY 0 RZ).labels.toFinset := by
    rw [labels_node, List.toFinset_append, hSY, hSZ]; exact hA'
  rw [pmfExp_leafLaw_chi T hT hnd A hAL, pmfExp_bind]
  simp only [pmfExp_lawU_chi _ hlen hndR A hAR]
  simp only [← mul_assoc, ← Finset.sum_mul, sum_boolPMF_half_spin_pow']
  split_ifs with hev
  · rw [one_mul, oddW_twoCluster hnd hy hz hRY hRZ hSY hSZ hYZ hco hS hA' hev]
  · rw [zero_mul]

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
