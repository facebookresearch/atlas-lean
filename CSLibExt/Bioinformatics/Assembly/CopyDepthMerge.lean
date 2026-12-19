/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Sort

/-!
# The greedy copy-depth merge pass

This is an exact-rational model of the merge pass, not a reconstruction or proof of accuracy
of the entire Unicycler heuristic. The positive identifiers of segments are represented by
`Fin n` in their insertion order. There are separate ordered tables for outgoing and incoming
oriented links. On a consistent assembly graph the latter indexes the reverse of the former;
the pass consults the given tables without changing or normalizing them. In particular, the
singleton test precedes erasing orientations, and repeated occurrences are not deduplicated.

The paper's Figure S2 illustrates mergers with multiple neighbors. The named implementation
also considers a nonempty one-neighbor list. It compares the sum of the *assigned copy-depth
entries*, not necessarily the sum of the measured depths of the source segments. The pass here
rejects nonpositive target or source sums instead of dividing by zero. It also makes no claim
about native floating-point behavior, the seeding and splitting stages, biological correctness,
or the choice of tolerance. The default of the named release is `1/2`.

Source: R. R. Wick, L. M. Judd, C. L. Gorrie, and K. E. Holt, *Unicycler: Resolving bacterial
genome assemblies from short and long sequencing reads*, PLOS Comput. Biol. 13 (2017), e1005595,
<https://doi.org/10.1371/journal.pcbi.1005595>, “Multiplicity” and Supporting Fig. S2A, steps 2–3.
The exact link and score conventions follow the public Unicycler v0.4.0 implementation
(`ef43fde52d7554af1d63aad28f208cf47d17029a`), `assembly_graph.py:788–842`,
`assembly_graph_copy_depth.py:87–98,121–166,328–353,398–406`, and `settings.py:107`.
This model and its invariants are introduced here.
-/

public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.Assembly.CopyDepthMerge

open Cslib.Algorithms.Lean (DirectedAdjacency)

/-- A segment rank equipped with its orientation, `false` for forward and `true` for reverse.

Source: Unicycler v0.4.0, `assembly_graph.py:788–842`; this index is introduced here. -/
abbrev Oriented (n : ℕ) := Fin n × Bool

/-- The two ends of a positively oriented target, inspected incoming first.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:139–158`; introduced here. -/
inductive End where
  | incoming
  | outgoing
  deriving DecidableEq, Repr

/-- A table of optional per-copy depths, addressed by segment rank. `none` denotes unassigned;
`some xs` is an assignment of multiplicity `xs.length`, not a single aggregate depth.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:121–174,328–365`; introduced here. -/
abbrev Labels (n : ℕ) := Vector (Option (List ℚ)) n

/-- Fixed segment depths and ordered oriented link tables for the merge pass.
Segment ranks encode the order of inspection, independently of the order of oriented vertices
in the adjacency tables. Entries of the link lists need not be distinct.

Source: Unicycler v0.4.0, `assembly_graph.py:788–842` and
`assembly_graph_copy_depth.py:121–166`; this indexed input is introduced here. -/
structure Input (n : ℕ) where
  /-- Links from each oriented segment. -/
  outgoing : DirectedAdjacency (Oriented n)
  /-- Links to each oriented segment. -/
  incoming : DirectedAdjacency (Oriented n)
  /-- Measured segment depths before propagation. -/
  depth : Fin n → ℚ

/-- Select sources at one end of a positively oriented target. At the incoming end, retain an
oriented neighbor only if its full outgoing list is the singleton forward target; exchange
incoming and outgoing at the other end. Erase orientations after the test, preserving order
and repeated occurrences of the same rank.

Source: Unicycler v0.4.0, `assembly_graph.py:788–806,828–842`; introduced here. -/
def sources {n : ℕ} (g : Input n) (target : Fin n) (side : End) : List (Fin n) :=
  let t : Oriented n := (target, false)
  let (adj, back) := match side with
    | .incoming => (g.incoming.adjacency, g.outgoing.adjacency)
    | .outgoing => (g.outgoing.adjacency, g.incoming.adjacency)
  ((adj t).filter fun x => back x == [t]).map Prod.fst

/-- The available information for one admissible merge: the target, its chosen end, the
concatenated source entries before rescaling, and the relative discrepancy.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:121–166,328–353`; introduced here. -/
structure Choice (n : ℕ) where
  /-- Rank of the unassigned target. -/
  target : Fin n
  /-- At which end the merge was found. -/
  side : End
  /-- Source copy depths in link order. -/
  pieces : List ℚ
  /-- Absolute deviation divided by target depth. -/
  error : ℚ
  deriving DecidableEq, Repr

private def gather {n : ℕ} (a : Labels n) : List (Fin n) → Option (List ℚ)
  | [] => some []
  | i :: is => do
    let front ← a.get i
    let tail ← gather a is
    return front ++ tail

/-- Evaluate one candidate with a nonempty exclusive neighbor list, all source labels assigned,
and an unassigned target. Require positive target depth and source sum. The relative error is
`|sourceSum - targetDepth| / targetDepth` and must be strictly less than `margin`.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:121–166,328–353,398–406`.
The exact-rational candidate test and positive-denominator guards are introduced here. -/
def candidate {n : ℕ} (g : Input n) (margin : ℚ) (a : Labels n) (i : Fin n) (side : End) :
    Option (Choice n) := do
  let ns := sources g i side
  if (a.get i).isSome || ns.isEmpty then none else
    let xs ← gather a ns
    let d := g.depth i
    let err := |xs.sum - d| / d
    if 0 < d ∧ 0 < xs.sum ∧ err < margin then some ⟨i, side, xs, err⟩ else none

private def order (n : ℕ) : List (Fin n × End) :=
  (List.finRange n).flatMap fun i => [(i, .incoming), (i, .outgoing)]

/-- The admissible choices in increasing segment rank, with incoming before outgoing for
one segment. Ineligible choices are omitted without reordering the others.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:139–166`; introduced here. -/
def candidates {n : ℕ} (g : Input n) (margin : ℚ) (a : Labels n) : List (Choice n) :=
  (order n).filterMap fun (i, side) => candidate g margin a i side

-- The first minimum wins, as in a scan which replaces the incumbent only on improvement.
private def firstLeast {α : Type*} (score : α → ℚ) : List α → Option α
  | [] => none
  | x :: xs =>
    match firstLeast score xs with
    | none => some x
    | some y => if score x ≤ score y then some x else some y

/-- Choose the earliest admissible candidate of globally least relative error, or return `none`
if there is no candidate. Ties use segment rank and then incoming before outgoing.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:139–166`; introduced here. -/
def choose {n : ℕ} (g : Input n) (margin : ℚ) (a : Labels n) : Option (Choice n) :=
  firstLeast Choice.error (candidates g margin a)

/-- Rescale the source copy depths by `d / xs.sum`, then sort into descending order.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:344–353`;
this exact rational operation is introduced here. -/
def rescale (d : ℚ) (xs : List ℚ) : List ℚ :=
  (xs.map fun x => (d / xs.sum) * x).mergeSort (fun x y => decide (y ≤ x))

private def write {n : ℕ} (g : Input n) (a : Labels n) (c : Choice n) : Labels n :=
  a.set c.target.val (some (rescale (g.depth c.target) c.pieces)) c.target.isLt

/-- The number of segment positions without an assigned copy-depth list.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:356–360`;
this counting measure is introduced here. -/
def unassigned {n : ℕ} (a : Labels n) : ℕ := (Finset.univ.filter fun i => a.get i = none).card

/-- An assignment table after merging and the number of successful assignments performed by
this pass, not the number of candidates examined.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:87–98,121–166`;
this result type is introduced here. -/
structure Result (n : ℕ) where
  /-- The resulting copy-depth table. -/
  labels : Labels n
  /-- Number of unassigned targets filled by the pass. -/
  writes : ℕ
  deriving Repr

private def loop {n : ℕ} (g : Input n) (margin : ℚ) : ℕ → Labels n → Result n
  | 0, a => ⟨a, 0⟩
  | fuel + 1, a =>
    match choose g margin a with
    | none => ⟨a, 0⟩
    | some c =>
      let r := loop g margin fuel (write g a c)
      ⟨r.labels, r.writes + 1⟩

/-- Run only the merge phase with the given strict error margin; the initial labels are supplied
by the caller. At each iteration inspect the currently possible merges and commit at most one.
The loop uses the number of segment ranks as fuel.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:87–98,121–166`;
this bounded exact-rational loop is introduced here. -/
def run {n : ℕ} (g : Input n) (margin : ℚ) (a : Labels n) : Result n := loop g margin n a

private theorem gather_spec {n : ℕ} (a : Labels n) (ns : List (Fin n)) (xs : List ℚ) :
    gather a ns = some xs ↔ (∀ j ∈ ns, (a.get j).isSome = true) ∧
      xs = ns.flatMap (fun j => (a.get j).getD []) := by
  induction ns generalizing xs with
  | nil =>
    simp only [gather, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and,
      List.flatMap_nil, Option.some.injEq]
    exact eq_comm
  | cons j js ih =>
    cases hj : a.get j with
    | none => simp [gather, hj]
    | some front =>
      simp only [List.forall_mem_cons, hj, Option.isSome_some, true_and, List.flatMap_cons,
        Option.getD_some]
      cases ht : gather a js with
      | none =>
        have hn : ¬∀ i ∈ js, (a.get i).isSome = true := by
          intro h
          have hs := (ih (js.flatMap fun i => (a.get i).getD [])).2 ⟨h, rfl⟩
          simp [ht] at hs
        simp only [gather, hj, ht]
        change none = some xs ↔ _
        simp [hn]
      | some tail =>
        obtain ⟨hl, he⟩ := (ih tail).1 ht
        simp only [gather, hj, ht]
        change some (front ++ tail) = some xs ↔ _
        simp only [Option.some.injEq, he]
        exact ⟨fun h => ⟨hl, h.symm⟩, fun h => h.2.symm⟩

/-- A slot returns a choice exactly when its target is not assigned, its oriented exclusive
source list is nonempty and assigned, and its actual concatenated source depths meet the guarded
strict relative-error test. The returned witness has precisely that slot, list and score.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:121–166,328–353,398–406`;
this characterization of the exact-rational test is proved here. -/
theorem candidate_eq_some_iff {n : ℕ} (g : Input n) (margin : ℚ) (a : Labels n)
    (i : Fin n) (side : End) (c : Choice n) :
    candidate g margin a i side = some c ↔
      a.get i = none ∧ (sources g i side) ≠ [] ∧
      (∀ j ∈ sources g i side, (a.get j).isSome = true) ∧
      0 < g.depth i ∧ 0 < c.pieces.sum ∧ c.error < margin ∧
      c.target = i ∧ c.side = side ∧
      c.pieces = (sources g i side).flatMap (fun j => (a.get j).getD []) ∧
      c.error = |c.pieces.sum - g.depth i| / g.depth i := by
  cases c with
  | mk t e ps err =>
    cases hi : a.get i with
    | some l => simp [candidate, hi]
    | none =>
      cases hn : sources g i side with
      | nil => simp [candidate, hi, hn]
      | cons j js =>
        cases hx : gather a (j :: js) with
        | none =>
          have hnone : ¬∀ x ∈ j :: js, (a.get x).isSome = true := by
            intro h
            have hh := (gather_spec a (j :: js) _).2 ⟨h, rfl⟩
            simp [hx] at hh
          simp only [candidate, hi, hn, Option.isSome_none, List.isEmpty_cons, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, hx]
          change none = some (⟨t, e, ps, err⟩ : Choice n) ↔ _
          simp only [reduceCtorEq, hnone, false_and, and_false]
        | some xs =>
          obtain ⟨hm, he⟩ := (gather_spec a (j :: js) xs).1 hx
          simp only [candidate, hi, hn, Option.isSome_none, List.isEmpty_cons, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, hx]
          let errX := |xs.sum - g.depth i| / g.depth i
          let good := 0 < g.depth i ∧ 0 < xs.sum ∧ errX < margin
          change (if good then some (⟨i, side, xs, errX⟩ : Choice n) else none) =
            some ⟨t, e, ps, err⟩ ↔ _
          by_cases H : good
          · rw [ite_eq_left H]
            constructor
            · simp only [Option.some.injEq, Choice.mk.injEq]
              rintro ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨True.intro, List.cons_ne_nil _ _, hm, H.1, H.2.1, H.2.2, rfl, rfl, he, rfl⟩
            · rintro ⟨-, -, -, -, -, -, rfl, rfl, hps, herr⟩
              rw [← he] at hps
              subst ps
              exact congrArg some (congrArg (Choice.mk t e xs) herr.symm)
          · rw [ite_eq_right H]
            constructor
            · simp
            · rintro ⟨-, -, -, hd, hs, hmarg, -, -, hps, herr⟩
              rw [← he] at hps
              subst ps
              have hh : errX < margin := by
                change |xs.sum - g.depth i| / g.depth i < margin
                rwa [← herr]
              exact (H ⟨hd, hs, hh⟩).elim

private theorem firstLeast_none {α : Type*} (score : α → ℚ) (xs : List α) :
    firstLeast score xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [firstLeast]
  | cons x xs =>
    cases h : firstLeast score xs with
    | none => simp [firstLeast, h]
    | some z => by_cases hw : score x ≤ score z <;> simp [firstLeast, h, hw]

private theorem firstLeast_spec {α : Type*} (score : α → ℚ) (xs : List α) (w : α)
    (h : firstLeast score xs = some w) :
    ∃ (before after : List α), xs = before ++ w :: after ∧
      (∀ z ∈ before, score w < score z) ∧ (∀ z ∈ after, score w ≤ score z) := by
  induction xs generalizing w with
  | nil => simp [firstLeast] at h
  | cons x xs ih =>
    cases hz : firstLeast score xs with
    | none =>
      have hnil := (firstLeast_none score xs).1 hz
      have hwin : x = w := by simpa [firstLeast, hz] using h
      subst xs
      subst w
      exact ⟨[], [], rfl, by simp, by simp⟩
    | some z =>
      obtain ⟨b, a, hs, hb, ha⟩ := ih z hz
      by_cases hx : score x ≤ score z
      · have hwin : x = w := by simpa [firstLeast, hz, hx] using h
        subst w
        refine ⟨[], xs, rfl, by simp, ?_⟩
        intro y hy
        rw [hs, List.mem_append, List.mem_cons] at hy
        rcases hy with hby | rfl | hay
        · exact hx.trans (hb y hby).le
        · exact hx
        · exact hx.trans (ha y hay)
      · have hwin : z = w := by simpa [firstLeast, hz, hx] using h
        subst w
        refine ⟨x :: b, a, congrArg (x :: ·) hs, ?_, ha⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact lt_of_not_ge hx
        · exact hb y hy

private theorem mem_candidates {n : ℕ} (g : Input n) (margin : ℚ) (a : Labels n)
    (c : Choice n) :
    c ∈ candidates g margin a ↔ ∃ i side, candidate g margin a i side = some c := by
  rw [candidates, List.mem_filterMap]
  constructor
  · rintro ⟨⟨i, side⟩, -, h⟩
    exact ⟨i, side, h⟩
  · rintro ⟨i, side, h⟩
    exact ⟨(i, side), by cases side <;> simp [order, List.mem_flatMap], h⟩

/-- A successful choice is a candidate in the actual enumeration, with strictly worse scores
before it and no better score after it. This characterizes the first-in-order tie rule, not
just minimization up to ties.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:139–166`; this selection proof is new. -/
theorem choose_firstLeast {n : ℕ} {g : Input n} {margin : ℚ} {a : Labels n} {c : Choice n}
    (h : choose g margin a = some c) :
    ∃ (before after : List (Choice n)), candidates g margin a = before ++ c :: after ∧
      (∀ q ∈ before, c.error < q.error) ∧ (∀ q ∈ after, c.error ≤ q.error) :=
  firstLeast_spec Choice.error _ c h

/-- The search returns `none` exactly when no target/end pair passes the actual merge test.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:139–166`; this exhaustion proof is new. -/
theorem choose_eq_none_iff {n : ℕ} (g : Input n) (margin : ℚ) (a : Labels n) :
    choose g margin a = none ↔ ∀ i side, candidate g margin a i side = none := by
  rw [choose, firstLeast_none, candidates, List.filterMap_eq_nil_iff]
  constructor
  · intro h i side
    exact h (i, side) (by cases side <;> simp [order, List.mem_flatMap])
  · rintro h ⟨i, side⟩ -
    exact h i side

private theorem choose_candidate {n : ℕ} {g : Input n} {margin : ℚ} {a : Labels n} {c : Choice n}
    (h : choose g margin a = some c) : candidate g margin a c.target c.side = some c := by
  obtain ⟨b, d, he, -, -⟩ := choose_firstLeast h
  have hm : c ∈ candidates g margin a := by simp [he]
  obtain ⟨i, side, hi⟩ := (mem_candidates g margin a c).1 hm
  obtain ⟨-, -, -, -, -, -, ht, hs, -, -⟩ := (candidate_eq_some_iff _ _ _ _ _ _).1 hi
  rwa [ht, hs]

private theorem choose_target_unassigned {n : ℕ} {g : Input n} {margin : ℚ} {a : Labels n}
    {c : Choice n} (h : choose g margin a = some c) : a.get c.target = none :=
  ((candidate_eq_some_iff g margin a c.target c.side c).1 (choose_candidate h)).1

private lemma sum_scale (r : ℚ) (xs : List ℚ) : (xs.map (r * ·)).sum = r * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

/-- With positive target depth and source sum, rescaling preserves the number of entries and
makes their sum exactly the target depth. It puts entries in descending order and preserves
strict positivity whenever the source entries are positive.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:344–353`; these exact-arithmetic
invariants are proved here. -/
theorem rescale_spec (d : ℚ) (xs : List ℚ) (hd : 0 < d) (hs : 0 < xs.sum) :
    (rescale d xs).length = xs.length ∧ (rescale d xs).sum = d ∧
      (rescale d xs).Pairwise (· ≥ ·) ∧
      ((∀ x ∈ xs, 0 < x) → ∀ y ∈ rescale d xs, 0 < y) := by
  let ys := xs.map ((d / xs.sum) * ·)
  have hperm : (rescale d xs).Perm ys := List.mergeSort_perm _ _
  refine ⟨hperm.length_eq.trans (List.length_map _), ?_, ?_, ?_⟩
  · rw [hperm.sum_eq]
    change (xs.map ((d / xs.sum) * ·)).sum = d
    rw [sum_scale]
    exact div_mul_cancel₀ d hs.ne'
  · unfold rescale
    exact List.pairwise_mergeSort' _ _
  · intro hp y hym
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hym)
    exact mul_pos (div_pos hd hs) (hp x hx)

private theorem get_write_same {n : ℕ} (g : Input n) (a : Labels n) (c : Choice n) :
    (write g a c).get c.target = some (rescale (g.depth c.target) c.pieces) := by
  exact Vector.getElem_set_self _

private theorem get_write_other {n : ℕ} (g : Input n) (a : Labels n) (c : Choice n)
    (i : Fin n) (hi : i ≠ c.target) : (write g a c).get i = a.get i := by
  exact Vector.getElem_set_ne _ _ (fun e => hi (Fin.ext e.symm))

private theorem unknown_positive {n : ℕ} {a : Labels n} {i : Fin n} (hi : a.get i = none) :
    0 < unassigned a := by
  apply Finset.card_pos.mpr
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private theorem unassigned_write {n : ℕ} (g : Input n) (a : Labels n) (c : Choice n)
    (hc : a.get c.target = none) : unassigned (write g a c) + 1 = unassigned a := by
  unfold unassigned
  have h : (Finset.univ.filter fun i => (write g a c).get i = none) =
      (Finset.univ.filter fun i => a.get i = none).erase c.target := by
    ext i
    by_cases hi : i = c.target
    · subst i
      simp [get_write_same]
    · simp [hi, get_write_other g a c i hi]
  rw [h, Finset.card_erase_of_mem (by simp [hc])]
  have hn := unknown_positive hc
  unfold unassigned at hn
  omega

private theorem selected_valid {n : ℕ} {g : Input n} {margin : ℚ} {a : Labels n} {c : Choice n}
    (h : choose g margin a = some c) :
    0 < g.depth c.target ∧ 0 < c.pieces.sum ∧
      c.pieces = (sources g c.target c.side).flatMap (fun i => (a.get i).getD []) := by
  obtain ⟨-, -, -, hd, hs, -, -, -, hp, -⟩ :=
    (candidate_eq_some_iff _ _ _ _ _ _).1 (choose_candidate h)
  exact ⟨hd, hs, hp⟩

/-- A single merge with its choice witness and updated labels. No write occurs when no candidate
passes the strict error test.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:121–166`; introduced here. -/
def mergeStep {n : ℕ} (g : Input n) (margin : ℚ) (a : Labels n) : Option (Choice n × Labels n) :=
  (choose g margin a).map fun c => (c, write g a c)

/-- A successful step realizes the chosen actual candidate. It changes only the unassigned target,
fills it with the rescaled entries, and lowers the number of unassigned positions by exactly one.
Combine this with `choose_firstLeast` for the score and tie rule, and `rescale_spec` for the sum,
order and positivity of its stored list.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:121–166,328–353`;
these exact write invariants are proved here. -/
theorem mergeStep_spec {n : ℕ} {g : Input n} {margin : ℚ} {a b : Labels n} {c : Choice n}
    (h : mergeStep g margin a = some (c, b)) :
    choose g margin a = some c ∧ candidate g margin a c.target c.side = some c ∧
      a.get c.target = none ∧ b.get c.target = some (rescale (g.depth c.target) c.pieces) ∧
      (∀ i ≠ c.target, b.get i = a.get i) ∧ unassigned b + 1 = unassigned a := by
  cases hs : choose g margin a with
  | none => simp [mergeStep, hs] at h
  | some q =>
    have e : q = c ∧ write g a q = b := by simpa [mergeStep, hs] using h
    rcases e with ⟨rfl, rfl⟩
    exact ⟨rfl, choose_candidate hs, choose_target_unassigned hs, get_write_same _ _ _,
      get_write_other _ _ _, unassigned_write _ _ _ (choose_target_unassigned hs)⟩

/-- The list written by a successful merge has one entry per source copy-depth entry, counting
all occurrences in the exclusive neighbor list. Its total equals the target depth, it is
nonempty and descending, and all entries are positive if the old assigned entries were positive.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:121–166,328–353`;
these exact output properties are proved here. -/
theorem mergeStep_output {n : ℕ} {g : Input n} {margin : ℚ} {a b : Labels n} {c : Choice n}
    (h : mergeStep g margin a = some (c, b)) :
    ∃ ys : List ℚ, b.get c.target = some ys ∧
      ys.length = ((sources g c.target c.side).map (fun i => ((a.get i).getD []).length)).sum ∧
      ys.sum = g.depth c.target ∧ ys ≠ [] ∧ ys.Pairwise (· ≥ ·) ∧
      ((∀ i zs, a.get i = some zs → ∀ z ∈ zs, 0 < z) → ∀ y ∈ ys, 0 < y) := by
  obtain ⟨hchoose, -, -, hw, -, -⟩ := mergeStep_spec h
  obtain ⟨hd, hs, hp⟩ := selected_valid hchoose
  obtain ⟨hlen, hsum, hsort, hpos⟩ := rescale_spec (g.depth c.target) c.pieces hd hs
  have hnonempty : rescale (g.depth c.target) c.pieces ≠ [] := by
    intro he
    rw [he, List.sum_nil] at hsum
    exact hd.ne' hsum.symm
  refine ⟨_, hw, by rw [hlen, hp, List.length_flatMap], hsum, hnonempty, hsort, ?_⟩
  intro hsource
  apply hpos
  rw [hp]
  intro z hz
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hz
  cases hh : a.get i with
  | none => simp [hh] at hi
  | some zs => exact hsource i zs hh z (by simpa [hh] using hi)

private def Preserves {n : ℕ} (a b : Labels n) : Prop :=
  ∀ i xs, a.get i = some xs → b.get i = some xs

private theorem write_preserves {n : ℕ} (g : Input n) (a : Labels n) (c : Choice n)
    (hc : a.get c.target = none) : Preserves a (write g a c) := by
  intro i xs hi
  have hn : i ≠ c.target := by
    rintro rfl
    simp [hc] at hi
  rwa [get_write_other _ _ _ _ hn]

private theorem loop_spec {n : ℕ} (g : Input n) (margin : ℚ) (fuel : ℕ) (a : Labels n)
    (hbound : unassigned a ≤ fuel) :
    let r := loop g margin fuel a
    choose g margin r.labels = none ∧ Preserves a r.labels ∧
      r.writes + unassigned r.labels = unassigned a := by
  induction fuel generalizing a with
  | zero =>
    have hs : choose g margin a = none := by
      cases he : choose g margin a with
      | none => rfl
      | some c => have := unknown_positive (choose_target_unassigned he); omega
    exact ⟨hs, fun _ _ h => h, Nat.zero_add _⟩
  | succ fuel ih =>
    cases he : choose g margin a with
    | none => simp [loop, he, Preserves]
    | some c =>
      have hun := choose_target_unassigned he
      have hu := unassigned_write g a c hun
      obtain ⟨hstop, hp, hw⟩ := ih (write g a c) (by omega)
      change let r := loop g margin (fuel + 1) a
             choose g margin r.labels = none ∧ Preserves a r.labels ∧
               r.writes + unassigned r.labels = unassigned a
      simp only [loop, he]
      exact ⟨hstop, fun i xs hi => hp i xs (write_preserves g a c hun i xs hi), by omega⟩

/-- The bounded merge pass saturates: no target/end pair passes the merge test afterwards. Every
previously assigned list is unchanged. The number of successful writes is exactly the decrease
in the unassigned count and is at most the number of segments. This holds without acyclicity or
any assumption about the correctness of the initial assignments.

Source: Unicycler v0.4.0, `assembly_graph_copy_depth.py:87–98,121–166`;
these finite-loop properties are proved here. -/
theorem run_spec {n : ℕ} (g : Input n) (margin : ℚ) (a : Labels n) :
    let r := run g margin a
    (∀ i side, candidate g margin r.labels i side = none) ∧
      (∀ i xs, a.get i = some xs → r.labels.get i = some xs) ∧
      r.writes + unassigned r.labels = unassigned a ∧ r.writes ≤ n := by
  have ha : unassigned a ≤ n := by
    simpa [unassigned] using
      Finset.card_le_univ (Finset.univ.filter fun i : Fin n => a.get i = none)
  obtain ⟨hstop, hp, hw⟩ := loop_spec g margin n a ha
  exact ⟨(choose_eq_none_iff _ _ _).1 hstop, hp, hw, by unfold run; omega⟩

end Cslib.Bioinformatics.Assembly.CopyDepthMerge
