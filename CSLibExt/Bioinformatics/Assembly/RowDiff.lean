/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.PFun
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The RowDiff transform of graph annotations and its anchor conditions

RowDiff (Danciu, Karasikov, Mustafa, Kahles and Rätsch 2021) sparsifies the binary annotation
matrix `A` of a de Bruijn graph, whose row `A u` marks the labels of the vertex `u`. Each vertex
`u` that is not a sink has a RowDiff successor `succ u`, one of its out-neighbours, and an anchor
vector `a` marks the vertices whose rows are kept. The transformed matrix keeps the row of an
anchor and replaces the row of any other vertex `u` by the element-wise XOR of `A u` and
`A (succ u)`. Algorithm 1 inverts it: from a vertex, it follows `succ` to the first anchor and
XORs the transformed rows on the way. A RowDiff cycle is a cycle of the successor map.

Here the vertices form any type `V`, the successor choice is any partial function
`succ : V → Option V`, and the sinks are the vertices `u` with `succ u = none`; the labels form a
type `L`, the annotation matrix is given by its rows `A : V → L → Bool`, and the anchor vector is
`a : V → Bool`. The source takes for `succ u` the lexicographically largest out-neighbour of `u` in
the de Bruijn graph of the `k`-mers of a set of sequences, defined exactly when `u` is not a sink;
none of the results depends on that choice.

## Main definitions

* `transform succ a A`: the RowDiff-transformed matrix `A*`.
* `reconstruct succ a B i`: Algorithm 1 run on the matrix `B` from the vertex `i`, as the partial
  value of its loop (`PFun.fix`), which is defined exactly when the loop halts.
* `IsCycle succ c`: the pairwise distinct vertices `c 0, …, c (r - 1)` form a RowDiff cycle.

## Main results

* `forall_dom_reconstruct_iff` (the source's Proposition 1): for finitely many vertices,
  Algorithm 1 halts from every vertex if and only if every sink is an anchor and every RowDiff
  cycle contains an anchor.
* `eq_of_mem_reconstruct` (Proposition 2): whenever Algorithm 1, run on `transform succ a A`,
  halts from a vertex `i`, it returns the original row `A i`.
* `popcount_transform_le` (Proposition 4): once every vertex whose transformed row has more set
  bits than its original row is made an anchor as well, no row of the transformed matrix has more
  set bits than the corresponding row of `A`.

## Modelling notes

* Algorithm 1 halts from `i` exactly when its loop reaches an anchor after finitely many passes
  (`dom_reconstruct_iff`: some iterate `succⁿ i` is defined and is an anchor). A pass from a
  vertex that is neither an anchor nor has a successor is undefined, so the run does not halt.
* The source requires sinks to be anchors and does not define the transformed row of a sink that
  is not an anchor; `transform` keeps the row there. Proposition 1 does not involve the
  transformed rows, and a run of Algorithm 1 that halts never reaches such a sink, so
  Proposition 2 does not depend on this choice either.
* The source's anchor optimization makes an anchor of every vertex `v` with
  `popcount (A* v) > popcount (A v)`, for the transform `A*` of the anchors it starts from, and
  keeps the other anchors; Proposition 4 is about the transform for the new anchors.
  `popcount_transform_le` allows any larger set of anchors.
* The "if" direction of Proposition 1 needs finitely many vertices: on an infinite vertex type, a
  successor path without anchors may neither end nor close a cycle.
* Not covered: the anchor assignment (the source's Algorithm 2 and Proposition 3), and the
  bounds on path lengths and running times.

## References

* D. Danciu, M. Karasikov, H. Mustafa, A. Kahles and G. Rätsch, *Topology-based sparsification
  of graph annotations*, Bioinformatics 37 (Supplement 1) (2021) i169–i176: Sections 2.1–2.3.1,
  Algorithm 1 and Propositions 1, 2 and 4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.RowDiff

variable {V L : Type*}

/-- **RowDiff transform of an annotation matrix.** For a successor choice `succ : V → Option V`
(a vertex `u` with `succ u = none` is a sink: it has no RowDiff successor), an anchor vector
`a : V → Bool` and an annotation matrix given by its rows `A : V → L → Bool`, the row of the
transformed matrix `A*` at a vertex `u` is `A u` if `u` is an anchor (`a u = true`), and otherwise
the element-wise XOR of `A u` and `A v` for the successor `v` of `u`, `succ u = some v`. At a sink
that is not an anchor it is `A u`.

Source: D. Danciu, M. Karasikov, H. Mustafa, A. Kahles and G. Rätsch, *Topology-based
sparsification of graph annotations*, Bioinformatics 37 (Supplement 1) (2021) i169–i176,
Section 2.2. -/
def transform (succ : V → Option V) (a : V → Bool) (A : V → L → Bool) (u : V) : L → Bool :=
  if a u then A u else
    match succ u with
    | some v => fun l => xor (A u l) (A v l)
    | none => A u

-- One pass through the loop of Algorithm 1, on its state (current vertex, accumulated row): at an
-- anchor the loop ends and returns the row (`Sum.inl`); at any other vertex it moves to the
-- successor `j` and XORs the row `B j` into the accumulated row (`Sum.inr`); at a sink that is not
-- an anchor the pass is undefined.
def reconstructStep (succ : V → Option V) (a : V → Bool) (B : V → L → Bool) :
    V × (L → Bool) →. (L → Bool) ⊕ (V × (L → Bool)) := fun s =>
  if a s.1 then Part.some (Sum.inl s.2) else
    match succ s.1 with
    | some j => Part.some (Sum.inr (j, fun l => xor (s.2 l) (B j l)))
    | none => Part.none

/-- **RowDiff row reconstruction (Algorithm 1).** Run on a matrix given by its rows
`B : V → L → Bool` (the source runs it on the transformed matrix `A*`), a successor choice `succ`
and an anchor vector `a`, from a vertex `i`: the accumulated row starts as `B i`; while the
current vertex is not an anchor, the loop moves to its successor `j` and XORs `B j` into the row
element-wise; at an anchor it returns the row. `reconstruct succ a B i` is the partial value of
this loop (`PFun.fix`): it is defined exactly when the loop reaches an anchor after finitely many
passes, and its value is then the returned row; a pass from a vertex that is neither an anchor
nor has a successor is undefined.

Source: D. Danciu, M. Karasikov, H. Mustafa, A. Kahles and G. Rätsch, *Topology-based
sparsification of graph annotations*, Bioinformatics 37 (Supplement 1) (2021) i169–i176,
Section 2.2, Algorithm 1. -/
def reconstruct (succ : V → Option V) (a : V → Bool) (B : V → L → Bool) (i : V) :
    Part (L → Bool) :=
  (reconstructStep succ a B).fix (i, B i)

/-- **RowDiff cycle.** For a successor choice `succ : V → Option V`, `IsCycle succ c` says that
`c : Fin r → V` lists the vertices of a RowDiff cycle `c 0 → c 1 → ⋯ → c (r - 1) → c 0`: there is
at least one (`0 < r`), they are pairwise distinct, and the successor of each is the next one,
cyclically: `succ (c i) = some (c (i + 1 mod r))`.

Source: D. Danciu, M. Karasikov, H. Mustafa, A. Kahles and G. Rätsch, *Topology-based
sparsification of graph annotations*, Bioinformatics 37 (Supplement 1) (2021) i169–i176,
Section 2.2. -/
def IsCycle (succ : V → Option V) {r : ℕ} (c : Fin r → V) : Prop :=
  0 < r ∧ Function.Injective c ∧ ∀ i, succ (c i) = some (c (finRotate r i))

-- The vertex reached from `i` after `n` successor steps, `succⁿ i`, or `none` if a step
-- leaves a sink.
def succIter (succ : V → Option V) : ℕ → V → Option V
  | 0, i => some i
  | n + 1, i => (succ i).bind (succIter succ n)

-- The number of set bits of a row.
def popcount [Fintype L] (x : L → Bool) : ℕ := (Finset.univ.filter fun l => x l = true).card

theorem succIter_succ' (succ : V → Option V) (n : ℕ) (i : V) :
    succIter succ (n + 1) i = (succIter succ n i).bind succ := by
  induction n generalizing i with
  | zero =>
    change (succ i).bind (succIter succ 0) = succ i
    cases succ i <;> rfl
  | succ n ih =>
    change (succ i).bind (succIter succ (n + 1)) = ((succ i).bind (succIter succ n)).bind succ
    rw [Option.bind_assoc]
    congr 1
    funext j
    exact ih j

private theorem inl_mem_reconstructStep {succ : V → Option V} {a : V → Bool} {B : V → L → Bool}
    {v : V} {row b : L → Bool} :
    Sum.inl b ∈ reconstructStep succ a B (v, row) ↔ a v = true ∧ b = row := by
  unfold reconstructStep
  cases ha : a v
  · cases succ v <;> simp
  · simp [eq_comm]

private theorem inr_mem_reconstructStep {succ : V → Option V} {a : V → Bool} {B : V → L → Bool}
    {v v' : V} {row row' : L → Bool} :
    Sum.inr (v', row') ∈ reconstructStep succ a B (v, row) ↔
      a v = false ∧ succ v = some v' ∧ row' = fun l => xor (row l) (B v' l) := by
  unfold reconstructStep
  cases ha : a v
  · cases hs : succ v with
    | none => simp
    | some w =>
      simp only [Bool.false_eq_true, ↓reduceIte, Part.mem_some_iff, Sum.inr.injEq, Prod.mk.injEq,
        Option.some.injEq, true_and]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  · simp

theorem dom_fix_reconstructStep_iff (succ : V → Option V) (a : V → Bool) (B : V → L → Bool)
    (s : V × (L → Bool)) :
    ((reconstructStep succ a B).fix s).Dom ↔ ∃ n j, succIter succ n s.1 = some j ∧ a j = true := by
  constructor
  · intro h
    refine PFun.fixInduction' (C := fun s => ∃ n j, succIter succ n s.1 = some j ∧ a j = true)
      (Part.get_mem h) ?_ ?_
    · rintro ⟨v, row⟩ hv
      exact ⟨0, v, rfl, (inl_mem_reconstructStep.1 hv).1⟩
    · rintro ⟨v₀, row₀⟩ ⟨v₁, row₁⟩ - hv ⟨n, j, hn, hj⟩
      obtain ⟨-, hs, -⟩ := inr_mem_reconstructStep.1 hv
      exact ⟨n + 1, j, by simpa [succIter, hs] using hn, hj⟩
  · rintro ⟨n, j, hn, hj⟩
    induction n generalizing s with
    | zero =>
      obtain ⟨v, row⟩ := s
      cases hn
      exact Part.dom_iff_mem.2 ⟨row, PFun.fix_stop (inl_mem_reconstructStep.2 ⟨hj, rfl⟩)⟩
    | succ n ih =>
      obtain ⟨v, row⟩ := s
      cases ha : a v
      · obtain ⟨v', hv', hn'⟩ : ∃ v', succ v = some v' ∧ succIter succ n v' = some j := by
          simp only [succIter] at hn
          cases hs : succ v with
          | none => simp [hs] at hn
          | some v' => exact ⟨v', rfl, by simpa [hs] using hn⟩
        rw [PFun.fix_fwd_eq (inr_mem_reconstructStep.2 ⟨ha, hv', rfl⟩)]
        exact ih _ hn'
      · exact Part.dom_iff_mem.2 ⟨row, PFun.fix_stop (inl_mem_reconstructStep.2 ⟨ha, rfl⟩)⟩

theorem dom_reconstruct_iff (succ : V → Option V) (a : V → Bool) (B : V → L → Bool) (i : V) :
    (reconstruct succ a B i).Dom ↔ ∃ n j, succIter succ n i = some j ∧ a j = true :=
  dom_fix_reconstructStep_iff succ a B (i, B i)

/-- **RowDiff reconstruction halts everywhere iff sinks and RowDiff cycles hold anchors.** Let the
vertex type `V` be finite, `succ : V → Option V` a successor choice and `a : V → Bool` an anchor
vector. For any matrix `B : V → L → Bool` it runs on, such as the transformed matrix, Algorithm 1
halts from every starting vertex (`reconstruct succ a B i` is defined for every `i`) if and only
if every sink, a vertex `u` with `succ u = none`, is an anchor and every RowDiff cycle contains at
least one anchor.

Source: D. Danciu, M. Karasikov, H. Mustafa, A. Kahles and G. Rätsch, *Topology-based
sparsification of graph annotations*, Bioinformatics 37 (Supplement 1) (2021) i169–i176,
Section 2.2, Proposition 1. -/
theorem forall_dom_reconstruct_iff [Finite V] (succ : V → Option V) (a : V → Bool)
    (B : V → L → Bool) :
    (∀ i, (reconstruct succ a B i).Dom) ↔
      (∀ u, succ u = none → a u = true) ∧
        ∀ (r : ℕ) (c : Fin r → V), IsCycle succ c → ∃ j, a (c j) = true := by
  simp only [dom_reconstruct_iff]
  constructor
  · intro h
    refine ⟨fun u hu => ?_, fun r c hc => ?_⟩
    · obtain ⟨n, j, hn, hj⟩ := h u
      cases n with
      | zero => cases hn; exact hj
      | succ n => simp [succIter, hu] at hn
    · obtain ⟨n, j, hn, hj⟩ := h (c ⟨0, hc.1⟩)
      have key : ∀ (m : ℕ) (k : Fin r), ∃ k', succIter succ m (c k) = some (c k') := by
        intro m
        induction m with
        | zero => exact fun k => ⟨k, rfl⟩
        | succ m ih =>
          intro k
          obtain ⟨k', hk'⟩ := ih (finRotate r k)
          refine ⟨k', ?_⟩
          change (succ (c k)).bind (succIter succ m) = some (c k')
          rw [hc.2.2 k]
          exact hk'
      obtain ⟨k', hk'⟩ := key n ⟨0, hc.1⟩
      rw [hk'] at hn
      cases hn
      exact ⟨k', hj⟩
  · rintro ⟨hsink, hcyc⟩ i
    by_contra hne
    simp only [not_exists, not_and] at hne
    have hdef : ∀ n, ∃ j, succIter succ n i = some j := by
      intro n
      induction n with
      | zero => exact ⟨i, rfl⟩
      | succ n ih =>
        obtain ⟨j, hj⟩ := ih
        rw [succIter_succ', hj, Option.bind_some]
        cases hs : succ j with
        | none => exact absurd (hsink j hs) (hne n j hj)
        | some j' => exact ⟨j', rfl⟩
    choose p hp using hdef
    have hpa : ∀ n, a (p n) ≠ true := fun n => hne n (p n) (hp n)
    have hps : ∀ n, succ (p n) = some (p (n + 1)) := by
      intro n
      have h := hp (n + 1)
      rwa [succIter_succ', hp n, Option.bind_some] at h
    obtain ⟨x, y, hxy, hpxy⟩ := Finite.exists_ne_map_eq_of_infinite p
    have hex : ∃ m', ∃ m < m', p m = p m' := by
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨y, x, h, hpxy⟩
      · exact ⟨x, y, h, hpxy.symm⟩
    classical
    obtain ⟨m, hmm', hpm⟩ := Nat.find_spec hex
    have hmin : ∀ k < Nat.find hex, ∀ k' < k, p k' ≠ p k :=
      fun k hk k' hk' heq => Nat.find_min hex hk ⟨k', hk', heq⟩
    obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = m + (r + 1) := ⟨Nat.find hex - m - 1, by omega⟩
    have hc : IsCycle succ (fun j : Fin (r + 1) => p (m + j)) := by
      refine ⟨Nat.succ_pos r, fun j₁ j₂ hj => ?_, fun j => ?_⟩
      · by_contra hne'
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with h | h
        · exact hmin (m + j₂) (by omega) (m + j₁) (by omega) hj
        · exact hmin (m + j₁) (by omega) (m + j₂) (by omega) hj.symm
      · simp only
        rw [hps, coe_finRotate]
        split_ifs with hj
        · subst hj
          have hlast : p (m + r + 1) = p m := by
            rw [hpm, hr]
            rfl
          simp only [Fin.val_last]
          rw [hlast]
          rfl
        · rfl
    obtain ⟨j, hj⟩ := hcyc (r + 1) _ hc
    exact hpa (m + j) hj

/-- **RowDiff reconstruction returns the original row whenever it halts.** For a successor choice
`succ : V → Option V`, an anchor vector `a : V → Bool` and an annotation matrix given by its rows
`A : V → L → Bool`, if Algorithm 1, run on the transformed matrix `transform succ a A` from a
vertex `i`, halts and returns the row `r`, then `r = A i`.

Source: D. Danciu, M. Karasikov, H. Mustafa, A. Kahles and G. Rätsch, *Topology-based
sparsification of graph annotations*, Bioinformatics 37 (Supplement 1) (2021) i169–i176,
Section 2.2, Proposition 2. -/
theorem eq_of_mem_reconstruct (succ : V → Option V) (a : V → Bool) (A : V → L → Bool) {i : V}
    {r : L → Bool} (h : r ∈ reconstruct succ a (transform succ a A) i) : r = A i := by
  have key : ∀ s : V × (L → Bool), r ∈ (reconstructStep succ a (transform succ a A)).fix s →
      r = fun l => xor (xor (s.2 l) (transform succ a A s.1 l)) (A s.1 l) := by
    intro s hs
    refine PFun.fixInduction'
      (C := fun s => r = fun l => xor (xor (s.2 l) (transform succ a A s.1 l)) (A s.1 l)) hs ?_ ?_
    · rintro ⟨v, row⟩ hv
      obtain ⟨ha, rfl⟩ := inl_mem_reconstructStep.1 hv
      funext l
      simp [transform, ha]
    · rintro ⟨v₀, row₀⟩ ⟨v₁, row₁⟩ - hv ih
      obtain ⟨ha, hs, rfl⟩ := inr_mem_reconstructStep.1 hv
      have hB : transform succ a A v₀ = fun l => xor (A v₀ l) (A v₁ l) := by
        simp [transform, ha, hs]
      rw [ih]
      funext l
      simp only [hB]
      generalize transform succ a A v₁ l = x
      cases row₀ l <;> cases A v₀ l <;> cases A v₁ l <;> cases x <;> rfl
  rw [key _ h]
  funext l
  dsimp only
  generalize transform succ a A i l = x
  cases x <;> cases A i l <;> rfl

/-- **The RowDiff anchor optimization never makes a row denser.** Let `L` be finite, `succ` a
successor choice, `A : V → L → Bool` an annotation matrix and `a : V → Bool` an anchor vector, and
let `a'` be an anchor vector that keeps every anchor of `a` and also makes an anchor of every
vertex `v` whose transformed row has more set bits than its original row,
`popcount (A v) < popcount (transform succ a A v)`, where `popcount x` counts the labels `l` with
`x l = true`. Then every row of the transform for the new anchors, `transform succ a' A`, has at
most as many set bits as the corresponding row of `A`. (The source's optimization takes for `a'`
exactly the anchors of `a` and those vertices.)

Source: D. Danciu, M. Karasikov, H. Mustafa, A. Kahles and G. Rätsch, *Topology-based
sparsification of graph annotations*, Bioinformatics 37 (Supplement 1) (2021) i169–i176,
Section 2.3.1, Proposition 4. -/
theorem popcount_transform_le [Fintype L] (succ : V → Option V) (a a' : V → Bool)
    (A : V → L → Bool) (ha : ∀ v, a v = true → a' v = true)
    (hopt : ∀ v, popcount (A v) < popcount (transform succ a A v) → a' v = true) (v : V) :
    popcount (transform succ a' A v) ≤ popcount (A v) := by
  cases h' : a' v
  · have h₁ : a v = false := by
      cases h : a v
      · rfl
      · simpa [h'] using ha v h
    have h₂ : transform succ a' A v = transform succ a A v := by
      simp [transform, h', h₁]
    rw [h₂]
    by_contra hlt
    simpa [h'] using hopt v (Nat.lt_of_not_le hlt)
  · simp [transform, h']

end Cslib.Bioinformatics.Assembly.RowDiff
