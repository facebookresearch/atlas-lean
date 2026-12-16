/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxCut
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted MAX-CUT: the random cut and the method of conditional expectations

A weighted graph is a finite simple graph `G : SimpleGraph V` with a weight `w e` for each edge;
simple graphs are undirected and loopless, and nonnegativity is assumed where it is used. An
assignment `x : V → Bool` puts each vertex on one side, and `cutWeight G w x` is the total weight
of the edges that `x` cuts (`cutsEdge`). `maxCutWeight G w` is the largest cut weight, the
optimum `OPT`.

A partial assignment `p : V → Option Bool` fixes some vertices. Its completions are the total
assignments that agree with it, and `condAvg f p` is the average of `f` over them: under a
uniformly random assignment, the conditional expectation of `f` given the bits that `p` fixes.
It is defined from the finite set of completions, not postulated. Fixing a free vertex both ways
splits the completions in half, so the conditional average is the mean of its two refinements
(`condAvg_split`), and one of them is at least as large. `condRun` fixes the vertices of a list in
order, each time keeping the larger refinement, and its score never decreases.

For the cut weight the conditional average has a closed form (`cutScore_eq_condAvg`): an edge
whose endpoints are both fixed contributes its weight if they differ and nothing otherwise; an
edge with a free endpoint contributes half its weight. Only the two endpoints of each edge are
used; the edge indicators are not jointly independent (three edges of a triangle are never all
cut). `conditionalCut` computes this score at every step and returns the assignment and its
trace of scores. For any order the trace starts at half the total edge weight and never decreases.
If the order lists every vertex, the last score is the weight of the returned assignment. In that
case the assignment cuts at least half the total edge weight, hence at least `OPT / 2` when the
edge weights are nonnegative. The trace records one step per list entry
(`conditionalCut_trace_length`); no running-time theorem is stated here.
`MaxCutConditionalBridge` identifies `cutWeight` with the weight-matrix cut weight of
`MathlibExt.Combinatorics.Optimization.GoemansWilliamson`.

## Main results

* `sum_cutWeight`: summed over all assignments, the cut weight is `2 ^ |V| * (∑ w) / 2`.
* `maxCutWeight_le_two_mul_avg`: for nonnegative weights, `OPT` is at most twice the average.
* `condAvg_split`: the conditional average is the mean of its two refinements at a free vertex.
* `exists_le_condAvg`: some completion is at least the conditional average.
* `condAvg_le_condRun`: for any function, a run over a list containing every vertex returns an
  assignment scoring at least the initial conditional average.
* `cutScore_eq_condAvg`: the closed form of the conditional expected cut weight.
* `totalWeight_le_two_mul_conditionalCut`, `avg_cutWeight_le_conditionalCut`: when the order
  lists every vertex, the returned cut reaches the mean, which equals half the total weight.
  `maxCutWeight_le_two_mul_conditionalCut` also bounds the optimum for nonnegative edge weights.
* `conditionalCut_trace_head?`, `conditionalCut_trace_isChain`, `conditionalCut_trace_getLast?`:
  the trace starts at `(∑ w) / 2` and never decreases. If the order lists every vertex, it ends
  at the weight of the assignment.
* `maxCutWeight_le_two_mul_of_check`: for nonnegative edge weights, any certificate that passes
  `CutCertificate.check` cuts at least `OPT / 2`. The check reads only the assignment.
* `cutScore_fix_true_sub_false`, `condStep_cutScore`, `condStep_cutScore_one`: each step is greedy,
  putting the vertex on the side that cuts more weight (with unit weights, more edges) to the
  fixed neighbors, and on `false` on a tie.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, Theorem 5.3, Section 5.2 and Exercise 5.2.
  <https://www.designofapproxalgs.com/>
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MaxCut

open Finset

variable {V : Type*} {R : Type*}

/-! ### Weighted cuts -/

section Weighted

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

section Sum

variable [AddCommMonoid R] (w : Sym2 V → R)

/-- The total weight of the edges of `G` cut by the assignment `x`. -/
def cutWeight (x : V → Bool) : R :=
  ∑ e ∈ G.edgeFinset, if cutsEdge x e then w e else 0

/-- The total weight of the edges of `G`. -/
def totalWeight : R :=
  ∑ e ∈ G.edgeFinset, w e

/-- A constant assignment cuts nothing. -/
theorem cutWeight_const (b : Bool) : cutWeight G w (fun _ => b) = 0 := by
  refine sum_eq_zero fun e _ => ?_
  induction e using Sym2.ind with
  | _ a c => simp

end Sum

/-- With unit weights the cut weight is the number of cut edges. -/
theorem cutWeight_one [AddCommMonoidWithOne R] (x : V → Bool) :
    cutWeight G (fun _ => (1 : R)) x = cutCount G x := by
  rw [cutWeight, cutCount, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

section Order

variable [AddCommMonoid R] [LinearOrder R]

/-- The largest cut weight over all assignments, the MAX-CUT optimum. -/
def maxCutWeight [DecidableEq V] (w : Sym2 V → R) : R :=
  (univ : Finset (V → Bool)).sup' univ_nonempty (cutWeight G w)

variable {G} {w : Sym2 V → R}

theorem cutWeight_le_maxCutWeight [DecidableEq V] (x : V → Bool) :
    cutWeight G w x ≤ maxCutWeight G w :=
  le_sup' (cutWeight G w) (mem_univ x)

theorem exists_cutWeight_eq_maxCutWeight [DecidableEq V] :
    ∃ x, cutWeight G w x = maxCutWeight G w := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup' univ_nonempty (cutWeight G w)
  exact ⟨x, hx.symm⟩

variable [IsOrderedAddMonoid R]

theorem cutWeight_nonneg (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (x : V → Bool) :
    0 ≤ cutWeight G w x :=
  sum_nonneg fun e he => by split_ifs <;> simp [hw e he]

theorem cutWeight_le_totalWeight (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (x : V → Bool) :
    cutWeight G w x ≤ totalWeight G w :=
  sum_le_sum fun e he => by split_ifs <;> simp [hw e he]

theorem maxCutWeight_le_totalWeight [DecidableEq V] (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    maxCutWeight G w ≤ totalWeight G w :=
  sup'_le _ _ fun x _ => cutWeight_le_totalWeight hw x

end Order

end Weighted

/-! ### Conditional averages over the completions of a partial assignment -/

section Conditional

/-- The values that the partial assignment `p` allows at `v`: its value if it fixes `v`, and
both values otherwise. -/
def allowed (p : V → Option Bool) (v : V) : Finset Bool :=
  match p v with
  | some b => {b}
  | none => univ

theorem mem_allowed {p : V → Option Bool} {v : V} {c : Bool} :
    c ∈ allowed p v ↔ ∀ d, p v = some d → c = d := by
  unfold allowed
  cases p v <;> simp

variable [DecidableEq V]

/-- Fix the vertex `v` to `b`, leaving the other vertices unchanged. -/
def fix (p : V → Option Bool) (v : V) (b : Bool) : V → Option Bool :=
  Function.update p v (some b)

theorem fix_apply_self (p : V → Option Bool) (v : V) (b : Bool) : fix p v b v = some b := by
  simp [fix]

theorem fix_apply_of_ne (p : V → Option Bool) {u v : V} (h : u ≠ v) (b : Bool) :
    fix p v b u = p u := by
  simp [fix, Function.update_of_ne h]

variable [Fintype V]

/-- The total assignments that agree with `p` wherever `p` fixes a value. -/
def completions (p : V → Option Bool) : Finset (V → Bool) :=
  Fintype.piFinset (allowed p)

/-- The vertices that `p` leaves free. -/
def freeVertices (p : V → Option Bool) : Finset V :=
  univ.filter fun v => p v = none

theorem mem_completions {p : V → Option Bool} {x : V → Bool} :
    x ∈ completions p ↔ ∀ v d, p v = some d → x v = d := by
  simp only [completions, Fintype.mem_piFinset, mem_allowed]

/-- The completions of `p` form the event that every bit fixed by `p` takes its value. -/
theorem coe_completions (p : V → Option Bool) :
    (completions p : Set (V → Bool)) = {x | ∀ v d, p v = some d → x v = d} := by
  ext x
  simp [mem_completions]

theorem card_completions (p : V → Option Bool) :
    (completions p).card = 2 ^ (freeVertices p).card := by
  rw [completions, Fintype.card_piFinset]
  have h : ∀ v, (allowed p v).card = if p v = none then 2 else 1 := by
    intro v
    unfold allowed
    cases p v <;> simp
  simp only [h, prod_ite, prod_const, one_pow, mul_one, freeVertices]

theorem card_completions_pos (p : V → Option Bool) : 0 < (completions p).card := by
  rw [card_completions]
  positivity

theorem completions_fix {p : V → Option Bool} {v : V} (hv : p v = none) (b : Bool) :
    completions (fix p v b) = (completions p).filter fun x => x v = b := by
  ext x
  simp only [mem_filter, mem_completions]
  constructor
  · intro h
    refine ⟨fun u d hu => ?_, h v b (fix_apply_self p v b)⟩
    by_cases huv : u = v
    · subst huv
      simp [hv] at hu
    · exact h u d (by rwa [fix_apply_of_ne p huv])
  · rintro ⟨h, hb⟩ u d hu
    by_cases huv : u = v
    · subst huv
      rw [fix_apply_self] at hu
      cases hu
      exact hb
    · exact h u d (by rwa [fix_apply_of_ne p huv] at hu)

theorem freeVertices_fix (p : V → Option Bool) (v : V) (b : Bool) :
    freeVertices (fix p v b) = (freeVertices p).erase v := by
  ext u
  by_cases huv : u = v
  · subst huv
    simp [freeVertices, fix_apply_self]
  · simp [freeVertices, fix_apply_of_ne p huv, huv]

theorem two_mul_card_completions_fix {p : V → Option Bool} {v : V} (hv : p v = none)
    (b : Bool) : 2 * (completions (fix p v b)).card = (completions p).card := by
  have hmem : v ∈ freeVertices p := by simp [freeVertices, hv]
  rw [card_completions, card_completions, freeVertices_fix, card_erase_of_mem hmem,
    ← pow_succ', Nat.sub_add_cancel (card_pos.2 ⟨v, hmem⟩)]

/-- The assignment that a partial assignment determines, with `false` at free vertices. -/
def toAssignment (p : V → Option Bool) (v : V) : Bool :=
  (p v).getD false

theorem toAssignment_mem_completions (p : V → Option Bool) :
    toAssignment p ∈ completions p :=
  mem_completions.2 fun v d h => by simp [toAssignment, h]

section Average

variable [Field R]

/-- The average of `f` over the completions of `p`. Under a uniformly random assignment, this is
the conditional expectation of `f` given the bits that `p` fixes. -/
def condAvg (f : (V → Bool) → R) (p : V → Option Bool) : R :=
  (∑ x ∈ completions p, f x) / (completions p).card

theorem condAvg_sum {ι : Type*} (s : Finset ι) (f : ι → (V → Bool) → R) (p : V → Option Bool) :
    condAvg (fun x => ∑ i ∈ s, f i x) p = ∑ i ∈ s, condAvg (f i) p := by
  simp only [condAvg]
  rw [sum_comm, sum_div]

theorem condAvg_const_mul (c : R) (f : (V → Bool) → R) (p : V → Option Bool) :
    condAvg (fun x => c * f x) p = c * condAvg f p := by
  simp only [condAvg]
  rw [← mul_sum, mul_div_assoc]

/-- With no vertex fixed, the conditional average is the plain average over all `2 ^ |V|`
assignments. -/
theorem condAvg_none (f : (V → Bool) → R) :
    condAvg f (fun _ => none) = (∑ x, f x) / 2 ^ Fintype.card V := by
  have h : completions (fun _ : V => (none : Option Bool)) = univ := by
    simp only [completions]
    exact Fintype.piFinset_univ
  rw [condAvg, h, card_univ, Fintype.card_fun, Fintype.card_bool]
  push_cast
  rfl

variable [CharZero R]

/-- Fixing a free vertex both ways splits the completions in half, so the conditional average is
the mean of the two refined conditional averages. -/
theorem condAvg_split (f : (V → Bool) → R) {p : V → Option Bool} {v : V} (hv : p v = none) :
    condAvg f (fix p v false) + condAvg f (fix p v true) = 2 * condAvg f p := by
  have hsum : ∑ x ∈ completions p, f x =
      ∑ x ∈ completions (fix p v false), f x + ∑ x ∈ completions (fix p v true), f x := by
    rw [completions_fix hv, completions_fix hv, add_comm,
      ← sum_filter_add_sum_filter_not (completions p) (fun x => x v = true)]
    congr 1
  have h0 := two_mul_card_completions_fix hv false
  have h1 := two_mul_card_completions_fix hv true
  have hc0 : ((completions (fix p v false)).card : R) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_completions_pos _).ne'
  have hc1 : ((completions p).card : R) = 2 * (completions (fix p v true)).card := by
    exact_mod_cast h1.symm
  have hc2 : ((completions (fix p v false)).card : R) = (completions (fix p v true)).card := by
    exact_mod_cast Nat.eq_of_mul_eq_mul_left (by norm_num) (h0.trans h1.symm)
  unfold condAvg
  rw [hsum, hc1, ← hc2]
  field_simp

/-- If `f` takes the value `c` on every completion of `p`, its conditional average is `c`. -/
theorem condAvg_eq_of_forall (f : (V → Bool) → R) {p : V → Option Bool} {c : R}
    (h : ∀ x ∈ completions p, f x = c) : condAvg f p = c := by
  have hc : ((completions p).card : R) ≠ 0 := Nat.cast_ne_zero.2 (card_completions_pos p).ne'
  rw [condAvg, sum_congr rfl h, sum_const, nsmul_eq_mul]
  field_simp

/-- When `p` fixes every vertex, its conditional average is the value at the assignment it
determines. -/
theorem condAvg_of_isSome (f : (V → Bool) → R) {p : V → Option Bool}
    (hp : ∀ v, (p v).isSome) : condAvg f p = f (toAssignment p) := by
  refine condAvg_eq_of_forall f fun x hx => congrArg f (funext fun v => ?_)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hp v)
  rw [mem_completions.1 hx v d hd, toAssignment, hd, Option.getD_some]

end Average

end Conditional

/-! ### The method of conditional expectations for an abstract score -/

section Method

variable [DecidableEq V] [LinearOrder R] (score : (V → Option Bool) → R)

/-- A score is refinable when, at every free vertex, one of the two ways to fix it scores at
least as much. A conditional expectation is refinable because it is the mean of its two
refinements (`refinable_of_split`). -/
def Refinable : Prop :=
  ∀ p v, p v = none → score p ≤ max (score (fix p v false)) (score (fix p v true))

/-- One step at `v`: if `v` is free, fix it to the value with the larger score, preferring
`false` on a tie; if `v` is already fixed, do nothing. -/
def condStep (p : V → Option Bool) (v : V) : V → Option Bool :=
  match p v with
  | some _ => p
  | none => if score (fix p v false) < score (fix p v true) then fix p v true else fix p v false

/-- Apply `condStep` to the vertices of a list, in order. -/
def condRun : List V → (V → Option Bool) → V → Option Bool
  | [], p => p
  | v :: vs, p => condRun vs (condStep score p v)

/-- The scores of the successive partial assignments of `condRun`, from the first to the
last. -/
def condTrace : List V → (V → Option Bool) → List R
  | [], p => [score p]
  | v :: vs, p => score p :: condTrace vs (condStep score p v)

variable {score}

theorem score_le_condStep (h : Refinable score) (p : V → Option Bool) (v : V) :
    score p ≤ score (condStep score p v) := by
  unfold condStep
  cases hv : p v with
  | some _ => exact le_rfl
  | none =>
    have := h p v hv
    dsimp only
    split_ifs with hlt
    · rwa [max_eq_right hlt.le] at this
    · rwa [max_eq_left (not_lt.1 hlt)] at this

theorem score_le_condRun (h : Refinable score) (order : List V) (p : V → Option Bool) :
    score p ≤ score (condRun score order p) := by
  induction order generalizing p with
  | nil => exact le_rfl
  | cons v vs ih => exact (score_le_condStep h p v).trans (ih _)

theorem condStep_isSome_self (p : V → Option Bool) (v : V) : (condStep score p v v).isSome := by
  unfold condStep
  cases hv : p v with
  | some _ => simp [hv]
  | none => split_ifs <;> simp [fix]

theorem condStep_isSome {p : V → Option Bool} {u : V} (hu : (p u).isSome) (v : V) :
    (condStep score p v u).isSome := by
  by_cases huv : u = v
  · subst huv
    exact condStep_isSome_self p u
  · unfold condStep
    cases p v with
    | some _ => exact hu
    | none =>
      dsimp only
      split_ifs <;> rwa [fix_apply_of_ne p huv]

theorem condRun_isSome_of_isSome {p : V → Option Bool} {u : V} (hu : (p u).isSome)
    (order : List V) : (condRun score order p u).isSome := by
  induction order generalizing p with
  | nil => exact hu
  | cons v _ ih => exact ih (condStep_isSome hu v)

/-- A run fixes every vertex of its list. -/
theorem condRun_isSome_of_mem {order : List V} (p : V → Option Bool) {u : V} (hu : u ∈ order) :
    (condRun score order p u).isSome := by
  induction order generalizing p with
  | nil => exact absurd hu List.not_mem_nil
  | cons v vs ih =>
    by_cases huv : u = v
    · subst huv
      exact condRun_isSome_of_isSome (condStep_isSome_self p u) vs
    · exact ih _ ((List.mem_cons.1 hu).resolve_left huv)

/-- A run over a list containing every vertex fixes every vertex. -/
theorem condRun_isSome {order : List V} (horder : ∀ v, v ∈ order) (p : V → Option Bool)
    (u : V) : (condRun score order p u).isSome :=
  condRun_isSome_of_mem p (horder u)

theorem condTrace_length (order : List V) (p : V → Option Bool) :
    (condTrace score order p).length = order.length + 1 := by
  induction order generalizing p with
  | nil => rfl
  | cons v vs ih => simp [condTrace, ih]

theorem condTrace_head? (order : List V) (p : V → Option Bool) :
    (condTrace score order p).head? = some (score p) := by
  cases order <;> rfl

theorem condTrace_getLast? (order : List V) (p : V → Option Bool) :
    (condTrace score order p).getLast? = some (score (condRun score order p)) := by
  induction order generalizing p with
  | nil => rfl
  | cons v vs ih =>
    rw [condTrace, List.getLast?_cons, ih]
    rfl

/-- The trace of a refinable score never decreases. -/
theorem condTrace_isChain (h : Refinable score) (order : List V) (p : V → Option Bool) :
    (condTrace score order p).IsChain (· ≤ ·) := by
  induction order generalizing p with
  | nil => exact List.isChain_singleton _
  | cons v vs ih =>
    cases vs with
    | nil => exact List.isChain_pair.2 (score_le_condStep h p v)
    | cons y ys =>
      have hih := ih (condStep score p v)
      have hq : condTrace score (y :: ys) (condStep score p v) =
          score (condStep score p v) ::
            condTrace score ys (condStep score (condStep score p v) y) := rfl
      rw [show condTrace score (v :: y :: ys) p =
          score p :: score (condStep score p v) ::
            condTrace score ys (condStep score (condStep score p v) y) from rfl]
      rw [hq] at hih
      exact List.isChain_cons_cons.2 ⟨score_le_condStep h p v, hih⟩

end Method

/-! ### The closed form for the cut weight -/

section Closed

variable [Field R]

/-- Score two endpoints: return one if both are fixed to different bits, zero if they are fixed
to the same bit, and one half otherwise. For distinct endpoints under uniform completions, this
is the probability that their bits differ. The edges of a simple graph have distinct endpoints. -/
def pairScore (p : V → Option Bool) (a b : V) : R :=
  match p a, p b with
  | some c, some d => if c = d then 0 else 1
  | _, _ => 1 / 2

theorem pairScore_comm (p : V → Option Bool) (a b : V) : pairScore (R := R) p a b =
    pairScore p b a := by
  unfold pairScore
  cases p a <;> cases p b <;> try rfl
  rename_i c d
  by_cases hcd : c = d
  · simp [hcd]
  · simp [hcd, Ne.symm hcd]

/-- `pairScore` on unordered pairs. -/
def edgeScore (p : V → Option Bool) : Sym2 V → R :=
  Sym2.lift ⟨pairScore p, pairScore_comm p⟩

@[simp]
theorem edgeScore_mk (p : V → Option Bool) (a b : V) :
    edgeScore (R := R) p s(a, b) = pairScore p a b := rfl

private lemma ite_false_add_ite_true (d : Bool) :
    ((if false = d then 0 else 1) + (if true = d then 0 else 1) : R) = 1 := by
  cases d <;> simp

private lemma ite_add_ite_false_true (c : Bool) :
    ((if c = false then 0 else 1) + (if c = true then 0 else 1) : R) = 1 := by
  cases c <;> simp

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → R)

/-- The conditional expected cut weight given `p`, in closed form: the weight of each edge
times its `edgeScore`. -/
def cutScore (p : V → Option Bool) : R :=
  ∑ e ∈ G.edgeFinset, w e * edgeScore p e

/-- With no vertex fixed, every edge scores one half. -/
theorem cutScore_none : cutScore G w (fun _ => none) = totalWeight G w / 2 := by
  rw [cutScore, totalWeight, sum_div]
  refine sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b => simp [pairScore, div_eq_mul_inv]

variable [CharZero R]

section Decidable

variable [DecidableEq V]

/-- The indicator that `x` separates `a` and `b`. -/
private def cutInd (a b : V) (x : V → Bool) : R :=
  if x a = x b then 0 else 1

private lemma condAvg_cutInd_fixed {p : V → Option Bool} {a b : V} {c d : Bool}
    (ha : p a = some c) (hb : p b = some d) :
    condAvg (cutInd (R := R) a b) p = if c = d then 0 else 1 :=
  condAvg_eq_of_forall _ fun x hx => by
    rw [cutInd, mem_completions.1 hx a c ha, mem_completions.1 hx b d hb]

private lemma condAvg_cutInd_fixed_free {p : V → Option Bool} {a b : V} (hab : a ≠ b) {c : Bool}
    (ha : p a = some c) (hb : p b = none) : condAvg (cutInd (R := R) a b) p = 1 / 2 := by
  have h := condAvg_split (cutInd (R := R) a b) hb
  have hfa : ∀ d, fix p b d a = some c := fun d => by rwa [fix_apply_of_ne p hab]
  rw [condAvg_cutInd_fixed (hfa false) (fix_apply_self p b false),
    condAvg_cutInd_fixed (hfa true) (fix_apply_self p b true), ite_add_ite_false_true] at h
  linear_combination (-1 / 2 : R) * h

private lemma condAvg_cutInd_free {p : V → Option Bool} {a b : V} (hab : a ≠ b)
    (ha : p a = none) : condAvg (cutInd (R := R) a b) p = 1 / 2 := by
  have h := condAvg_split (cutInd (R := R) a b) ha
  have hfb : ∀ c, fix p a c b = p b := fun c => fix_apply_of_ne p (Ne.symm hab) c
  cases hb : p b with
  | none =>
    rw [condAvg_cutInd_fixed_free hab (fix_apply_self p a false) ((hfb false).trans hb),
      condAvg_cutInd_fixed_free hab (fix_apply_self p a true) ((hfb true).trans hb)] at h
    linear_combination (-1 / 2 : R) * h
  | some d =>
    rw [condAvg_cutInd_fixed (fix_apply_self p a false) ((hfb false).trans hb),
      condAvg_cutInd_fixed (fix_apply_self p a true) ((hfb true).trans hb),
      ite_false_add_ite_true] at h
    linear_combination (-1 / 2 : R) * h

private lemma condAvg_cutInd {p : V → Option Bool} {a b : V} (hab : a ≠ b) :
    condAvg (cutInd (R := R) a b) p = pairScore p a b := by
  cases ha : p a with
  | none =>
    rw [condAvg_cutInd_free hab ha]
    simp [pairScore, ha]
  | some c =>
    cases hb : p b with
    | none =>
      rw [condAvg_cutInd_fixed_free hab ha hb]
      simp [pairScore, ha, hb]
    | some d =>
      rw [condAvg_cutInd_fixed ha hb]
      simp [pairScore, ha, hb]

/-- The closed form of the conditional expected cut weight: only the endpoints of each edge
enter, through linearity of the average; no independence between edges is used. -/
theorem cutScore_eq_condAvg (p : V → Option Bool) :
    cutScore G w p = condAvg (cutWeight G w) p := by
  rw [show cutWeight G w = fun x => ∑ e ∈ G.edgeFinset, if cutsEdge x e then w e else 0 from rfl,
    condAvg_sum, cutScore]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b :=
      G.ne_of_adj ((SimpleGraph.mem_edgeSet G).1 (SimpleGraph.mem_edgeFinset.1 he))
    have hfun : (fun x : V → Bool => if cutsEdge x s(a, b) then w s(a, b) else 0) =
        fun x => w s(a, b) * cutInd a b x := by
      funext x
      by_cases h : x a = x b <;> simp [cutInd, h]
    rw [hfun, condAvg_const_mul, condAvg_cutInd hab, edgeScore_mk]

/-- The average cut weight over all `2 ^ |V|` assignments is half the total weight. -/
theorem avg_cutWeight :
    (∑ x, cutWeight G w x) / 2 ^ Fintype.card V = totalWeight G w / 2 := by
  rw [← condAvg_none, ← cutScore_eq_condAvg, cutScore_none]

/-- Summed over all assignments, the cut weight is `2 ^ |V| * (∑ w) / 2`. -/
theorem sum_cutWeight :
    ∑ x, cutWeight G w x = 2 ^ Fintype.card V * totalWeight G w / 2 := by
  have h := avg_cutWeight G w
  have h2 : (2 : R) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_eq_iff h2] at h
  rw [h]
  ring

end Decidable

theorem cutScore_of_isSome {p : V → Option Bool} (hp : ∀ v, (p v).isSome) :
    cutScore G w p = cutWeight G w (toAssignment p) := by
  classical
  rw [cutScore_eq_condAvg, condAvg_of_isSome _ hp]

end Closed

/-! ### The greedy reading of a step -/

section Greedy

variable [Field R] [DecidableEq V]

/-- The sign that a fixed neighbor contributes to the gain of putting a vertex on `true`
rather than `false`: `1` for a neighbor on `false`, `-1` for one on `true`, `0` if free. -/
private def fixSignal (p : V → Option Bool) (u : V) : R :=
  match p u with
  | some false => 1
  | some true => -1
  | none => 0

private lemma pairScore_fix_sub_of_ne (p : V → Option Bool) {v a b : V} (ha : a ≠ v)
    (hb : b ≠ v) :
    pairScore (R := R) (fix p v true) a b - pairScore (fix p v false) a b = 0 := by
  unfold pairScore
  rw [fix_apply_of_ne p ha true, fix_apply_of_ne p ha false, fix_apply_of_ne p hb true,
    fix_apply_of_ne p hb false, sub_self]

private lemma pairScore_fix_sub_self (p : V → Option Bool) {v u : V} (hu : u ≠ v) :
    pairScore (R := R) (fix p v true) v u - pairScore (fix p v false) v u = fixSignal p u := by
  unfold pairScore fixSignal
  rw [fix_apply_self p v true, fix_apply_self p v false, fix_apply_of_ne p hu true,
    fix_apply_of_ne p hu false]
  cases p u with
  | none => simp
  | some d => cases d <;> simp

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → R)

/-- The weight of the edges from `v` to its neighbors that `p` fixes to `b`. Putting `v` on the
side `!b` cuts exactly these edges among the edges from `v` to fixed neighbors. -/
def fixedNeighborWeight (p : V → Option Bool) (v : V) (b : Bool) : R :=
  ∑ u ∈ G.neighborFinset v with p u = some b, w s(v, u)

/-- Fixing `v` to `true` rather than `false` changes the conditional expected cut weight by the
weight to the neighbors fixed to `false` minus the weight to those fixed to `true`: edges to free
neighbors count one half either way, and edges away from `v` do not change. -/
theorem cutScore_fix_true_sub_false (p : V → Option Bool) (v : V) :
    cutScore G w (fix p v true) - cutScore G w (fix p v false) =
      fixedNeighborWeight G w p v false - fixedNeighborWeight G w p v true := by
  have h1 : cutScore G w (fix p v true) - cutScore G w (fix p v false) =
      ∑ e ∈ G.edgeFinset, w e * (edgeScore (fix p v true) e - edgeScore (fix p v false) e) := by
    rw [cutScore, cutScore, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  have himg : ((G.neighborFinset v).image fun u => s(v, u)) ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := mem_image.1 he
    exact SimpleGraph.mem_edgeFinset.2 ((G.mem_neighborFinset v u).1 hu)
  have hzero : ∀ e ∈ G.edgeFinset, e ∉ (G.neighborFinset v).image (fun u => s(v, u)) →
      w e * (edgeScore (R := R) (fix p v true) e - edgeScore (fix p v false) e) = 0 := by
    intro e he hnot
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.1 he
      by_cases ha : a = v
      · subst ha
        exact absurd (mem_image.2 ⟨b, (G.mem_neighborFinset _ _).2 hab, rfl⟩) hnot
      · by_cases hb : b = v
        · subst hb
          exact absurd (mem_image.2 ⟨a, (G.mem_neighborFinset _ _).2 hab.symm, Sym2.eq_swap⟩)
            hnot
        · rw [edgeScore_mk, edgeScore_mk, pairScore_fix_sub_of_ne p ha hb, mul_zero]
  have hinj : Set.InjOn (fun u => s(v, u)) (G.neighborFinset v : Set V) :=
    fun _ _ _ _ h => Sym2.congr_right.1 h
  rw [h1, ← sum_subset himg hzero, sum_image hinj, fixedNeighborWeight, fixedNeighborWeight,
    sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun u hu => ?_
  have hne : u ≠ v := (G.ne_of_adj ((G.mem_neighborFinset v u).1 hu)).symm
  rw [edgeScore_mk, edgeScore_mk, pairScore_fix_sub_self p hne]
  unfold fixSignal
  cases p u with
  | none => simp
  | some d => cases d <;> simp

end Greedy

/-! ### The deterministic algorithm and its certificate -/

section Algorithm

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A score that is the mean of its two refinements at every free vertex is refinable. -/
theorem refinable_of_split [DecidableEq V] {score : (V → Option Bool) → R}
    (h : ∀ p v, p v = none → score (fix p v false) + score (fix p v true) = 2 * score p) :
    Refinable score := fun p v hv => by
  have := h p v hv
  rcases le_total (score (fix p v false)) (score (fix p v true)) with hle | hle
  · rw [max_eq_right hle]
    linarith
  · rw [max_eq_left hle]
    linarith

variable [Fintype V] [DecidableEq V]

theorem refinable_condAvg (f : (V → Bool) → R) : Refinable (condAvg f) :=
  refinable_of_split fun _ _ hv => condAvg_split f hv

/-- The method of conditional expectations for any `f`: a run over a list containing every vertex
ends at an assignment whose value is at least the starting conditional average. -/
theorem condAvg_le_condRun (f : (V → Bool) → R) {order : List V} (horder : ∀ v, v ∈ order)
    (p : V → Option Bool) : condAvg f p ≤ f (toAssignment (condRun (condAvg f) order p)) := by
  rw [← condAvg_of_isSome f (condRun_isSome horder p)]
  exact score_le_condRun (refinable_condAvg f) order p

/-- Finite support: some completion is at least the conditional average. -/
theorem exists_le_condAvg (f : (V → Bool) → R) (p : V → Option Bool) :
    ∃ x ∈ completions p, condAvg f p ≤ f x := by
  refine exists_le_of_sum_le ⟨_, toAssignment_mem_completions p⟩ (le_of_eq ?_)
  have hc : ((completions p).card : R) ≠ 0 := Nat.cast_ne_zero.2 (card_completions_pos p).ne'
  rw [sum_const, nsmul_eq_mul, condAvg]
  field_simp

variable (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → R)

theorem refinable_cutScore : Refinable (cutScore G w) := by
  have h : cutScore G w = condAvg (cutWeight G w) := funext (cutScore_eq_condAvg G w)
  rw [h]
  exact refinable_condAvg _

/-- The step at a free vertex `v` is the weighted generalization of Williamson and Shmoys,
Exercise 5.2. It puts `v` on `true` exactly when the neighbors fixed to `false` weigh strictly
more than those fixed to `true`; otherwise, including ties, it puts `v` on `false`. -/
theorem condStep_cutScore {p : V → Option Bool} {v : V} (hv : p v = none) :
    condStep (cutScore G w) p v =
      if fixedNeighborWeight G w p v true < fixedNeighborWeight G w p v false then fix p v true
      else fix p v false := by
  have h := cutScore_fix_true_sub_false G w p v
  have hiff : cutScore G w (fix p v false) < cutScore G w (fix p v true) ↔
      fixedNeighborWeight G w p v true < fixedNeighborWeight G w p v false := by
    constructor <;> intro hlt <;> linarith
  unfold condStep
  rw [hv]
  simp only [hiff]

/-- The unit-weight rule of Williamson and Shmoys, Exercise 5.2: a free vertex goes to `true`
when strictly more fixed neighbors are on `false` than on `true`, and to `false` otherwise. -/
theorem condStep_cutScore_one {p : V → Option Bool} {v : V} (hv : p v = none) :
    condStep (cutScore G fun _ => (1 : R)) p v =
      if ((G.neighborFinset v).filter fun u => p u = some true).card <
          ((G.neighborFinset v).filter fun u => p u = some false).card then fix p v true
      else fix p v false := by
  rw [condStep_cutScore G _ hv]
  simp only [fixedNeighborWeight, sum_const, nsmul_eq_mul, mul_one, Nat.cast_lt]

/-- For nonnegative weights, the optimum is at most twice the average cut weight. -/
theorem maxCutWeight_le_two_mul_avg (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    maxCutWeight G w ≤ 2 * ((∑ x, cutWeight G w x) / 2 ^ Fintype.card V) := by
  rw [avg_cutWeight]
  linarith [maxCutWeight_le_totalWeight hw]

/-- The output of the derandomized algorithm: an assignment and a trace of scores. For the output
of `conditionalCut`, the trace is the conditional expected cut weight before the first step and
after each step (`conditionalCut_trace_head?`, `conditionalCut_trace_isChain`,
`conditionalCut_trace_getLast?`). A certificate built by hand may carry any list. -/
structure CutCertificate (V R : Type*) where
  /-- The side of each vertex. -/
  assignment : V → Bool
  /-- A list of scores; for the output of `conditionalCut`, its conditional expected cut weights.
  `CutCertificate.check` does not read it. -/
  trace : List R

/-- The method of conditional expectations for weighted MAX-CUT: fix the vertices of `order` in
turn, each to the side with the larger conditional expected cut weight (`cutScore`). -/
def conditionalCut (order : List V) : CutCertificate V R where
  assignment := toAssignment (condRun (cutScore G w) order fun _ => none)
  trace := condTrace (cutScore G w) order fun _ => none

/-- Accept a certificate when its assignment cuts at least half the total weight. The check
recomputes the cut weight of the assignment and ignores the trace, so it validates the assignment
only: a certificate with a forged trace and a good assignment passes. The statements about the
trace hold for the output of `conditionalCut`, not for every certificate. -/
def CutCertificate.check (c : CutCertificate V R) : Bool :=
  decide (totalWeight G w ≤ 2 * cutWeight G w c.assignment)

variable {G w}

omit [IsStrictOrderedRing R] in
theorem conditionalCut_trace_length (order : List V) :
    (conditionalCut G w order).trace.length = order.length + 1 :=
  condTrace_length _ _

omit [IsStrictOrderedRing R] in
theorem conditionalCut_trace_head? (order : List V) :
    (conditionalCut G w order).trace.head? = some (totalWeight G w / 2) := by
  rw [conditionalCut, condTrace_head?, cutScore_none]

theorem conditionalCut_trace_isChain (order : List V) :
    (conditionalCut G w order).trace.IsChain (· ≤ ·) :=
  condTrace_isChain (refinable_cutScore G w) _ _

theorem conditionalCut_trace_getLast? {order : List V} (horder : ∀ v, v ∈ order) :
    (conditionalCut G w order).trace.getLast? =
      some (cutWeight G w (conditionalCut G w order).assignment) := by
  rw [conditionalCut, condTrace_getLast?, cutScore_of_isSome G w (condRun_isSome horder _)]

/-- If the order lists every vertex, the returned assignment cuts at least half the total
edge weight. -/
theorem totalWeight_le_two_mul_conditionalCut {order : List V} (horder : ∀ v, v ∈ order) :
    totalWeight G w ≤ 2 * cutWeight G w (conditionalCut G w order).assignment := by
  have h := score_le_condRun (refinable_cutScore G w) order fun _ => none
  rw [cutScore_none, cutScore_of_isSome G w (condRun_isSome horder _)] at h
  simp only [conditionalCut]
  linarith

/-- If the order lists every vertex, the returned cut weighs at least the average over all
assignments. -/
theorem avg_cutWeight_le_conditionalCut {order : List V} (horder : ∀ v, v ∈ order) :
    (∑ x, cutWeight G w x) / 2 ^ Fintype.card V ≤
      cutWeight G w (conditionalCut G w order).assignment := by
  have h := totalWeight_le_two_mul_conditionalCut (G := G) (w := w) horder
  rw [avg_cutWeight]
  linarith

/-- If the order lists every vertex and the edge weights are nonnegative, the returned cut
weighs at least half as much as an optimal cut. -/
theorem maxCutWeight_le_two_mul_conditionalCut (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    {order : List V} (horder : ∀ v, v ∈ order) :
    maxCutWeight G w ≤ 2 * cutWeight G w (conditionalCut G w order).assignment :=
  (maxCutWeight_le_totalWeight hw).trans (totalWeight_le_two_mul_conditionalCut horder)

theorem check_conditionalCut {order : List V} (horder : ∀ v, v ∈ order) :
    (conditionalCut G w order).check G w = true :=
  decide_eq_true (totalWeight_le_two_mul_conditionalCut horder)

/-- Any certificate that passes the check cuts at least `OPT / 2`, for nonnegative weights. -/
theorem maxCutWeight_le_two_mul_of_check (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    {c : CutCertificate V R} (hc : c.check G w = true) :
    maxCutWeight G w ≤ 2 * cutWeight G w c.assignment :=
  (maxCutWeight_le_totalWeight hw).trans (of_decide_eq_true hc)

end Algorithm

end Cslib.Algorithms.Lean.MaxCut
