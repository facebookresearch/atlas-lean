/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-!
# Path-job allocation and two directional marginal values

A finite list fixes an order of jobs; the chosen positions may not be consecutive. Reports
are numerical weights, and execution gives the reported weight in the welfare objective.
Distinguish a single consistently chosen optimal schedule from assigning each adjacent pair
independently by comparison of two link bids. Ties can make their outcomes different.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3, p. 285 (two directional bids, asymmetric link comparisons and incentive questions), and (15.1)–(15.2), p. 269 (win/lose pivot). The tie example, coherent optimal schedule and conditional-optimum identities are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PathJobs

/-- **Feasible path schedules with a boundary condition.**
A Boolean mask on a list of job reports selects an independent set of positions: its length
matches the list, and each adjacent pair contains a skipped job. An extra occupied position
just before the list, when specified, additionally forbids selecting its first position.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3, p. 285 (adjacent jobs conflict). The oriented Boolean masks are defined here and their boundary-conditioned optimization is proved here. -/
def Feasible (b : List ℝ) (blocked : Bool) (m : List Bool) : Prop :=
  m.length = b.length ∧ (blocked :: m).IsChain (fun a d => a = false ∨ d = false)

/-- **Reported welfare of a path schedule.**
For a feasible mask the welfare is the sum of reports at selected positions. Empty paths have
zero welfare. Only equally long masks and report lists occur in the optimization.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.3.1, p. 269, and Exercise 15.3(a), p. 285 (welfare of compatible jobs). This list-based objective and its optima are proved here. -/
def worth (b : List ℝ) (m : List Bool) : ℝ :=
  (List.zipWith (fun (x : ℝ) (t : Bool) => if t then x else 0) b m).sum

/-- **Directional path bid.**
List the jobs on one side from nearest to farthest. Starting at the far end with incoming
zero, each step returns the positive part of its report minus the incoming bid. On
nonnegative reports the far endpoint therefore bids its report. The empty side bids zero.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3, p. 285 (left-to-right and right-to-left recurrences). The common oriented-list formula, empty boundary and optimum interpretation are proved here. -/
noncomputable def message : List ℝ → ℝ
  | [] => 0
  | x :: b => max (x - message b) 0

private noncomputable def total : List ℝ → ℝ
  | [] => 0
  | x :: b => total b + message (x :: b)

private noncomputable def cap (p : Bool) (b : List ℝ) := if p then total b.tail else total b

private lemma marginal (b : List ℝ) : cap false b = cap true b + message b := by
  cases b <;> simp [cap, total, message]

private lemma msg_nonneg (b : List ℝ) : 0 ≤ message b := by cases b <;> simp [message]

/-- **A coherent welfare-maximizing selection rule.**
Traverse the path from the front. Skip a job if its predecessor was selected; otherwise take
it exactly when its bid strictly exceeds the marginal value at the head of the remaining
suffix. This chooses one continuation when the two welfare options tie; the same decision is
used for both incident links of a job. It is not the independent per-link comparison rule.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3(a), p. 285 (path welfare question). This consistent backtracking rule, including the decision to skip on a tie, is introduced and proved optimal here. -/
noncomputable def select : Bool → List ℝ → List Bool
  | _, [] => []
  | p, x :: b => let t := decide (p = false ∧ message b < x); t :: select t b

private lemma feasible_cons (p t : Bool) (x : ℝ) (b : List ℝ) (m : List Bool) :
    Feasible (x :: b) p (t :: m) ↔ (p = false ∨ t = false) ∧ Feasible b t m := by
  simp only [Feasible, List.length_cons, Nat.succ.injEq, List.isChain_cons_cons]; tauto

private lemma cons_worth (x : ℝ) (b : List ℝ) (t : Bool) (m : List Bool) :
    worth (x :: b) (t :: m) = (if t then x else 0) + worth b m := rfl

private lemma cert (b : List ℝ) (p : Bool) : Feasible b p (select p b) ∧
    worth b (select p b) = cap p b ∧ ∀ m, Feasible b p m → worth b m ≤ cap p b := by
  induction b generalizing p with
  | nil =>
    refine ⟨by simp [Feasible, select], by cases p <;> rfl, ?_⟩
    intro m hm; have eq := hm.1; simp at eq; subst m; cases p <;> rfl
  | cons x b ih =>
    have marg := marginal b
    have opt : cap false (x :: b) = max (cap false b) (x + cap true b) := by
      change total b + max (x - message b) 0 = max (total b) (x + total b.tail)
      change total b = total b.tail + message b at marg; grind
    have blocked : cap true (x :: b) = cap false b := rfl
    constructor
    · simp only [select, feasible_cons]; refine ⟨?_, (ih _).1⟩; cases p <;> simp
    constructor
    · cases p
      · by_cases h : message b < x <;>
          simp [select, h, cons_worth, opt, (ih _).2.1] <;> grind
      · simp [select, cons_worth, blocked, (ih _).2.1]
    · intro m hm; cases m with
      | nil => simp [Feasible] at hm
      | cons t m =>
        obtain ⟨legal, sub⟩ := (feasible_cons ..).mp hm
        have le := (ih _).2.2 _ sub
        cases p <;> cases t <;> simp_all only [cons_worth, Bool.false_eq_true, ite_false,
          zero_add, ite_true, Bool.true_eq_false, or_self] <;> grind

/-- **The backtracked schedule attains the maximum over all path independent sets.**
For any finite list of real reports and either boundary condition, the selected mask is
feasible and has at least the welfare of every feasible mask. Allowing the first job when it
would otherwise be blocked increases the optimum by exactly the incoming directional bid.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3(a), p. 285 (welfare maximization question). The result here is proved for the consistent backtracking selector and the finite-mask optima, with real reports and either boundary. -/
theorem optimal_schedule (b : List ℝ) : (∀ p, Feasible b p (select p b) ∧
    ∀ m, Feasible b p m → worth b m ≤ worth b (select p b)) ∧
    worth b (select false b) - worth b (select true b) = message b := by
  refine ⟨fun p => ⟨(cert b p).1, fun m hm => (cert b p).2.1 ▸ (cert b p).2.2 m hm⟩, ?_⟩
  rw [(cert b false).2.1, (cert b true).2.1, marginal]; ring

/-- **Cutting a path at a designated job.**
Write the jobs on each side in order outwards from the designated job. For masks matching
the two lengths, the full mask with center bit $t$ is independent precisely when both side
masks are feasible with boundary $t$. Thus the two half-path maximizations below range over
actual independent selections of the entire path, with no compatibility constraint omitted.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3(a), p. 285 (path independence). The two-sided decomposition with a prescribed central bit is proved here. -/
theorem cut_feasible (L R : List ℝ) (x : ℝ) (a b : List Bool) (t : Bool)
    (ha : a.length = L.length) (hb : b.length = R.length) :
    Feasible (L.reverse ++ x :: R) false (a.reverse ++ t :: b) ↔
      Feasible L t a ∧ Feasible R t b := by
  have free (m : List Bool) : (false :: m).IsChain (fun a d => a = false ∨ d = false) ↔
      m.IsChain (fun a d => a = false ∨ d = false) := by rw [List.isChain_cons]; simp
  have rev : (a.reverse ++ [t]).IsChain (fun x y => x = false ∨ y = false) ↔
      (t :: a).IsChain (fun x y => x = false ∨ y = false) := by
    rw [← List.reverse_cons, List.isChain_reverse]; simp only [or_comm]
  simp [Feasible, ha, hb, free, List.isChain_split, rev]

/-- **The path VCG price equals the sum of the two incoming marginal bids.**
Fix both lists of rival reports, written outwards from a designated job. When that job is
included, both neighbors are blocked; without it, both sides are free. The greatest rival
welfare under each constraint is attained over all independent masks, and the difference
between the two optima is the sum of the directional messages. Adding the job's report $x$
makes inclusion strictly optimal iff $x$ exceeds this sum, and equality ties the two choices.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3, p. 285 (sum of incoming bids), and (15.1)–(15.2), p. 269 (pivot). The constrained attainable maxima, their exact difference and strict/equal cases are proved here. -/
theorem pivot_certificate (L R : List ℝ) (x : ℝ) :
    let M := fun t => worth L (select t L) + worth R (select t R)
    (∀ t, IsGreatest {z : ℝ | ∃ a b, Feasible L t a ∧ Feasible R t b ∧
      z = worth L a + worth R b} (M t)) ∧
    M false - M true = message L + message R ∧
    (M false < x + M true ↔ message L + message R < x) ∧
    (M false = x + M true ↔ message L + message R = x) := by
  let M := fun t => worth L (select t L) + worth R (select t R)
  have P := optimal_schedule L; have Q := optimal_schedule R
  refine ⟨fun t => ⟨⟨_, _, (P.1 t).1, (Q.1 t).1, rfl⟩, ?_⟩, ?_⟩
  · rintro z ⟨a, b, ha, hb, rfl⟩; exact add_le_add ((P.1 _).2 a ha) ((Q.1 _).2 b hb)
  · dsimp only; refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (try intro h) <;> linarith [P.2, Q.2]

private lemma cut_worth (L R : List ℝ) (x : ℝ) (a b : List Bool) (t : Bool)
    (ha : a.length = L.length) :
    worth (L.reverse ++ x :: R) (a.reverse ++ t :: b) =
      (if t then x else 0) + (worth L a + worth R b) := by
  unfold worth; rw [List.zipWith_append (by simpa using ha.symm), ← List.reverse_zipWith ha.symm,
    List.sum_append, List.sum_reverse]
  change worth L a + ((if t then x else 0) + worth R b) =
    (if t then x else 0) + (worth L a + worth R b); ring

private noncomputable def takes (L R : List ℝ) (x : ℝ) : Bool :=
  (select false (L.reverse ++ x :: R))[L.length]?.getD false

private lemma decomp (L R : List ℝ) (x : ℝ) : ∃ a b : List Bool,
    a.length = L.length ∧ b.length = R.length ∧
    select false (L.reverse ++ x :: R) = a.reverse ++ takes L R x :: b := by
  let m := select false (L.reverse ++ x :: R)
  have len : m.length = L.length + (R.length + 1) := by
    simpa [m] using (cert (L.reverse ++ x :: R) false).1.1
  let a := (m.take L.length).reverse
  obtain ⟨t, b, eq⟩ := List.exists_cons_of_length_pos (l := m.drop L.length) (by simp [len])
  have ha : a.length = L.length := by simp [a, len]
  have hb := congrArg List.length eq; simp [len] at hb
  have split : m = a.reverse ++ t :: b := by simp [a, ← eq]
  have head : takes L R x = t := by
    change m[L.length]?.getD false = t; rw [split]
    rw [List.getElem?_append_right (by simp [ha])]; simp [ha]
  exact ⟨a, b, ha, by omega, head ▸ split⟩

private lemma best_bit (L R : List ℝ) (x : ℝ) :
    let M := fun t => worth L (select t L) + worth R (select t R)
    let t := takes L R x
    ∀ u : Bool, (if u then x else 0) + M u ≤ (if t then x else 0) + M t := by
  intro M t u
  obtain ⟨a, b, ha, hb, eq⟩ := decomp L R x
  have valid := (optimal_schedule (L.reverse ++ x :: R)).1 false
  have actual := valid.1; rw [eq] at actual
  obtain ⟨hl, hr⟩ := (cut_feasible L R x a b t ha hb).mp actual
  have own := add_le_add (((optimal_schedule L).1 t).2 a hl) (((optimal_schedule R).1 t).2 b hr)
  have sl := ((optimal_schedule L).1 u).1; have sr := ((optimal_schedule R).1 u).1
  have rival := valid.2 _ ((cut_feasible L R x _ _ u sl.1 sr.1).mpr ⟨sl, sr⟩)
  rw [eq, cut_worth _ _ _ _ _ _ ha, cut_worth _ _ _ _ _ _ sl.1] at rival
  exact rival.trans (add_le_add_right own _)

/-- **Pivot implementation by a coherent optimal mask.**
Fix a designated job of value $v$ on a finite path and both outward lists of rival reports.
Run the backtracking selector anew for each possible central report. Charge a selected job
the sum of the two incoming bids and charge a skipped job zero. Truthful utility is exactly
$\max(0,v-p)$ at this price $p$, and no unilateral numerical report gives more. At a tie
either efficient decision gives the same zero utility. The conclusion includes end jobs.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, (15.2), p. 269, and Exercise 15.3(a)–(b), p. 285. Truthfulness and the utility identity for the coherent backtracking allocation, not an identification of all its tie choices with local link awards, are proved here. -/
theorem optimal_incentives (L R : List ℝ) (v : ℝ) : let p := message L + message R
    let win := fun x => (select false (L.reverse ++ x :: R))[L.length]?.getD false
    let U := fun x => if win x then v - p else 0
    U v = max 0 (v - p) ∧ ∀ x : ℝ, U x ≤ U v := by
  intro p win U
  have h := best_bit L R v
  have gap := (pivot_certificate L R v).2.1
  have truth : U v = max 0 (v - p) := by
    cases e : takes L R v with
    | false => have le := h true; simp [e] at le; have z : v ≤ p := by dsimp [p]; linarith
               change (if takes L R v then v - p else 0) = _; simp [e, sub_nonpos.mpr z]
    | true => have le := h false; simp [e] at le; have z : p ≤ v := by dsimp [p]; linarith
              change (if takes L R v then v - p else 0) = _; simp [e, sub_nonneg.mpr z]
  refine ⟨truth, fun x => ?_⟩; rw [truth]; dsimp only [U]; split_ifs
  · exact le_max_right ..
  · exact le_max_left ..

/-- **Independent local link awards with the printed strict and weak comparisons.**
Read a path's numerical reports from left to right, with an initially empty left side. A job
needs every existing incident link; it must strictly outbid the incoming left bid, and need
only match the incoming right bid. There is no comparison on a missing link. Each outgoing
bid is its report less the other incoming bid, truncated at zero. The accumulated left list
is in reverse order, nearest job first. The output marks jobs receiving all required links.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3, p. 285 (directional bids and asymmetric awards). The explicit missing-link convention and the behavior on equal bids are checked and proved here. -/
noncomputable def linkMask (left : List ℝ) : List ℝ → List Bool
  | [] => []
  | x :: r => decide ((left = [] ∨ message left < message (x :: r)) ∧
      (r = [] ∨ message r ≤ message (x :: left))) :: linkMask (x :: left) r

/-- **Four unit reports separate independent link awards from a welfare-maximizing allocation.**
On four consecutive unit jobs the left-priority rule on each link gives only the first job
all of its required links (one link at that endpoint). The resulting welfare is one, while
a feasible schedule earns two and no schedule earns more. For the first bidder the incoming
price is one, but maximal rival welfare without that bidder is two and realized rival welfare
in the independent-link outcome is zero. A local bid sum need not be the realized externality
of this inefficient allocation.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3, p. 285 (given comparisons and welfare question). The tied profile, optimum and discrepancy in realized externality are proved here. -/
theorem four_unit_jobs : let b : List ℝ := [1, 1, 1, 1]
    linkMask [] b = [true, false, false, false] ∧ worth b (linkMask [] b) = 1 ∧
    Feasible b false [true, false, true, false] ∧ worth b [true, false, true, false] = 2 ∧
    (∀ m, Feasible b false m → worth b m ≤ 2) ∧ message [1, 1, 1] = 1 ∧
    worth [1, 1, 1] (select false [1, 1, 1]) = 2 ∧ worth [1, 1, 1] [false, false, false] = 0 := by
  intro b
  have upper := ((optimal_schedule b).1 false).2
  norm_num [b, select, message, worth] at upper
  refine ⟨?_, ?_, ?_, ?_, upper, ?_, ?_, ?_⟩ <;>
    norm_num [b, linkMask, message, worth, Feasible, select, List.isChain_cons_cons]

/-- **Feasibility of link awards and an arbitrarily large welfare gap on ties.**
The independently awarded links always give a feasible path mask. On a path of $2(k+1)$ jobs
with all reports equal to one, only the leftmost job runs; the optimal welfare is $k+1$.
Thus the strict/weak choices can lose an arbitrarily large factor even with identical
positive reports. Feasibility itself is not the problem.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3(a), p. 285 (link award and optimality question). The general feasibility proof and the unbounded even-unit-path counterexamples are proved here. -/
theorem tied_path_gap : (∀ b : List ℝ, Feasible b false (linkMask [] b)) ∧ ∀ k : ℕ,
    let b := List.replicate (2 * (k + 1)) (1 : ℝ)
    linkMask [] b = true :: List.replicate (2 * k + 1) false ∧ worth b (linkMask [] b) = 1 ∧
      IsGreatest {v : ℝ | ∃ m, Feasible b false m ∧ worth b m = v} (k + 1 : ℝ) := by
  have len (b L : List ℝ) : (linkMask L b).length = b.length := by
    induction b generalizing L with | nil => rfl | cons x r ih => simp [linkMask, ih]
  have ok (b L : List ℝ) : (linkMask L b).IsChain (fun x y => x = false ∨ y = false) := by
    induction b generalizing L with
    | nil => simp [linkMask]
    | cons x b ih =>
      cases b with
      | nil => simp [linkMask]
      | cons y r =>
        have tail := ih (x :: L); rw [linkMask, linkMask, List.isChain_cons_cons]
        refine ⟨?_, tail⟩; by_cases h : message (y :: r) ≤ message (x :: L) <;> simp [h]
  refine ⟨fun b => ⟨len _ _, by simp [List.isChain_cons, ok]⟩, ?_⟩
  let B := fun k : ℕ => List.replicate (2 * k) (1 : ℝ)
  have pair (k) : B (k + 1) = 1 :: 1 :: B k := by simp [B, Nat.mul_add, List.replicate_succ]
  have msg (k) : message (B k) = 0 := by
    induction k with | zero => rfl | succ k ih => rw [pair]; norm_num [message, ih]
  have val (k) : total (B k) = k := by
    induction k with
    | zero => simp [B, total]
    | succ k ih => rw [pair]; norm_num [total, message, msg, ih]
  have two (k : ℕ) (L : List ℝ) (h : message L = 0) : linkMask L (B (k + 1)) =
      decide (L = []) :: false :: linkMask (1 :: 1 :: L) (B k) := by
    rw [pair, linkMask, linkMask]; norm_num [message, msg, h]
  have rest (k : ℕ) (L : List ℝ) (ne : L ≠ []) (h : message L = 0) :
      linkMask L (B k) = List.replicate (2 * k) false := by
    induction k generalizing L with
    | zero => rfl
    | succ k ih =>
      rw [two k L h, ih (1 :: 1 :: L) (by simp) (by norm_num [message, h])]
      simp [ne, Nat.mul_add, List.replicate_succ]
  intro k b
  have mask : linkMask [] b = true :: List.replicate (2 * k + 1) false := by
    change linkMask [] (B (k + 1)) = _
    rw [two k [] rfl, rest k _ (by simp) (by norm_num [message])]
    simp [List.replicate_succ]
  have zero (n : ℕ) : worth (List.replicate n 1) (List.replicate n false) = 0 := by
    induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, cons_worth, ih]
  have att := ((optimal_schedule b).1 false)
  have value : worth b (select false b) = (k : ℝ) + 1 := by
    rw [(cert _ _).2.1]; change total (B (k + 1)) = _; rw [val]; push_cast; ring
  refine ⟨mask, ?_, ⟨⟨_, att.1, value⟩, ?_⟩⟩
  · rw [mask]; change worth (B (k + 1)) _ = _; rw [pair, cons_worth]; simp only [ite_true]
    change 1 + worth (List.replicate (2 * k + 1) 1) (List.replicate (2 * k + 1) false) = 1
    rw [zero]; ring
  · rintro z ⟨m, hm, rfl⟩; exact (att.2 m hm).trans_eq value

/-- **Realized externality for a welfare-maximizing path allocation.**
Take two sides listed outwards from a designated central job. Suppose the assembled mask
is a global welfare maximizer and its central bit is $t$. Rival welfare in that very mask
attains the conditional optimum for $t$. The optimum without the job minus this realized
rival welfare is the sum of incoming messages if the job runs, and zero if it does not.
Thus the pivot formula uses the actual others' welfare, not just two counterfactual values.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, (15.1)–(15.2), p. 269, and Exercise 15.3, p. 285 (path payment formula). The identity for any coherent globally optimal mask with arbitrary maximizing ties is proved here. -/
theorem realized_pivot (L R : List ℝ) (x : ℝ) (a b : List Bool) (t : Bool)
    (hl : Feasible L t a) (hr : Feasible R t b)
    (best : ∀ m, Feasible (L.reverse ++ x :: R) false m →
      worth (L.reverse ++ x :: R) m ≤ worth (L.reverse ++ x :: R) (a.reverse ++ t :: b)) :
    worth L a + worth R b = worth L (select t L) + worth R (select t R) ∧
    worth L (select false L) + worth R (select false R) - (worth L a + worth R b) =
      (if t then message L + message R else 0) := by
  have sl := ((optimal_schedule L).1 t).1; have sr := ((optimal_schedule R).1 t).1
  have alt := best _ ((cut_feasible L R x _ _ t sl.1 sr.1).mpr ⟨sl, sr⟩)
  rw [cut_worth _ _ _ _ _ _ sl.1, cut_worth _ _ _ _ _ _ hl.1] at alt
  have eq := le_antisymm (add_le_add (((optimal_schedule L).1 t).2 a hl)
    (((optimal_schedule R).1 t).2 b hr)) (le_of_add_le_add_left alt)
  refine ⟨eq, ?_⟩; rw [eq]
  cases t <;> simp only [ite_true, Bool.false_eq_true, ite_false, sub_self]
  exact (pivot_certificate L R x).2.1

private lemma drop_mask (pre acc tail : List ℝ) : (linkMask acc (pre ++ tail)).drop pre.length =
    linkMask (pre.reverse ++ acc) tail := by
  induction pre generalizing acc with
  | nil => simp
  | cons x pre ih => simp [linkMask, ih, List.append_assoc]

/-- **Exact membership threshold of the independently awarded links.**
Fix all reports to either side of a job and a nonnegative central report $x$. For the printed
left-strict, right-weak comparisons, the first job wins a threshold tie, while every job
with a left neighbor loses that tie. Above the sum of the incoming bids it wins, below it
loses. With one consistent report in both passes, truth therefore yields the best possible
utility against fixed rival reports, even though this allocation need not maximize welfare.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3(b), p. 285 (consistent-report incentives and given comparisons). The precise boundary classification and attained fixed-value utility are proved here. -/
theorem link_threshold (L R : List ℝ) : let p := message L + message R
    let win := fun x => (linkMask [] (L.reverse ++ x :: R))[L.length]?.getD false
    (∀ x : ℝ, 0 ≤ x → (win x = true ↔ p < x ∨ (L = [] ∧ p = x))) ∧
      ∀ v : ℝ, 0 ≤ v → let U := fun x => if win x then v - p else 0
        U v = max 0 (v - p) ∧ ∀ x : ℝ, U x ≤ U v := by
  intro p win
  have wm (x : ℝ) : win x = decide ((L = [] ∨ message L < max (x - message R) 0) ∧
      (R = [] ∨ message R ≤ max (x - message L) 0)) := by
    have skip := drop_mask L.reverse [] (x :: R); simp only [List.length_reverse,
      List.reverse_reverse, List.append_nil] at skip
    have z := congrArg List.head? skip; simpa [List.head?_drop, linkMask, win, message] using
      congrArg (fun y : Option Bool => y.getD false) z
  have spec (x : ℝ) (pos : 0 ≤ x) : win x = true ↔ p < x ∨ (L = [] ∧ p = x) := by
    rw [wm, decide_eq_true_eq]; dsimp only [p]
    by_cases l : L = [] <;> by_cases r : R = [] <;> simp_all [message] <;>
      grind [msg_nonneg L, msg_nonneg R]
  refine ⟨spec, fun v hv => ?_⟩; intro U
  have e : U v = max 0 (v - p) := by
    dsimp only [U]; split_ifs with h
    · have := (spec v hv).mp h; grind
    · have := (spec v hv).mpr; grind
  refine ⟨e, fun x => ?_⟩; rw [e]; dsimp only [U]; split_ifs <;> grind

/-- **Agreement of the printed and coherent decisions away from a threshold tie.**
At any designated job with a nonnegative report different from its total incoming bid, the
independent link decisions and the single backtracked optimum give it exactly the same
allocation. Thus any discrepancy between the two masks must occur at a marginally indifferent
job. This statement includes endpoints and permits arbitrary ties elsewhere on the path.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3(a), p. 285 (local awards and welfare question). The off-threshold agreement between the two different selectors is proved here. -/
theorem agree_off_tie (L R : List ℝ) (x : ℝ) (hx : 0 ≤ x) (hne : x ≠ message L + message R) :
    (linkMask [] (L.reverse ++ x :: R))[L.length]?.getD false =
      (select false (L.reverse ++ x :: R))[L.length]?.getD false := by
  have inj {a b : Bool} {d : ℝ} (nz : d ≠ 0)
      (h : (if a then d else 0) = (if b then d else 0)) : a = b := by
    cases a <;> cases b <;> simp_all
  apply inj (sub_ne_zero.mpr hne)
  exact ((link_threshold L R).2 x hx).1.trans (optimal_incentives L R x).1.symm

/-- **Utility for a two-pass message strategy at a designated path job.**
A bidder has value $v$ and receives incoming bid $a$ from the left. It sends $y$ rightward
and replies to the observed backward bid $B(y)$ with $g(B(y))$. Left and right flags indicate
which links exist. Only a job that wins every existing link pays the sum of incoming bids,
with zero for an absent side. The response $B$ may depend on the observed forward message.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3, p. 285 (link comparisons and charges). The explicit local observation model allowing reactive second-phase reports is used and its incentives are proved here. -/
noncomputable def phaseUtility (hasL hasR : Bool) (v a y : ℝ) (g B : ℝ → ℝ) : ℝ :=
  if (hasL = false ∨ a < g (B y)) ∧ (hasR = false ∨ B y ≤ y) then v - (a + B y) else 0

private lemma phase_best (L R : List ℝ) (v : ℝ) (hv : 0 ≤ v) :
    let U := phaseUtility (decide (L ≠ [])) (decide (R ≠ [])) v (message L)
    let honest := U (max (v - message L) 0) (fun z => max (v - z) 0) (fun _ => message R)
    ∀ y g, U y g (fun _ => message R) ≤ honest := by
  intro U honest; have a := msg_nonneg L; have b := msg_nonneg R
  have h : honest = max 0 (v - (message L + message R)) := by
    dsimp only [honest, U, phaseUtility]; split_ifs <;>
      by_cases l : L = [] <;> by_cases r : R = [] <;> simp_all [message] <;> grind
  intro y g; rw [h]; dsimp only [U, phaseUtility]; split_ifs <;> grind

private abbrev Strategy := (ℝ → ℝ) × (ℝ → ℝ → ℝ)

private noncomputable def honest (v : ℝ) : Strategy :=
  (fun a => max (v - a) 0, fun _ b => max (v - b) 0)

/-- **Incoming forward message from a side of the path.**
List the local strategies to the left of a job from nearest to farthest. Starting with zero
outside the path, pass each forward report to the next strategy. Its backward response is
not used before the forward pass ends.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3(c), p. 285 (two phases with possible misreports). The function-valued strategy model and its behavior under unilateral changes are proved here. -/
def forward : List ((ℝ → ℝ) × (ℝ → ℝ → ℝ)) → ℝ
  | [] => 0
  | s :: l => s.1 (forward l)

/-- **Backward response after a specified forward message.**
List the local strategies to a job's right from nearest to farthest. The nearest one sees
its incoming forward message, sends its own forward message down the remaining path, and
can use both its first input and the resulting reply in its own backward message.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3(c), p. 285 (possible separate reports). Recursive evaluation of this explicit response model and the independence of honest backward responses are proved here. -/
def backward : List ((ℝ → ℝ) × (ℝ → ℝ → ℝ)) → ℝ → ℝ
  | [], _ => 0
  | s :: r, y => s.2 y (backward r (s.1 y))

/-- **Payoff when both message passes are recomputed from local strategies.**
For a designated path job fix its true value and a strategy for every job. Each strategy
first maps the incoming forward bid to an outgoing bid, then maps its remembered forward
input and its incoming backward bid to a backward response. The two lists of rival strategies
run from nearest to farthest on each side. The absent endpoint input is zero. The designated
job earns value minus the incoming price sum only if it wins all its existing links.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3(c), p. 285 (arbitrary phase reports). This explicit observation model, recursion through opponents and resulting strategic comparisons are formalized and proved here. -/
noncomputable def protocolPay (L R : List ((ℝ → ℝ) × (ℝ → ℝ → ℝ))) (v : ℝ)
    (s : (ℝ → ℝ) × (ℝ → ℝ → ℝ)) : ℝ := by
  classical
  exact phaseUtility (decide (L ≠ [])) (decide (R ≠ [])) v (forward L)
    (s.1 (forward L)) (s.2 (forward L)) (backward R)

private lemma forward_honest (l : List ℝ) : forward (l.map honest) = message l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [forward, message, honest, ih]

private lemma backward_honest (r : List ℝ) (y : ℝ) : backward (r.map honest) y = message r := by
  induction r generalizing y with
  | nil => rfl
  | cons v r ih => simp [backward, message, honest, ih]

/-- **Truthful two-pass play is Nash but need not be dominant against reactive strategies.**
For each job at each position, hold every rival at the directional recurrence for its fixed
nonnegative value. Replacing both functions of the designated job by any strategy, while
rerunning both passes, cannot improve its payoff. But on a three-job path with a zero-bidding
left endpoint and a right endpoint that echoes the forward message it receives, the middle
job of value two strictly gains by sending one in both directions instead of playing honestly.
No probability law or private information is needed.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3(c), p. 285, asks about Nash versus dominant play. The full local-strategy substitution and explicit nonnegative three-job witness for this observation model are proved here. -/
theorem two_pass_equilibrium : let H := fun x : ℝ =>
    ((fun a : ℝ => max (x - a) 0), (fun _ b : ℝ => max (x - b) 0))
    (∀ (L R : List ℝ) (v : ℝ), 0 ≤ v → ∀ s, protocolPay (L.map H) (R.map H) v s ≤
      protocolPay (L.map H) (R.map H) v (H v)) ∧
    (let left := [H 0]
     let right := [((fun _ : ℝ => (0 : ℝ)), (fun y _ : ℝ => y))]
     protocolPay left right 2 (H 2) = 0 ∧
       protocolPay left right 2 ((fun _ => 1), (fun _ _ => 1)) = 1) := by
  intro H; constructor
  · intro L R v hv s
    change protocolPay (L.map honest) (R.map honest) v s ≤
      protocolPay (L.map honest) (R.map honest) v (honest v)
    unfold protocolPay; rw [forward_honest, show backward (R.map honest) = fun _ => message R from
      funext (backward_honest R)]
    classical
    have flag (l : List ℝ) : decide (l.map honest ≠ []) = decide (l ≠ []) := by cases l <;> simp
    rw [flag, flag]; exact phase_best L R v hv (s.1 (message L)) (s.2 (message L))
  · norm_num [H, protocolPay, forward, backward, phaseUtility]

end MathlibExt.GameTheory.PathJobs
