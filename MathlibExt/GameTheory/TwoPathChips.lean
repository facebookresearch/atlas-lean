/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic

/-!
# Pusher on two directed chip paths

A board records the multiset of remaining distances on each path. A selection is a split
into stationary and moving chips; it can select any multiplicity at every occupied vertex.
A chip counts as reaching the goal only if it survives Remover's response.

Source: Lech Duraj, Grzegorz Gutowski and Jakub Kozik,
[*Chip Games and Paintability*](https://arxiv.org/abs/1506.01148v2), v2, 4 June 2015,
§2.1 and §3.1, Proposition 5, pp. 3, 5–6.
-/

@[expose] public section

namespace MathlibExt.GameTheory.TwoPathChips

/-- **Board of the two-path chip game.**
Each coordinate is a finite multiset of natural distances from the goal, one per surviving
chip on that path. For paths of length $k$ only distances from zero to $k$ occur. Starting at
$k$ and advancing towards zero preserves this restriction without a bound in the type.

Source: Duraj, Gutowski and Kozik, [arXiv:1506.01148v2](https://arxiv.org/abs/1506.01148v2),
4 June 2015, §2.1, p. 3. -/
abbrev Board := Multiset ℕ × Multiset ℕ

/-- **Starting position.**
For natural path length $k$ and natural chip count $N$, put $N$ chips at distance $k$ on each
of the two paths. No other chips are present.

Source: Duraj, Gutowski and Kozik, [arXiv:1506.01148v2](https://arxiv.org/abs/1506.01148v2),
4 June 2015, §2.1, p. 3. -/
def start (k N : ℕ) : Board := (Multiset.replicate N k, Multiset.replicate N k)

/-- **Surviving chip at the goal.**
On a two-path board of finite chip multisets, Pusher has reached the goal when at least one
of the surviving distances equals zero on either path. The test is applied between rounds.

Source: Duraj, Gutowski and Kozik, [arXiv:1506.01148v2](https://arxiv.org/abs/1506.01148v2),
4 June 2015, §2.1, p. 3. -/
def Goal (b : Board) : Prop := 0 ∈ b.1 ∨ 0 ∈ b.2

/-- **Legal unrestricted push.**
On a two-path board $b$ without a surviving goal chip, split the chips on each path into
stationary chips $s$ and selected chips $m$. Together they must account for the board exactly,
and at least one chip across the two paths must be selected. No per-path limit is imposed.

Source: Duraj, Gutowski and Kozik, [arXiv:1506.01148v2](https://arxiv.org/abs/1506.01148v2),
4 June 2015, §2.1, p. 3. -/
def Legal (b s m : Board) : Prop :=
  ¬ Goal b ∧ b.1 = m.1 + s.1 ∧ b.2 = m.2 + s.2 ∧ (m.1 ≠ 0 ∨ m.2 ≠ 0)

/-- **Result after Remover chooses a path.**
For a legal split into stationary chips $s$ and selected chips $m$, a true response removes
all selected left chips; a false response removes all selected right chips. Every selected
chip on the other path changes distance from $d$ to $\max\{d-1,0\}$. Its distance was positive
on a live board. No stationary chip moves or is deleted.

Source: Duraj, Gutowski and Kozik, [arXiv:1506.01148v2](https://arxiv.org/abs/1506.01148v2),
4 June 2015, §2.1, p. 3. -/
def reply (s m : Board) (removeLeft : Bool) : Board :=
  if removeLeft then (s.1, m.2.map Nat.pred + s.2) else (m.1.map Nat.pred + s.1, s.2)

/-- **Pusher can force a win within a round bound.**
On a two-path board $b$ of finitely many chips, Pusher wins within zero rounds precisely when
a goal chip survives already. With $h+1$ rounds, a live board requires a single legal nonempty
push for which either choice of the removal path permits a win within the next $h$ rounds.
An empty board is not a goal and admits no push. Both players see all earlier actions.

Source: Duraj, Gutowski and Kozik, [arXiv:1506.01148v2](https://arxiv.org/abs/1506.01148v2),
4 June 2015, §2.1, p. 3. The finite-horizon statement of the winning condition is used here. -/
def CanWin : ℕ → Board → Prop
  | 0, b => Goal b
  | h + 1, b => Goal b ∨ ∃ s m, Legal b s m ∧ ∀ r : Bool, CanWin h (reply s m r)

private theorem goal_win (h : ℕ) {b : Board} (hg : Goal b) : CanWin h b := by
  cases h with | zero => exact hg | succ => exact Or.inl hg

private theorem pred_sum (a : Multiset ℕ) (ha : 0 ∉ a) :
    (a.map Nat.pred).sum + a.card = a.sum := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    have h := ih (fun hz => ha (Multiset.mem_cons_of_mem hz))
    have hx : x ≠ 0 := by rintro rfl; exact ha (Multiset.mem_cons_self ..)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.pred_eq_sub_one] at h ⊢
    omega

/-- **Strict descent for both removal choices.**
For a legal push from any two-path board $b$, with stationary chips $s$ and moving chips $m$,
the sum of all surviving distances strictly decreases for each Boolean choice of removal path.
In particular play from a finite board cannot continue indefinitely, even when the chosen
removal path has no moving chips on it.

Source: Duraj, Gutowski and Kozik, [arXiv:1506.01148v2](https://arxiv.org/abs/1506.01148v2),
4 June 2015, §2.1, p. 3; the decreasing distance bound is proved here. -/
theorem distance_decreases {b s m : Board} (H : Legal b s m) (r : Bool) :
    (reply s m r).1.sum + (reply s m r).2.sum < b.1.sum + b.2.sum := by
  obtain ⟨hg, hl, hr, hn⟩ := H
  have h1 := pred_sum m.1 (fun h => hg (Or.inl (hl ▸ Multiset.mem_add.mpr (Or.inl h))))
  have h2 := pred_sum m.2 (fun h => hg (Or.inr (hr ▸ Multiset.mem_add.mpr (Or.inl h))))
  have hpos : 0 < m.1.card ∨ 0 < m.2.card := hn.imp Multiset.card_pos.mpr Multiset.card_pos.mpr
  rw [hl, hr]; cases r <;> simp only [reply, Bool.false_eq_true, ite_false, ite_true,
    Multiset.sum_add] <;> omega

-- Entry j is a brick of size 2 ^ j at distance j + 1. The first entry is the next brick to push.
private def brick (j : ℕ) := Multiset.replicate (2 ^ j) (j + 1)
private def chips : List ℕ → Multiset ℕ
  | [] => 0
  | j :: t => brick j + chips t

-- Every suffix has enough room for its top brick to split repeatedly before reaching zero.
private def Fits (cap : ℕ) : List ℕ → Prop
  | [] => True
  | j :: t => t.length + j + 2 ≤ cap ∧ Fits cap t

private theorem length_lt {cap : ℕ} (hp : 0 < cap) (t : List ℕ) (h : Fits cap t) :
    t.length < cap := by
  cases t with
  | nil => simpa
  | cons j t => have := h.1; simp only [List.length_cons]; omega

private theorem split_fits {cap j : ℕ} {t : List ℕ} (h : Fits cap ((j + 1) :: t)) :
    Fits cap (j :: j :: t) := by
  obtain ⟨hl, ht⟩ := h
  exact ⟨by simp only [List.length_cons]; omega, by omega, ht⟩

private theorem fits_start (a b : ℕ) : Fits (a + b + 1) (List.replicate a b) := by
  induction a with
  | zero => trivial
  | succ a ih =>
    rw [List.replicate_succ]; refine ⟨by simp, ?_⟩
    -- On the remaining copies the same inequalities have one unit of slack.
    suffices mono : ∀ (c : ℕ) (s : List ℕ), Fits c s → Fits (c + 1) s by
      simpa only [Nat.succ_add] using mono _ _ ih
    intro c s; induction s with
    | nil => intro _; trivial
    | cons x s h => rintro ⟨hl, hs⟩; exact ⟨by omega, h hs⟩

private theorem no_goal (t : List ℕ) : 0 ∉ chips t := by
  induction t with
  | nil => simp [chips]
  | cons j t ih => simp [chips, brick, ih, Multiset.mem_replicate]

private theorem advance_brick (j : ℕ) : (brick (j + 1)).map Nat.pred = brick j + brick j := by
  simp only [brick, Multiset.map_replicate, Nat.pred_succ, ← Multiset.replicate_add]
  rw [pow_succ, Nat.mul_two]

private theorem force (h cap : ℕ) (hc : 0 < cap) (L R : List ℕ) (hf : Fits cap L)
    (hg : Fits cap R) (count : L.length + R.length = cap)
    (time : (chips L).sum + (chips R).sum ≤ h) : CanWin h (chips L, chips R) := by
  induction h generalizing L R with
  | zero =>
    have hpos : ∀ s : List ℕ, s ≠ [] → 0 < (chips s).sum := by
      rintro (_ | ⟨j, s⟩) hs
      · contradiction
      · simp [chips, brick, Nat.mul_add]
    have non : L ≠ [] := by
      rintro rfl; have := length_lt hc R hg; simp at count; omega
    exact (Nat.not_lt_of_ge time (by have := hpos L non; omega)).elim
  | succ h ih =>
    have hl := length_lt hc L hf
    have hr := length_lt hc R hg
    cases L with
    | nil => simp only [List.length_nil, Nat.zero_add] at count; omega
    | cons i L =>
      cases R with
      | nil => simp only [List.length_nil, Nat.add_zero] at count; omega
      | cons j R =>
        let b : Board := (chips (i :: L), chips (j :: R))
        let s : Board := (chips L, chips R)
        let m : Board := (brick i, brick j)
        have leg : Legal b s m := ⟨not_or.mpr ⟨no_goal _, no_goal _⟩, rfl, rfl,
          Or.inl (Multiset.card_pos.mp (by change 0 < (brick i).card; simp [brick]))⟩
        right; refine ⟨s, m, leg, fun r => ?_⟩
        have rem := distance_decreases leg r
        change _ < (chips (i :: L)).sum + (chips (j :: R)).sum at rem
        cases r with
        | false =>
          cases i with
          | zero => exact goal_win _ (Or.inl (by simp [reply, m, brick, Multiset.mem_replicate]))
          | succ i =>
            have he : reply s (brick (i + 1), brick j) false = (chips (i :: i :: L), chips R) := by
              simp only [reply, Bool.false_eq_true, ite_false, s, chips, advance_brick,
                add_assoc]
            change CanWin _ (reply s (brick (i + 1), brick j) false)
            rw [he]; change (reply s (brick (i + 1), brick j) false).1.sum + _ < _ at rem
            rw [he] at rem
            exact ih _ _ (split_fits hf) hg.2 (by simp only [List.length_cons] at count ⊢; omega)
              (Nat.le_of_lt_succ (lt_of_lt_of_le rem time))
        | true =>
          cases j with
          | zero => exact goal_win _ (Or.inr (by simp [reply, m, brick, Multiset.mem_replicate]))
          | succ j =>
            have he : reply s (brick i, brick (j + 1)) true = (chips L, chips (j :: j :: R)) := by
              simp only [reply, ite_true, s, chips, advance_brick,
                add_assoc]
            change CanWin _ (reply s (brick i, brick (j + 1)) true)
            rw [he]; change (reply s (brick i, brick (j + 1)) true).1.sum + _ < _ at rem
            rw [he] at rem
            exact ih _ _ hf.2 (split_fits hg) (by simp only [List.length_cons] at count ⊢; omega)
              (Nat.le_of_lt_succ (lt_of_lt_of_le rem time))

private theorem chip_copies (n j : ℕ) :
    chips (List.replicate n j) = Multiset.replicate (n * 2 ^ j) (j + 1) := by
  induction n with
  | zero => simp [chips]
  | succ n ih => simp [List.replicate_succ, chips, brick, ih, Nat.succ_mul,
      Multiset.replicate_add, add_comm]

/-- **Pusher wins the unrestricted two-path chip game.**
For every positive natural $k$, start with $N=k2^{k-1}$ chips at distance $k$ on each path.
Each round Pusher advances a nonempty selection by one on its own paths and Remover deletes
all selected chips on one path of Remover's choice. Pusher can force a surviving chip to
reach distance zero within $2Nk$ rounds. The exponent $k-1$ is nonnegative since $k\ge1$.
This is a sufficient count, not an exact minimum and not a per-path cap on the selection.

Source: Duraj, Gutowski and Kozik, [arXiv:1506.01148v2](https://arxiv.org/abs/1506.01148v2),
4 June 2015, §3.1, Proposition 5, pp. 5–6. The explicit bound on rounds is proved here. -/
theorem pusher_wins (k : ℕ) (hk : 0 < k) :
    let N := k * 2 ^ (k - 1)
    CanWin (2 * N * k) (start k N) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let a := j + 1
  have hf : Fits (2 * a) (List.replicate a j) := by
    convert fits_start a j using 1; dsimp [a]; omega
  have h := force (2 * (a * 2 ^ j) * a) (2 * a) (by dsimp [a]; omega) _ _ hf hf
    (by simp; omega) (by rw [chip_copies]; simp [a, two_mul, Nat.add_mul])
  dsimp only; simpa only [Nat.add_one_sub_one, chip_copies, start, a] using h

-- Scale the usual dyadic weights by 2 ^ k to work throughout with natural numbers.
private def weight (k : ℕ) (a : Multiset ℕ) := (a.map (fun d => 2 ^ (k - d))).sum

private theorem weight_add (k : ℕ) (a b : Multiset ℕ) :
    weight k (a + b) = weight k a + weight k b := by simp [weight]

private theorem weight_pred (k : ℕ) (a : Multiset ℕ) :
    weight k (a.map Nat.pred) ≤ 2 * weight k a := by
  unfold weight; rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine Multiset.sum_map_le_sum_map _ _ (fun d _ => ?_)
  change 2 ^ (k - d.pred) ≤ 2 * 2 ^ (k - d)
  rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by rw [Nat.pred_eq_sub_one]; omega)

private theorem choose_removal (k : ℕ) {b s m : Board} (hl : Legal b s m) :
    ∃ r : Bool, weight k (reply s m r).1 + weight k (reply s m r).2 ≤
      weight k b.1 + weight k b.2 := by
  obtain ⟨_, h1, h2, _⟩ := hl
  rw [h1, h2, weight_add, weight_add]
  rcases le_total (weight k m.1) (weight k m.2) with h | h
  · refine ⟨false, ?_⟩
    change weight k (m.1.map Nat.pred + s.1) + weight k s.2 ≤ _
    rw [weight_add]; have := weight_pred k m.1; omega
  · refine ⟨true, ?_⟩
    change weight k s.1 + weight k (m.2.map Nat.pred + s.2) ≤ _
    rw [weight_add]; have := weight_pred k m.2; omega

private theorem goal_weight (k : ℕ) {b : Board} (hg : Goal b) :
    2 ^ k ≤ weight k b.1 + weight k b.2 := by
  have bound (a : Multiset ℕ) (ha : 0 ∈ a) : 2 ^ k ≤ weight k a := by
    have hm := Multiset.mem_map_of_mem (f := fun d : ℕ => (2 : ℕ) ^ (k - d)) ha
    simpa [weight] using Multiset.le_sum_of_mem hm
  rcases hg with h | h <;> first | exact (bound _ h).trans (Nat.le_add_right ..)
                                 | exact (bound _ h).trans (Nat.le_add_left ..)

/-- **A necessary initial chip count.**
For natural $k\ge1$ and $N\ge0$, start each of two length-$k$ paths with $N$ chips at distance
$k$. Pusher may advance any nonempty selection; Remover deletes all selected chips on one
chosen path. If Pusher can force a surviving goal chip within any finite round bound $h$,
then $2N\ge2^k$. In particular, fewer than $2^{k-1}$ starting chips per path cannot suffice.
The exponent $k-1$ here is guarded by $k\ge1$.

Source: Duraj, Gutowski and Kozik, [arXiv:1506.01148v2](https://arxiv.org/abs/1506.01148v2),
4 June 2015, §§1.2, 2.1 and 3.1, pp. 3, 5. The necessary count for the chip game is proved here
using the paper's dyadic weights. -/
theorem necessary_count {k N h : ℕ} (hw : CanWin h (start k N)) : 2 ^ k ≤ 2 * N := by
  have lower (b : Board) (t : ℕ) (H : CanWin t b) : 2 ^ k ≤ weight k b.1 + weight k b.2 := by
    induction t generalizing b with
    | zero => exact goal_weight k H
    | succ t ih =>
      rcases H with hg | ⟨s, m, hl, both⟩
      · exact goal_weight k hg
      · obtain ⟨r, hle⟩ := choose_removal k hl
        exact (ih _ (both r)).trans hle
  simpa [weight, start, two_mul] using lower _ _ hw

end MathlibExt.GameTheory.TwoPathChips
