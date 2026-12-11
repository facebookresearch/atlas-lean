/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine
public import MathlibExt.Combinatorics.InfiniteWord.ThueMorse

/-!
# A one-tape Thue–Morse printer

Final bits occupy a prefix and a queue of pending bits occupies the adjacent suffix.
Processing the bit at a positive index $i$ commits that bit and appends its children for
indices $2i$ and $2i+1$. The queue is seeded at index $1$, so no bit is its own child.
-/

@[expose] public section

namespace CSLibExt.Computability.OneTapeMachine

open MetaMathlibExt (thueMorse thueMorse_double thueMorse_double_add_one)

/-- **Queue-based Thue–Morse printer.** This deterministic one-tape machine starts at cell $0$
with no input and an entirely blank tape. It seeds a literal zero and a pending one. It then
commits each pending bit $b$ in turn, appends pending copies of $b$ and its complement, and
returns to the next pending cell. Symbols $1,2$ encode literal bits; $3,4$ encode pending bits.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 6, Exercise 3(d), p.
17, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
asks for a machine whose output prefixes eventually stabilize. The transition table and queue
construction are defined here. -/
def thueMorsePrinter : Machine where
  extraSymbols := 2
  extraStates := 7
  transition q s := match q.val, s.val with
    | 0, 0 => (3, 1, .right)
    | 3, 0 => (4, 4, .stay)
    | 4, 3 => (5, 1, .right)
    | 4, 4 => (6, 2, .right)
    | 5, 0 => (7, 3, .right)
    | 6, 0 => (8, 4, .right)
    | 5, _ | 6, _ => (q, s, .right)
    | 7, 0 => (9, 4, .left)
    | 8, 0 => (9, 3, .left)
    | 9, 3 | 9, 4 => (9, s, .left)
    | 9, _ => (4, s, .right)
    | _, _ => (q, s, .stay)

private abbrev M := thueMorsePrinter
private abbrev Sym := Fin (M.extraSymbols + 3)
private abbrev Q := Fin (M.extraStates + 3)
private abbrev literal := inputSymbol M
private def pending (b : Bool) : Sym := if b then 4 else 3
private def carry (b : Bool) : Q := if b then 6 else 5
private def second (b : Bool) : Q := if b then 8 else 7

-- Cells [0,n) are literal, [n,e) pending, and the rest blank. Used only in the proof.
private def picture (n e : ℕ) (z : ℤ) : Sym :=
  if z < 0 then 0 else if z < n then literal (thueMorse z.toNat)
  else if z < e then pending (thueMorse z.toNat) else 0

private theorem frozenCell {n e i : ℕ} (hi : i < n) :
    picture n e i = literal (thueMorse i) := by simp [picture, hi]
private theorem queuedCell {n e : ℕ} {z : ℤ} (hn : (n : ℤ) ≤ z) (he : z < e) :
    picture n e z = pending (thueMorse z.toNat) := by
  simp [picture, show ¬z < 0 by omega, not_lt.mpr hn, he]
private theorem firstBlank {n e : ℕ} (h : n ≤ e) : picture n e e = 0 := by simp [picture, h]

private theorem commit {n e : ℕ} (h : n < e) :
    Function.update (picture n e) (n : ℤ) (literal (thueMorse n)) = picture (n + 1) e := by
  funext z
  by_cases hz : z = n
  · subst z; simp [picture]
  · rw [Function.update_of_ne hz]
    simp only [picture]; split_ifs <;> first | rfl | omega
private theorem push {n e : ℕ} (h : n ≤ e) :
    Function.update (picture n e) (e : ℤ) (pending (thueMorse e)) = picture n (e + 1) := by
  funext z
  by_cases hz : z = e
  · subst z; simp [picture, not_lt.mpr h, show ¬(e : ℤ) < 0 by omega]
  · rw [Function.update_of_ne hz]
    simp only [picture]; split_ifs <;> first | rfl | omega

private abbrev At (t : ℕ) (q : Q) (h : ℤ) (τ : ℤ → Sym) := run M [] t = ⟨q, h, τ⟩
private theorem tick {t q h τ q' b d} (state : At t q h τ) (live : q ≠ 1 ∧ q ≠ 2)
    (tr : M.transition q (τ h) = (q', b, d)) :
    At (t + 1) q' (h + d.displacement) (Function.update τ h b) := by
  unfold At
  rw [run, Function.iterate_succ_apply', ← run, state, step]
  simp [live.1, live.2, tr]
private theorem glide {t q h τ q' d} (state : At t q h τ) (live : q ≠ 1 ∧ q ≠ 2)
    (tr : M.transition q (τ h) = (q', τ h, d)) : At (t + 1) q' (h + d.displacement) τ := by
  simpa using tick state live tr

private theorem sweep {t q h τ} (n : ℕ) (d : Move) (state : At t q h τ) (live : q ≠ 1 ∧ q ≠ 2)
    (tr : ∀ i : ℕ, i < n → let s := τ (h + i * d.displacement); M.transition q s = (q, s, d)) :
    At (t + n) q (h + n * d.displacement) τ := by
  induction n with
  | zero => simpa using state
  | succ n ih =>
    have a := glide (ih (fun i hi => tr i (by omega))) live (tr n (by omega))
    have x : h + n * d.displacement + d.displacement = h + (n + 1 : ℕ) * d.displacement := by
      cases d <;> simp only [Move.displacement] <;> omega
    rwa [x] at a

private theorem seedZero : At 1 3 1 (picture 1 1) := by
  have h : At 0 0 0 (fun _ => 0) := by simp [At, run, initial]
  have first := tick (q' := 3) (b := 1) (d := .right) h (by decide) rfl
  have eq : Function.update (fun _ : ℤ => (0 : Sym)) 0 1 = picture 1 1 := by
    funext z
    by_cases hz : z = 0
    · subst z; rfl
    · rw [Function.update_of_ne hz]; simp only [picture]; split_ifs <;> first | rfl | omega
  rwa [eq] at first

private theorem seedQueue : At 2 4 1 (picture 1 2) := by
  have seed := tick (q' := 4) (b := pending (thueMorse 1)) (d := .stay) seedZero (by decide)
    (by rfl)
  have upd : Function.update (picture 1 1) 1 (pending (thueMorse 1)) = picture 1 2 :=
    push (n := 1) (e := 1) le_rfl
  rwa [upd] at seed

private def clock (k : ℕ) := k * k + 4 * k + 2
private abbrev Stage (k : ℕ) := At (clock k) 4 (k + 1) (picture (k + 1) (2 * (k + 1)))

private theorem emit {k : ℕ} (h : Stage k) :
    At (clock k + 1) (carry (thueMorse (k + 1))) (k + 2) (picture (k + 2) (2 * (k + 1))) := by
  have cell : picture (k + 1) (2 * (k + 1)) (k + 1) = pending (thueMorse (k + 1)) := by
    have cellAt := queuedCell (n := k + 1) (e := 2 * (k + 1)) (z := (k + 1 : ℕ))
      le_rfl (by omega)
    simpa using cellAt
  have go := tick (q' := carry (thueMorse (k + 1))) (b := literal (thueMorse (k + 1)))
    (d := .right) h (by decide) (by rw [cell]; cases thueMorse (k + 1) <;> rfl)
  have update := commit (n := k + 1) (e := 2 * (k + 1)) (by omega)
  push_cast at update
  rw [update] at go
  have pos : (k : ℤ) + 1 + Move.right.displacement = k + 2 := by change _ + 1 = _; omega
  rwa [pos] at go

private theorem stage (k : ℕ) : Stage k := by
  induction k with
  | zero => exact seedQueue
  | succ k ih =>
    let n := k + 1
    let e := 2 * n
    let b := thueMorse n
    have start : At (clock k + 1) (carry b) (k + 2) (picture (n + 1) e) := emit ih
    have out := sweep k .right start (by unfold carry; split <;> decide) (by
      intro j hj
      rw [queuedCell (by change (↑(n + 1) : ℤ) ≤ k + 2 + j * 1; dsimp [n]; omega)
        (by change (k : ℤ) + 2 + j * 1 < e; dsimp [n, e]; omega)]
      generalize thueMorse _ = v
      cases b <;> cases v <;> rfl)
    have edge : At (clock k + 1 + k) (carry b) e (picture (n + 1) e) := by
      have eq : (k : ℤ) + 2 + k * Move.right.displacement = e := by
        change (k : ℤ) + 2 + k * 1 = e; dsimp [e, n]; omega
      rwa [eq] at out
    have room : n + 1 ≤ e := by dsimp [e, n]; omega
    have child := tick (d := .right) (q' := second b) (b := pending (thueMorse e)) edge
      (by unfold carry; split <;> decide) (by
        rw [firstBlank room, show thueMorse e = b from thueMorse_double n]; cases b <;> rfl)
    rw [push room] at child
    have next : At (clock k + 1 + k + 1) (second b) (e + 1 : ℕ) (picture (n + 1) (e + 1)) := by
      simpa [Move.displacement] using child
    have child' := tick (d := .left) (q' := 9) (b := pending (thueMorse (e + 1))) next
      (by unfold second; split <;> decide) (by
        rw [firstBlank (by omega), show thueMorse (e + 1) = !b from thueMorse_double_add_one n]
        cases b <;> rfl)
    rw [push (by omega)] at child'
    have fromEnd : At (clock k + 1 + k + 2) 9 e (picture (n + 1) (e + 2)) := by
      have eq : ((e + 1 : ℕ) : ℤ) + Move.left.displacement = e := by change _ + -1 = _; omega
      rwa [eq] at child'
    have back := sweep n .left fromEnd (by decide) (by
      intro j hj
      rw [queuedCell (by change _ ≤ (e : ℤ) + j * -1; dsimp [e]; omega)
        (by change (e : ℤ) + j * -1 < _; omega)]
      generalize thueMorse _ = v
      cases v <;> rfl)
    have near : At (clock k + 1 + k + 2 + n) 9 n (picture (n + 1) (e + 2)) := by
      have eq : (e : ℤ) + n * Move.left.displacement = n := by
        change _ + _ * -1 = _; dsimp [e]; omega
      rwa [eq] at back
    have turn := glide (q' := 4) (d := .right) near (by decide) (by
      rw [frozenCell (Nat.lt_succ_self n)]; cases thueMorse n <;> rfl)
    have time : clock k + 1 + k + 2 + n + 1 = clock (k + 1) := by
      dsimp [n, clock]; simp [Nat.add_mul, Nat.mul_add]; omega
    have limit : e + 2 = 2 * (k + 2) := by dsimp [e, n]; omega
    rw [time, limit] at turn
    exact turn

-- Literal bits are absorbing cell values, even on configurations outside the queue invariant.
private theorem retain (c : Configuration M) (z : ℤ) (b : Bool) (cell : c.tape z = literal b) :
    (step M c).tape z = literal b := by
  have fixed : ∀ (q : Q) (v : Bool), (M.transition q (literal v)).2.1 = literal v := by decide
  unfold step
  split
  · exact cell
  · by_cases hz : z = c.head
    · subst z; simpa [cell] using fixed c.state b
    · simpa [Function.update_of_ne hz] using cell

private theorem forever {t : ℕ} {z : ℤ} {b : Bool} (h : (run M [] t).tape z = literal b)
    (u : ℕ) (hu : t ≤ u) : (run M [] u).tape z = literal b := by
  induction u, hu using Nat.le_induction with
  | base => exact h
  | succ u _ ih => rw [run, Function.iterate_succ_apply', ← run]; exact retain _ _ _ ih

/-- **Permanent literal Thue–Morse prefixes.** Start the fixed deterministic one-tape printer
on empty input, with every cell blank and the head at $0$. For each natural $n$, at every time
$t \ge n^2$ each cell $i$ with $0 \le i<n$ contains the literal bit determined by the parity of
the number of ones in the binary expansion of $i$ (one for odd parity). This equality concerns
the tape symbol itself, not a projection that discards work marks.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 6, Exercise 3(d), p.
17, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
asks for eventual stabilization of each prefix and specifies the stream by binary digit
parity. The explicit square-time guarantee for this printer is proved here. -/
theorem thueMorsePrinter_stabilizes (n t : ℕ) (ht : n ^ 2 ≤ t) (i : Fin n) :
    (run thueMorsePrinter [] t).tape i = inputSymbol thueMorsePrinter (thueMorse i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => cases n with
    | zero =>
      apply forever (t := 1) _ t (by simpa using ht)
      rw [seedZero]; exact frozenCell i.isLt
    | succ k =>
      apply forever (t := clock k + 1) _ t (by
        simp [clock, pow_two, Nat.add_mul, Nat.mul_add] at ht ⊢; omega)
      rw [emit (stage k)]; exact frozenCell i.isLt

/-- **The printer stays on the right half of the tape.** At every time on blank input this
finite one-head machine is running and its integer head coordinate is nonnegative.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 6, Exercise 3(d), p.
17, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
uses the standard semi-infinite tape. That this particular integer-tape printer runs forever
without visiting a negative position is proved here. -/
theorem thueMorsePrinter_safe (t : ℕ) :
    ¬Halted (run thueMorsePrinter [] t) ∧ 0 ≤ (run thueMorsePrinter [] t).head := by
  induction t with
  | zero =>
    change ¬((0 : Q) = 1 ∨ (0 : Q) = 2) ∧ (0 : ℤ) ≤ 0
    decide
  | succ t ih =>
    rcases t with _ | t
    · rw [seedZero]
      change ¬((3 : Q) = 1 ∨ (3 : Q) = 2) ∧ (0 : ℤ) ≤ 1
      decide
    let c := run M [] (t + 1)
    have hc : ¬(c.state = 1 ∨ c.state = 2) := ih.1
    have hp : 0 ≤ c.head := ih.2
    have keep : ∀ (q : Q) (s : Sym), ¬(q = 1 ∨ q = 2) →
        ¬((M.transition q s).1 = 1 ∨ (M.transition q s).1 = 2) := by decide
    have origin : c.tape 0 = 1 := by
      exact thueMorsePrinter_stabilizes 1 (t + 1) (by simp) 0
    change ¬Halted (run M [] (t + 1 + 1)) ∧ _
    rw [run, Function.iterate_succ_apply', ← run]
    change ¬Halted (step M c) ∧ 0 ≤ (step M c).head
    simp only [step, hc, ↓reduceIte]
    refine ⟨keep _ _ hc, ?_⟩
    by_cases h : c.head = 0
    · have edge : ∀ q : Q, 0 ≤ (M.transition q 1).2.2.displacement := by decide
      simpa [h, origin] using edge c.state
    · have floor : ∀ d : Move, -1 ≤ d.displacement := by intro d; cases d <;> decide
      have := floor (M.transition c.state (c.tape c.head)).2.2
      change 0 ≤ c.head + _
      omega

end CSLibExt.Computability.OneTapeMachine
