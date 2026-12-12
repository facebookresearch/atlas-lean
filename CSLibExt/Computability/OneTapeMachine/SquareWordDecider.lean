/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine

/-!
# Testing whether a bit string consists of two equal halves

A first pass tags pairs of outermost untagged cells, preserving their bits. If exactly one
cell is left it rejects. The second phase reads the left tags in order, carrying one bit at
a time to the first unused right tag. Thus it tests equality, not reversal.
-/

@[expose] public section

namespace CSLibExt.Computability.OneTapeMachine

/-- **Two-phase square-word decider.** This fixed deterministic machine starts at cell $0$ of a
blank-padded binary input on one integer-indexed tape. It tags the halves using symbols $3,4$
on the left and $5,6$ on the right. During comparison it blanks each used left cell and replaces
a matched right cell by $7$. The control remembers only one bit while crossing the tape.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 6 (Fall 2016),
Exercise 1(b), p. 16 of Lecture 6 (PDF p. 117),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
Constructing a machine deciding binary whole-word squares on a standard semi-infinite tape is
posed as an exercise.
The two-phase table and marking symbols are defined here; the integer-indexed tape comes from
`CSLibExt.Computability.OneTapeMachine`. -/
def squareWordDecider : Machine where
  extraSymbols := 5
  extraStates := 8
  transition q s := match q.val, s.val with
    | 0, 1 => (3, 3, .right)
    | 0, 2 => (3, 4, .right)
    | 0, _ => (6, s, .left)
    | 3, 1 | 3, 2 => (3, s, .right)
    | 3, _ => (4, s, .left)
    | 4, 1 => (5, 5, .left)
    | 4, 2 => (5, 6, .left)
    | 4, _ => (2, s, .stay)
    | 5, 1 | 5, 2 => (5, s, .left)
    | 5, _ => (0, s, .right)
    | 6, 0 | 10, 0 => (7, 0, .right)
    | 6, _ | 10, _ => (q, s, .left)
    | 7, 3 => (8, 0, .right)
    | 7, 4 => (9, 0, .right)
    | 7, 0 | 7, 7 => (1, s, .stay)
    | 8, 5 | 9, 6 => (10, 7, .left)
    | 8, 6 | 9, 5 => (2, s, .stay)
    | 8, _ | 9, _ => (q, s, .right)
    | _, _ => (2, s, .stay)

private abbrev M := squareWordDecider
private abbrev Sym := Fin (M.extraSymbols + 3)
private abbrev Q := Fin (M.extraStates + 3)
private def leftTag (b : Bool) : Sym := if b then 4 else 3
private def rightTag (b : Bool) : Sym := if b then 6 else 5
private def carry (b : Bool) : Q := if b then 9 else 8
private def digit (w : List Bool) (z : ℤ) := w[z.toNat]?.getD false

-- The cut points describe erased, left-tagged, raw, used-right and right-tagged segments.
private def layout (w : List Bool) (a b c d z : ℤ) : Sym :=
  if z < 0 ∨ w.length ≤ z ∨ z < a then 0 else if z < b then leftTag (digit w z)
  else if z < c then inputSymbol M (digit w z) else if z < d then 7 else rightTag (digit w z)
private abbrev splitTape (w : List Bool) (l r : ℤ) := layout w 0 l r r
private abbrev paired (w : List Bool) (k i j : ℤ) := layout w i k k (k + j)
private abbrev fuel (w : List Bool) := 2 * w.length + 4

private def At (w : List Bool) (t : ℕ) (q : Q) (z : ℤ) (τ : ℤ → Sym) : Prop :=
  ∃ u ≤ t, run M w u = ⟨q, z, τ⟩
private theorem relax {w t t' q z τ} (h : At w t q z τ) (ht : t ≤ t') : At w t' q z τ := by
  obtain ⟨u, hu, eq⟩ := h
  exact ⟨u, hu.trans ht, eq⟩
private theorem tick {w t q z τ q' z' τ' b d} (h : At w t q z τ) (live : q ≠ 1 ∧ q ≠ 2)
    (tr : M.transition q (τ z) = (q', b, d)) (pos : z + d.displacement = z')
    (write : ∀ x, (if x = z then b else τ x) = τ' x) : At w (t + 1) q' z' τ' := by
  obtain ⟨u, hu, eq⟩ := h
  refine ⟨u + 1, by omega, ?_⟩
  have upd : Function.update τ z b = τ' := funext fun x => by
    simpa [Function.update_apply] using write x
  rw [run, Function.iterate_succ_apply', ← run, eq, step]
  simp [live.1, live.2, tr, pos, upd]
private theorem stride {w t q z τ q' z' d} (h : At w t q z τ) (live : q ≠ 1 ∧ q ≠ 2)
    (tr : M.transition q (τ z) = (q', τ z, d)) (pos : z + d.displacement = z') :
    At w (t + 1) q' z' τ := by
  apply tick h live tr pos
  intro x; by_cases hx : x = z <;> simp [hx]

private theorem sweep {w t q z τ} (j : ℕ) (d : Move) (h : At w t q z τ) (live : q ≠ 1 ∧ q ≠ 2)
    (tr : ∀ i : ℕ, i < j → let s := τ (z + i * d.displacement); M.transition q s = (q, s, d)) :
    At w (t + j) q (z + j * d.displacement) τ := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    exact stride (ih (fun i hi => tr i (by omega))) live (tr j (by omega))
      (by cases d <;> simp only [Move.displacement] <;> omega)

private theorem east {w t q a b τ} (h : At w t q a τ) (live : q ≠ 1 ∧ q ≠ 2)
    (lo : a ≤ b) (hi : b - a ≤ w.length)
    (tr : ∀ x, a ≤ x → x < b → M.transition q (τ x) = (q, τ x, .right)) :
    At w (t + w.length) q b τ := by
  have go := sweep (b - a).toNat .right h live (by
    intro i hi; exact tr _ (by change a ≤ a + i * 1; omega) (by change a + i * 1 < b; omega))
  have pos : a + ((b - a).toNat : ℤ) * Move.right.displacement = b := by
    change a + _ * 1 = b; omega
  rw [pos] at go
  exact relax go (by omega)
private theorem west {w t q a b τ} (h : At w t q a τ) (live : q ≠ 1 ∧ q ≠ 2)
    (lo : b ≤ a) (hi : a - b ≤ w.length)
    (tr : ∀ x, b < x → x ≤ a → M.transition q (τ x) = (q, τ x, .left)) :
    At w (t + w.length) q b τ := by
  have go := sweep (a - b).toNat .left h live (by
    intro i hi; exact tr _ (by change b < a + i * -1; omega) (by change a + i * -1 ≤ a; omega))
  have pos : a + ((a - b).toNat : ℤ) * Move.left.displacement = b := by
    change a + _ * -1 = b; omega
  rw [pos] at go
  exact relax go (by omega)

-- Outside the current cell, moving an interval endpoint by one changes nothing. The tests
-- below discharge these integer cut-point comparisons, not the decision on the input word.
local macro "zones" : tactic => `(tactic|
  (simp only [paired, splitTape, layout]; split_ifs <;> first | rfl | omega | (subst_vars; rfl)))
local macro "readZone " b:term : tactic => `(tactic|
  (simp only [paired, splitTape, layout]; split_ifs <;> first | rfl | omega | (cases ($b) <;> rfl)))
local macro "paint " h:term "," v:term "," d:term "," rule:term : tactic => `(tactic|
  exact tick (b := $v) (d := $d) $h (by first | decide | (unfold carry; split <;> decide)) $rule
    (by first | rfl | (simp only [Move.displacement]; omega)) (by intro x; zones))
local macro "turn " h:term "," d:term "," rule:term : tactic => `(tactic|
  exact stride (d := $d) $h (by first | decide | (unfold carry; split <;> decide)) $rule
    (by first | rfl | (simp only [Move.displacement]; omega)))

private theorem tagged (w : List Bool) (i : ℕ) (hi : 2 * i ≤ w.length) :
    At w (i * fuel w) 0 i (splitTape w i ((w.length : ℤ) - i)) := by
  induction i with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    change Configuration.mk (M := M) 0 0 (initial M w).tape = _
    congr 1; funext z
    by_cases hz : z < 0
    · simp [initial, layout, hz, not_le.mpr hz]
    · by_cases hw : z < w.length
      · have h : z.toNat < w.length := by omega
        simp [initial, layout, digit, hz, hw, not_le.mpr hw, le_of_not_gt hz]
      · have h : w.length ≤ z.toNat := by omega
        simp [initial, layout, hz, not_lt.mp hw, le_of_not_gt hz]
  | succ i ih =>
    let r := (w.length : ℤ) - i
    let t := i * fuel w
    have start : At w t 0 i (splitTape w i r) := ih (by omega)
    have left : At w (t+1) 3 (i+1) (splitTape w (i+1) r) := by
      dsimp [r] at start ⊢
      paint start, leftTag (digit w i), .right, (by readZone (digit w i))
    have edge := east (b := r) left (by decide) (by dsimp [r]; omega) (by dsimp [r]; omega)
      (by intro x hx he; readZone (digit w x))
    have last : At w (t+1+w.length+1) 4 (r-1) (splitTape w (i+1) r) := by
      turn edge, .left, (by readZone (digit w r))
    have right : At w (t+1+w.length+2) 5 (r-2) (splitTape w (i+1) (r-1)) := by
      dsimp [r] at last ⊢
      paint last, rightTag (digit w ((w.length : ℤ) - i - 1)), .left,
        (by readZone (digit w ((w.length : ℤ) - i - 1)))
    have back := west (b := i) right (by decide) (by dsimp [r]; omega) (by dsimp [r]; omega)
      (by intro x hx he; dsimp [r] at hx he ⊢; readZone (digit w x))
    have next : At w (t+1+w.length+2+w.length+1) 0 (i+1) (splitTape w (i+1) (r-1)) := by
      dsimp [r] at back ⊢
      turn back, .right, (by readZone (digit w i))
    have pos : r - 1 = (w.length : ℤ) - (i+1 : ℕ) := by dsimp [r]; omega
    rw [pos] at next
    have bound : t+1+w.length+2+w.length+1 ≤ (i+1)*fuel w := by
      rw [Nat.add_mul, Nat.one_mul]; dsimp only [t, fuel]; omega
    simpa only [Int.natCast_succ] using relax next bound

private def Result (w : List Bool) (t : ℕ) (P : Prop) :=
  ∃ u ≤ t, Halted (run M w u) ∧ ((run M w u).state = 1 ↔ P)
private theorem yes {w t z τ P} (h : At w t 1 z τ) (p : P) : Result w t P := by
  obtain ⟨u, hu, eq⟩ := h
  exact ⟨u, hu, Or.inl (congrArg Configuration.state eq), by simp [eq, p]⟩
private theorem no {w t z τ P} (h : At w t 2 z τ) (p : ¬P) : Result w t P := by
  obtain ⟨u, hu, eq⟩ := h
  exact ⟨u, hu, Or.inr (congrArg Configuration.state eq), by simp [eq, p]⟩

private def Agree (w : List Bool) (k i : ℕ) :=
  ∀ j : ℕ, i ≤ j → j < k → digit w j = digit w ((k : ℤ) + j)

private theorem compareRest {w : List Bool} {k : ℕ} (len : w.length = 2 * k) (r i t : ℕ)
    (remn : i + r = k) (h : At w t 7 i (paired w k i i)) :
    Result w (t + r * fuel w + 1) (Agree w k i) := by
  induction r generalizing i t with
  | zero =>
    have ik : i = k := by omega
    have done : At w (t+1) 1 i (paired w k i i) := by turn h, .stay, (by readZone (digit w i))
    simpa using yes done (show Agree w k i by intro j hj he; omega)
  | succ r ih =>
    let v := digit w i
    have pick : At w (t+1) (carry v) (i+1) (paired w k (i+1) i) := by
      dsimp [v]; paint h, 0, .right, (by readZone (digit w i))
    have reach := east (b := (k : ℤ)+i) pick (by dsimp [carry]; split <;> decide)
      (by omega) (by omega) (by intro x hx he; dsimp [carry]; split <;> readZone (digit w x))
    have cell : paired w k (i+1) i ((k : ℤ)+i) = rightTag (digit w ((k : ℤ)+i)) := by zones
    by_cases same : v = digit w ((k : ℤ)+i)
    · have used : At w (t+1+w.length+1) 10 ((k : ℤ)+i-1) (paired w k (i+1) (i+1)) := by
        paint reach, 7, .left, (by rw [cell, ← same]; cases v <;> rfl)
      have back := west (b := i) used (by decide) (by omega) (by omega)
        (by intro x hx he; readZone (digit w x))
      have again : At w (t+1+w.length+1+w.length+1) 7 (i+1) (paired w k (i+1) (i+1)) := by
        turn back, .right, (by readZone (digit w i))
      have resumed : At w (t+fuel w) 7 (i+1 : ℕ) (paired w k (i+1 : ℕ) (i+1 : ℕ)) := by
        push_cast; exact relax again (by dsimp [fuel]; omega)
      obtain ⟨u, hu, halt, ans⟩ := ih (i+1) (t+fuel w) (by omega) resumed
      refine ⟨u, ?_, halt, ans.trans ?_⟩
      · rw [Nat.succ_mul]; omega
      · constructor
        · intro rest j hj he
          rcases eq_or_lt_of_le hj with rfl | hj
          · exact same
          · exact rest j hj he
        · exact fun all j hj he => all j (by omega) he
    · have bad : At w (t+1+w.length+1) 2 ((k : ℤ)+i) (paired w k (i+1) i) := by
        turn reach, .stay, (by rw [cell]; cases hv : v <;> cases hd : digit w ((k : ℤ)+i) <;>
          first | rfl | exact False.elim (same (hv.trans hd.symm)))
      apply no (relax bad ?_)
      · exact fun all => same (all i le_rfl (by omega))
      · rw [Nat.succ_mul]; dsimp [fuel]; omega

private theorem square_iff {w : List Bool} {k : ℕ} (len : w.length = 2 * k) :
    (∃ v, w = v ++ v) ↔ Agree w k 0 := by
  constructor
  · rintro ⟨v, rfl⟩ j _ hj
    have hv : v.length = k := by simp at len; omega
    have cast : ((k : ℤ) + j).toNat = k + j := by omega
    simp [digit, cast, List.getElem?_append_left (show j < v.length by omega), hv,
      List.getElem?_append_right (show v.length ≤ k+j by omega)]
  · intro ha
    have halves : w.take k = w.drop k := by
      apply List.ext_getElem (by simp; omega)
      intro j h₁ h₂
      have hj : j < k := by simp at h₁; omega
      have e := ha j (by omega) hj
      have cast : ((k : ℤ) + j).toNat = k + j := by omega
      simpa [digit, cast, List.getElem?_eq_getElem (show j < w.length by omega),
        List.getElem?_eq_getElem (show k+j < w.length by omega)] using e
    exact ⟨w.take k, by conv_lhs => rw [← List.take_append_drop k w]; rw [← halves]⟩

/-- **Quadratic-time test for a whole-word square.** For every binary word $w$ of length $n$ on
an otherwise blank integer-indexed tape, this deterministic one-head machine halts within
$(n+2)(2n+4)$ steps. It accepts exactly if $w=v v$ for some bit list $v$, where juxtaposition
is concatenation in the original order and $v$ may be empty. All other inputs are rejected.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 6 (Fall 2016),
Exercise 1(b), p. 16 of Lecture 6 (PDF p. 117),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The decision machine, not a time bound, is posed as an exercise. The correctness and $(n+2)(2n+4)$
transition guarantee for this integer-indexed one-tape implementation are proved here. -/
theorem squareWordDecider_decidesWithin :
    DecidesWithin squareWordDecider {w | ∃ v, w = v ++ v} (fun n => (n + 2) * (2 * n + 4)) := by
  intro w
  let k := w.length / 2
  have hk : 2 * k ≤ w.length := by dsimp [k]; omega
  have split := tagged w k hk
  by_cases even : w.length = 2 * k
  · have rpos : (w.length : ℤ) - k = k := by omega
    rw [rpos] at split
    have start : At w (k*fuel w+1) 6 ((k : ℤ)-1) (splitTape w k k) := by
      turn split, .left, (by readZone (digit w k))
    have back := west (b := -1) start (by decide) (by omega) (by omega)
      (by intro x hx he; readZone (digit w x))
    have wake : At w (k*fuel w+1+w.length+1) 7 0 (splitTape w k k) := by
      turn back, .right, (by readZone (digit w (-1)))
    have beginCmp : At w ((k+1)*fuel w) 7 0 (paired w k 0 0) := by
      have bound : k*fuel w+1+w.length+1 ≤ (k+1)*fuel w := by
        rw [Nat.add_mul, Nat.one_mul]; dsimp only [fuel]; omega
      simpa [paired, splitTape] using relax wake bound
    obtain ⟨u, hu, halt, ans⟩ := compareRest even k 0 _ (by omega) beginCmp
    refine ⟨u, ?_, halt, ans.trans (square_iff even).symm⟩
    rw [← Nat.add_mul] at hu
    have he : k + 1 + k = w.length + 1 := by omega
    rw [he] at hu
    change u ≤ (w.length + 2) * fuel w
    rw [Nat.succ_mul (w.length + 1)]
    dsimp [fuel] at *; omega
  · have odd : w.length = 2 * k+1 := by dsimp [k] at *; omega
    have rpos : (w.length : ℤ) - k = k+1 := by omega
    rw [rpos] at split
    have left : At w (k*fuel w+1) 3 (k+1) (splitTape w (k+1) (k+1)) := by
      paint split, leftTag (digit w k), .right, (by readZone (digit w k))
    have last : At w (k*fuel w+2) 4 k (splitTape w (k+1) (k+1)) := by
      turn left, .left, (by readZone (digit w (k+1)))
    have bad : At w (k*fuel w+3) 2 k (splitTape w (k+1) (k+1)) := by
      turn last, .stay, (by readZone (digit w k))
    apply no (relax bad ?_)
    · rintro ⟨v, hv⟩; have hv' := congrArg List.length hv; simp at hv'; omega
    · change k * fuel w + 3 ≤ (w.length + 2) * fuel w
      have grow := Nat.mul_le_mul_right (fuel w) (show k ≤ w.length by omega)
      rw [Nat.add_mul]; dsimp [fuel] at *; omega

end CSLibExt.Computability.OneTapeMachine
