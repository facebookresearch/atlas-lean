/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# A unique losing completion in Twyst-off

**Completing two positive end-prefix stacks.**
For natural $a,b>0$, precisely one natural $c$ makes the ordered row $(a,b,c)$ a loss for the
next player. This completion is at most $a+b+\min(a,b)+1$ and can be zero. An emptied middle
stack merges its neighbors; the game does not split into independent components.

Source: A. Meadows and B. Putman, [*A New Twist on Wythoff's Game*](https://arxiv.org/pdf/1606.06819v1),
arXiv:1606.06819v1 (22 June 2016), §2, Theorems 1–3, pp. 4–5.
-/

public section

namespace MathlibExt.GameTheory.TwystOff

/-- **Contract a row of stacks.**
For an ordered finite list of natural sizes, discard zeros at the ends. At an internal zero,
combine its neighbors into one stack of their total size and continue until no zero remains.
The empty list represents a finished game.

Source: A. Meadows and B. Putman, [*A New Twist on Wythoff's Game*](https://arxiv.org/pdf/1606.06819v1),
arXiv:1606.06819v1 (22 June 2016), §1, pp. 3–4, contraction. -/
def contract : List ℕ → List ℕ
  | [] => []
  | 0 :: s => contract s
  | [a + 1] => [a + 1]
  | [a + 1, 0] => [a + 1]
  | (a + 1) :: 0 :: b :: s => contract ((a + 1 + b) :: s)
  | (a + 1) :: (b + 1) :: s => (a + 1) :: contract ((b + 1) :: s)
termination_by s => s.length

private theorem sum_contract (s : List ℕ) : (contract s).sum = s.sum := by
  fun_induction contract <;> simp_all [List.sum_cons, Nat.add_assoc]

private def front : List ℕ → List (List ℕ)
  | [] => []
  | a :: s => (List.range a).map (· :: s)

private def pairs : List ℕ → List (List ℕ)
  | a :: b :: s => ((List.range (min a b)).map (fun j => (a - (j + 1)) :: (b - (j + 1)) :: s)) ++
      (pairs (b :: s)).map (a :: ·)
  | _ => []

/-- **Legal successor rows.**
Given a contracted finite row $S$ of positive natural stack sizes (possibly empty), remove a
positive amount from either end, or the same positive amount from two adjacent stacks without
exceeding either size. Contract the result. The list enumerates all such successors, possibly
with repetitions; a single internal stack cannot be reduced on its own.

Source: A. Meadows and B. Putman, [*A New Twist on Wythoff's Game*](https://arxiv.org/pdf/1606.06819v1),
arXiv:1606.06819v1 (22 June 2016), §1, pp. 3–4. -/
def options (s : List ℕ) : List (List ℕ) :=
  (front s ++ (front s.reverse).map List.reverse ++ pairs s).map contract

private theorem front_lt {s q : List ℕ} (hq : q ∈ front s) : q.sum < s.sum := by
  cases s with
  | nil => simp [front] at hq
  | cons a l =>
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have := List.mem_range.mp hj; simp only [List.sum_cons]; omega

private theorem pairs_lt (s q : List ℕ) (hq : q ∈ pairs s) : q.sum < s.sum := by
  match s with
  | [] | [_] => simp [pairs] at hq
  | a :: b :: l =>
    rw [pairs, List.mem_append] at hq
    rcases hq with h | h <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    · have := List.mem_range.mp hj; simp only [List.sum_cons]; omega
    · have := pairs_lt (b :: l) j hj; simp only [List.sum_cons] at *; omega
termination_by s.length

private theorem option_lt {s q : List ℕ} (h : q ∈ options s) : q.sum < s.sum := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  rw [sum_contract]
  rcases List.mem_append.mp hr with h | h
  · rcases List.mem_append.mp h with h | h
    · exact front_lt h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      simpa only [List.sum_reverse] using front_lt hu
  · exact pairs_lt _ _ h

/-- **Normal-play loss on a contracted row.**
For an ordered finite row $S$ of positive natural sizes (or the empty row), the next player
loses precisely if every legal successor is winning for its mover. In particular a row with
no successor loses. Use contraction first on an input containing zeros.

Source: A. Meadows and B. Putman, [*A New Twist on Wythoff's Game*](https://arxiv.org/pdf/1606.06819v1),
arXiv:1606.06819v1 (22 June 2016), §§1–2; termination follows here by counting tiles. -/
def loses (s : List ℕ) : Bool :=
  (options s).attach.all (fun q => !loses q.val)
termination_by s.sum
decreasing_by exact option_lt q.property

private theorem loss_iff (s : List ℕ) : loses s = true ↔ ∀ q ∈ options s, loses q ≠ true := by
  rw [loses.eq_1]; simp

/-- **Outcome of an ordered triple allowing zero stacks.**
For natural $a,b,c$, the predicate says that the first player loses after contracting the row
$(a,b,c)$. In particular $c=0$ drops the right endpoint, whereas $b=0$ combines the outside
stacks. No ordering by size is imposed.

Source: A. Meadows and B. Putman, [*A New Twist on Wythoff's Game*](https://arxiv.org/pdf/1606.06819v1),
arXiv:1606.06819v1 (22 June 2016), §§1–2, including the boundary convention of Theorem 3. -/
def TripleP (a b c : ℕ) := loses (contract [a, b, c]) = true

private theorem cut_last (s : List ℕ) {z c : ℕ} (h : z < c) :
    contract (s ++ [z]) ∈ options (s ++ [c]) := by
  apply List.mem_map.mpr; refine ⟨_, List.mem_append_left _ (List.mem_append_right _ ?_), rfl⟩
  apply List.mem_map.mpr; refine ⟨z :: s.reverse, ?_, by simp⟩
  simp [List.reverse_append, front, h]

private theorem right_move (a b c z : ℕ) (h : z < c) :
    contract [a, b, z] ∈ options (contract [a, b, c]) := by
  cases c with
  | zero => omega
  | succ c =>
    cases b with
    | zero =>
      have e (k : ℕ) : contract [a, 0, k] = contract [a + k] := by
        cases a <;> cases k <;> simp [contract, Nat.succ_add]
      rw [e, e, show contract [a + (c + 1)] = [a + (c + 1)] by rw [Nat.add_succ, contract]]
      exact cut_last [] (Nat.add_lt_add_left h a)
    | succ b =>
      cases a with
      | zero => simpa [contract] using cut_last [b + 1] h
      | succ a => simpa [contract] using cut_last [a + 1, b + 1] h

private theorem unique_end {a b c d : ℕ} (hc : TripleP a b c) (hd : TripleP a b d) : c = d := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · exact (loss_iff _).mp hd _ (right_move a b d c h) hc
  · exact (loss_iff _).mp hc _ (right_move a b c d h) hd

private theorem triple_moves (a b c : ℕ) (q : List ℕ) : q ∈ options [a, b, c] ↔
    (∃ x < a, contract [x, b, c] = q) ∨ (∃ z < c, contract [a, b, z] = q) ∨
    (∃ i < min a b, contract [a - (i + 1), b - (i + 1), c] = q) ∨
    (∃ i < min b c, contract [a, b - (i + 1), c - (i + 1)] = q) := by
  simp [options, front, pairs, List.map_append, List.map_map, Function.comp_def]

private theorem positive_row {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    contract [a, b, c] = [a, b, c] := by
  cases a <;> cases b <;> cases c <;> simp_all [contract]

private abbrev Tags (a b : ℕ) := Sum (Fin a) (Sum (Fin (min a b)) (Fin b))

-- For positive c, each move other than a cut of the right endpoint has one of d tags.
-- A tag fixes a new two-stack prefix and either keeps c or subtracts a fixed legal amount.
private def WinsBy (a b c : ℕ) : Tags a b → Prop
  | .inl x => TripleP x.val b c
  | .inr (.inl i) => TripleP (a - (i.val + 1)) (b - (i.val + 1)) c
  | .inr (.inr i) => i.val < c ∧ TripleP a (b - (i.val + 1)) (c - (i.val + 1))

private theorem tag_injective {a b c e : ℕ} (tag : Tags a b) (hc : WinsBy a b c tag)
    (he : WinsBy a b e tag) : c = e := by
  rcases tag with x | (i | i)
  · exact unique_end hc he
  · exact unique_end hc he
  · obtain ⟨lc, pc⟩ := hc; obtain ⟨le, pe⟩ := he
    have := unique_end pc pe; omega

/-- **Every positive two-stack prefix has one losing completion.**
Fix natural $a,b>0$. Exactly one natural $c$, including the possibility $c=0$, makes the
ordered triple $(a,b,c)$ losing in normal Twyst-off. This $c$ is at most $a+b+\min(a,b)+1$.
Uniqueness holds among all natural end sizes, not just up to the bound.

Source: A. Meadows and B. Putman, [*A New Twist on Wythoff's Game*](https://arxiv.org/pdf/1606.06819v1),
arXiv:1606.06819v1 (22 June 2016), §2, Theorem 3, p. 5. -/
theorem unique_losing_completion (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ c ≤ a + b + min a b + 1, TripleP a b c ∧ ∀ e, TripleP a b e → e = c := by
  classical
  let d := a + b + min a b
  suffices H : ∃ c ≤ d + 1, TripleP a b c by
    obtain ⟨c, hc, pc⟩ := H
    exact ⟨c, hc, pc, fun _ pe => unique_end pe pc⟩
  by_contra! bad
  have tags (j : Fin (d + 1)) : ∃ tag, WinsBy a b (j.val + 1) tag := by
    let c := j.val + 1
    have npos := bad c (by dsimp [c]; omega)
    unfold TripleP at npos
    rw [positive_row ha hb (by dsimp [c]; omega), loss_iff] at npos
    push Not at npos
    obtain ⟨q, move, pq⟩ := npos
    rcases (triple_moves a b c q).mp move with
      ⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨.inl ⟨x, hx⟩, pq⟩
    · exact (bad z (by dsimp [c] at hz; omega) pq).elim
    · exact ⟨.inr (.inl ⟨i, hi⟩), pq⟩
    · exact ⟨.inr (.inr ⟨i, by omega⟩), (lt_min_iff.mp hi).2, pq⟩
  choose tag hit using tags
  have inj : Function.Injective tag := by
    intro i j he
    have hi := hit i; rw [he] at hi
    exact Fin.ext (by have := tag_injective _ hi (hit j); omega)
  have impossible := Fintype.card_le_of_injective _ inj
  simp only [Tags, Fintype.card_fin, Fintype.card_sum] at impossible
  dsimp [d] at impossible; omega

-- Orient the target next to a named right end, without assuming a symmetry of outcomes.
private def row (rev : Bool) (a b c : ℕ) := if rev then contract [c, b, a] else contract [a, b, c]

private theorem cut_first (s : List ℕ) {z c : ℕ} (h : z < c) :
    contract (z :: s) ∈ options (c :: s) := by
  apply List.mem_map.mpr; refine ⟨_, List.mem_append_left _ (List.mem_append_left _ ?_), rfl⟩
  simp [front, h]

private theorem left_move (a b c z : ℕ) (h : z < a) :
    contract [z, b, c] ∈ options (contract [a, b, c]) := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero =>
      have E (k : ℕ) : contract [k, 0, c] = contract [k + c] := by
        cases k <;> cases c <;> simp [contract, Nat.succ_add]
      rw [E, E, show contract [a + 1 + c] = [a + 1 + c] by rw [Nat.succ_add, contract]]
      exact cut_first [] (Nat.add_lt_add_right h c)
    | succ b =>
      cases c with
      | zero => cases z <;> simpa [contract] using cut_first [b + 1] h
      | succ c => simpa [contract] using cut_first [b + 1, c + 1] h

private theorem end_cut (f : Bool) (a b : ℕ) {z c : ℕ} (h : z < c) :
    row f a b z ∈ options (row f a b c) := by
  cases f <;> first | exact right_move a b c z h | exact left_move c b a z h

private theorem pair_raw (a b i : ℕ) (s : List ℕ) (hi : i < min a b) :
    (a - (i + 1)) :: (b - (i + 1)) :: s ∈ pairs (a :: b :: s) := by
  rw [pairs]; exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

private theorem end_pair (f : Bool) (a b c i : ℕ) (hi : i < min b c) :
    row f a (b - (i + 1)) (c - (i + 1)) ∈ options (row f a b c) := by
  have hbc := lt_min_iff.mp hi
  have raw (s t : List ℕ) (h : t ∈ pairs s) : contract t ∈ options s :=
    List.mem_map.mpr ⟨_, List.mem_append_right _ h, rfl⟩
  have trail (u v : ℕ) : contract [u, v, 0] = contract [u, v] := by
    cases u <;> cases v <;> simp [contract]
  cases a with
  | zero =>
    have norm (u v : ℕ) (hu : 0 < u) (hv : 0 < v) : contract [u, v] = [u, v] := by
      cases u <;> cases v <;> simp_all [contract]
    cases f <;> simp only [row, Bool.false_eq_true, ↓reduceIte, contract.eq_2, trail]
    · rw [norm b c (by omega) (by omega)]; exact raw _ _ (pair_raw _ _ _ [] hi)
    · rw [norm c b (by omega) (by omega)]; exact raw _ _ (pair_raw _ _ _ [] (by omega))
  | succ a =>
    cases f <;> simp only [row, Bool.false_eq_true, ↓reduceIte]
    · rw [positive_row (by omega) (by omega) (by omega)]
      exact (triple_moves ..).mpr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
    · rw [positive_row (by omega) (by omega) (by omega)]
      exact (triple_moves ..).mpr (Or.inr (Or.inr (Or.inl ⟨i, by omega, rfl⟩)))

private theorem beats {s t : List ℕ} (h : t ∈ options s) (p : loses t = true) : loses s ≠ true :=
  fun q => (loss_iff _).mp q _ h p

private theorem palindrome (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ends : ∀ f x, x < a → loses (row f x b a) ≠ true)
    (pairs' : ∀ f i, i < min a b → loses (row f (a - (i + 1)) (b - (i + 1)) a) ≠ true) :
    TripleP a b a := by
  unfold TripleP; rw [positive_row ha hb ha, loss_iff]
  intro q h
  rcases (triple_moves ..).mp h with ⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ends false x hx
  · exact ends true z hz
  · exact pairs' false i hi
  · exact pairs' true i (by omega)

private theorem pal_row (f : Bool) {a b : ℕ} (p : TripleP a b a) : loses (row f a b a) = true := by
  cases f <;> exact p

/-- **Three equal stacks lose.**
For every natural $a$, including zero, normal-play Twyst-off on the ordered triple $(a,a,a)$
is a loss for the starter after contraction.

Source: A. Meadows and B. Putman, [*A New Twist on Wythoff's Game*](https://arxiv.org/pdf/1606.06819v1),
arXiv:1606.06819v1 (22 June 2016), §2, Theorem 1, p. 4. -/
theorem three_equal (a : ℕ) : TripleP a a a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases hz : a = 0
    · subst a; unfold TripleP; decide +kernel
    apply palindrome a a (by omega) (by omega)
    · intro f x hx
      have m := end_pair f x a a (a - x - 1) (by omega)
      rw [show a - (a - x - 1 + 1) = x by omega] at m
      exact beats m (pal_row f (ih x hx))
    · intro f i hi
      have lt : a - (i + 1) < a := by omega
      exact beats (end_cut f _ _ lt) (pal_row f (ih _ lt))

private theorem unit_ends (m : ℕ) (hm : 4 ≤ m) : TripleP 1 m 1 := by
  have reply (f : Bool) (b : ℕ) (hb : 2 < b) : loses (row f 0 b 1) ≠ true := by
    have rev : row f 0 b 1 = row (!f) 0 1 b := by
      cases f <;> cases b <;> simp [row, contract]
    rw [rev]; apply beats (end_cut (!f) 0 1 hb)
    cases f <;> unfold row <;> decide +kernel
  apply palindrome 1 m (by decide) (by omega)
  · intro f x hx; obtain rfl : x = 0 := by omega
    exact reply f _ (by omega)
  · intro f i hi; obtain rfl : i = 0 := by omega
    exact reply f _ (by omega)

/-- **One extra middle tile with equal ends.**
For every natural $a\ge3$, the starter loses on $(a,a+1,a)$ under the normal Twyst-off rules
with contraction. The bound on $a$ is necessary: the three smaller values give winning rows.

Source: A. Meadows and B. Putman, [*A New Twist on Wythoff's Game*](https://arxiv.org/pdf/1606.06819v1),
arXiv:1606.06819v1 (22 June 2016), §2, Theorem 2, pp. 4–5. -/
theorem extra_middle (a : ℕ) (ha : 3 ≤ a) : TripleP a (a + 1) a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    apply palindrome a (a + 1) (by omega) (by omega)
    · intro f x hx
      by_cases small : x < 3
      · interval_cases x
        · have m := end_pair f 0 (a + 1) a (a - 2) (by omega)
          rw [show a + 1 - (a - 2 + 1) = 2 by omega, show a - (a - 2 + 1) = 1 by omega] at m
          apply beats m; cases f <;> unfold row <;> decide +kernel
        · exact beats (end_cut f 1 (a + 1) hx) (pal_row f (unit_ends _ (by omega)))
        · have m := end_pair f 2 (a + 1) a (a - 1) (by omega)
          rw [show a + 1 - (a - 1 + 1) = 1 by omega, show a - (a - 1 + 1) = 0 by omega] at m
          apply beats m; cases f <;> unfold row <;> decide +kernel
      · have m := end_pair f x (a + 1) a (a - x - 1) (by omega)
        rw [show a + 1 - (a - x - 1 + 1) = x + 1 by omega,
          show a - (a - x - 1 + 1) = x by omega] at m
        exact beats m (pal_row f (ih x hx (by omega)))
    · intro f i hi
      let x := a - (i + 1)
      have hx : x < a := by dsimp [x]; omega
      change loses (row f x _ a) ≠ true
      rw [show a + 1 - (i + 1) = x + 1 by dsimp [x]; omega]
      by_cases small : x < 3
      · interval_cases x
        · apply beats (end_cut f 0 1 (by omega : 2 < a)); cases f <;> unfold row <;> decide +kernel
        · apply beats (end_cut f 1 2 (by omega : 0 < a)); cases f <;> unfold row <;> decide +kernel
        · apply beats (end_cut f 2 3 (by omega : 1 < a)); cases f <;> unfold row <;> decide +kernel
      · exact beats (end_cut f x (x + 1) hx) (pal_row f (ih x hx (by omega)))

end MathlibExt.GameTheory.TwystOff
