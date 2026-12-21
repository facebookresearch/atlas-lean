/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.TwoSAT.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Three-coordinate questions for two switching secrets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, in particular part (2), pp. 162–163.
The exercise asks for polynomially many questions using a coding construction. The explicit
separating-coordinate questions and direct finite decoder here are an alternative, not the
particular efficient list-decoder claimed by the book. -/

public section

namespace Cslib.CodingTheory.SecretQueries

open Cslib.Algorithms.SAT.TwoSAT Cslib.Logic.LegacyPL
variable {n : ℕ}

/-- **A branch-tagged coordinate test.**
The tag contains a branch bit, one of the $n$ payload positions, and a desired bit. A test
matters to a word only when its bit at the separately specified anchor matches the branch.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7(2), p. 163; this local test is a choice of question format here. -/
abbrev Tag (n : ℕ) := Bool × Fin n × Bool
private abbrev Word (n : ℕ) := Fin n → Bool
private abbrev Answers (n : ℕ) := Fin n → Tag n → Tag n → Bool
private def gate (i : Fin n) (u : Tag n) (x : Word n) := x i != u.1 || x u.2.1 == u.2.2

/-- **A fixed three-coordinate yes/no question.**
At an anchor $i$ conjoin two gated tests. For each test the answer must match its desired
bit if its branch is active. If neither branch is active, the question returns true. The
anchor and the two tests are fixed before receiving any oracle answer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, pp. 162–163;
the oracle answers yes/no questions about either secret. This specifies the whole family without
referring to a code. -/
@[expose] def ask (i : Fin n) (u v : Tag n) (x : Fin n → Bool) :=
  (x i != u.1 || x u.2.1 == u.2.2) && (x i != v.1 || x v.2.1 == v.2.2)

/-- **Exact question-index budget.**
There are $16n^3$ ordered indices for $n$-bit words. Repeated positions or functionally
identical questions can remain in the list.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7(2), p. 163; it asks for polynomially many questions. The concrete cubic count is derived here. -/
theorem budget (n : ℕ) : Fintype.card (Fin n × Tag n × Tag n) = 16 * n ^ 3 := by
  simp [Tag]; ring

/-- **Compatibility with adversarial switching.**
The two actual words may coincide. For every index the received bit may come from either
word, independently of which word supplied any earlier answer. This is a deterministic
promise, not a probabilistic channel assumption.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, pp. 162–163; this is the switching rule from the question applied to this fixed family. -/
@[expose] def Fits (a : Fin n → Tag n → Tag n → Bool) (x y : Fin n → Bool) : Prop :=
  ∀ i u v, a i u v = ask i u v x ∨ a i u v = ask i u v y

private abbrev matchBit (P : Bool → Word n) (u : Tag n) := P u.1 u.2.1 = u.2.2
private def OK (a : Answers n) (i : Fin n) (P : Bool → Word n) :=
  ∀ u v, a i u v = false → ¬ (matchBit P u ∧ matchBit P v)

private lemma gated (P : Bool → Word n) (x : Word n) (i : Fin n) (hx : P (x i) = x)
    {u : Tag n} (hu : matchBit P u) : gate i u x = true := by
  by_cases h : x i = u.1
  · have eq := congrFun hx u.2.1; rw [h] at eq; simp [gate, h, eq.symm.trans hu]
  · simp [gate, h]

private lemma tag_against (P : Bool → Word n) (i : Fin n) (x : Word n) (hn : P (x i) ≠ x) :
    ∃ u, matchBit P u ∧ gate i u x = false := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  exact ⟨(x i, j, P (x i) j), rfl, by simp [gate, Ne.symm hj]⟩

private lemma cover {a : Answers n} {x y : Word n} (hf : Fits a x y) {i : Fin n}
    {P : Bool → Word n} (hP : OK a i P) : P (x i) = x ∨ P (y i) = y := by
  by_contra! h; obtain ⟨u, hu, hx⟩ := tag_against P i x h.1
  obtain ⟨v, hv, hy⟩ := tag_against P i y h.2
  have ans := hf i u v; change a i u v = (gate i u x && gate i v x) ∨
    a i u v = (gate i u y && gate i v y) at ans
  exact hP u v (by simpa [hx, hy] using ans) ⟨hu, hv⟩

private lemma aligned (hn : 0 < n) (x y : Word n) :
    ∃ (i : Fin n) (P : Bool → Word n), P (x i) = x ∧ P (y i) = y ∧ ∀ b, P b = x ∨ P b = y := by
  by_cases h : x = y
  · subst y; exact ⟨⟨0, hn⟩, fun _ ↦ x, rfl, rfl, fun _ ↦ Or.inl rfl⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine ⟨i, fun b ↦ if b = x i then x else y, by simp, by simp [Ne.symm hi], fun b ↦ ?_⟩
    by_cases e : b = x i <;> simp [e]

private lemma actual_ok {a : Answers n} {x y : Word n} (hf : Fits a x y) (i : Fin n)
    (P : Bool → Word n) (hx : P (x i) = x) (hy : P (y i) = y) : OK a i P := by
  rintro u v hn ⟨hu, hv⟩; have H := hf i u v
  change a i u v = (gate i u x && gate i v x) ∨ a i u v = (gate i u y && gate i v y) at H
  simp [hn, gated P x i hx hu, gated P x i hx hv, gated P y i hy hu, gated P y i hy hv] at H

/-- **One question separates two disjoint pairs.**
If neither member of the first pair occurs in the second, some question evaluates to true
on both first words and false on both second words. Repetitions inside either pair are
allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7(2), p. 163;
this separation argument proves the distinguishing property of the three-coordinate questions used
here. -/
theorem separate (x y z w : Fin n → Bool) (h : ∀ p ∈ ({x, y} : Finset _), p ≠ z ∧ p ≠ w) :
    ∃ (i : Fin n) (u v : Tag n), ask i u v x = true ∧ ask i u v y = true ∧
      ask i u v z = false ∧ ask i u v w = false := by
  have hn : 0 < n := by
    by_contra! H; have hn : n = 0 := by omega
    subst n; exact (h x (by simp)).1 (Subsingleton.elim _ _)
  obtain ⟨i, P, hx, hy, hP⟩ := aligned hn x y
  have mem (b : Bool) : P b ∈ ({x, y} : Finset _) := by simpa using hP b
  obtain ⟨u, hu, hz⟩ := tag_against P i z (h _ (mem _) |>.1)
  obtain ⟨v, hv, hw⟩ := tag_against P i w (h _ (mem _) |>.2)
  refine ⟨i, u, v,?_⟩
  change (gate i u x && gate i v x) = true ∧ (gate i u y && gate i v y) = true ∧
    (gate i u z && gate i v z) = false ∧ (gate i u w && gate i v w) = false
  simp [gated P x i hx hu, gated P x i hx hv, gated P y i hy hu, gated P y i hy hv, hz, hw]

/-- **Every compatible pair hits every other compatible pair.**
For an arbitrary received transcript, any two explanations by pairs of words have a common
word. Thus selecting any feasible pair would itself give a sufficient list of size at most
two, though enumerating feasible pairs is unnecessary for the decoder below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, pp. 162–163;
this consequence for feasible pairs is proved for the specific nonadaptive questions constructed
here. -/
theorem feasible_hits (a : Fin n → Tag n → Tag n → Bool) (x y z w : Fin n → Bool)
    (hxy : Fits a x y) (hzw : Fits a z w) : x ∈ ({z, w} : Finset _) ∨ y ∈ ({z, w} : Finset _) := by
  by_contra! bad
  have E : x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w := by simpa [not_or, and_assoc] using bad
  obtain ⟨i, u, v, hx, hy, hz, hw⟩ := separate x y z w (by
    intro p hp; rcases (by simpa using hp : p = x ∨ p = y) with rfl | rfl <;> tauto)
  have H := hxy i u v; have K := hzw i u v; simp [hx, hy] at H; simp [hz, hw, H] at K

private def tags (n : ℕ) : List (Tag n) :=
  [false, true].product ((List.finRange n).product [false, true])
private lemma complete (u : Tag n) : u ∈ tags n := by
  obtain ⟨b, i, v⟩ := u; cases b <;> cases v <;> simp [tags]
private def var (b : Bool) (i : Fin n) : ℕ := if b then n + i.val else i.val
private lemma var_lt (b : Bool) (i : Fin n) : var b i < 2 * n := by cases b <;> simp [var] <;> omega
private def lit (u : Tag n) : ℕ × Bool := (var u.1 u.2.1, !u.2.2)

/-- **Two-literal constraints for one anchor.**
Use $2n$ Boolean variables, one bit for each position in each proposed word. For every
negative reply forbid the simultaneous assignment of the two tagged values. Positive
replies add no constraint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7(2), p. 163;
the exercise points to a coding construction. This width-two constraint decoder is derived here
for the tagged questions instead. -/
def constraints (a : Fin n → Tag n → Tag n → Bool) (i : Fin n) : CNF :=
  (((tags n).product (tags n)).filter fun (u, v) ↦ !(a i u v)).map fun (u, v) ↦ [lit u, lit v]

private lemma model_iff (a : Answers n) (i : Fin n) (σ : ℕ → Bool) :
    (constraints a i).Satisfies σ ↔ OK a i (fun b j ↦ σ (var b j)) := by
  have H (u v : Tag n) : CNFClause.Satisfies σ [lit u, lit v] ↔
      ¬ (σ (var u.1 u.2.1) = u.2.2 ∧ σ (var v.1 v.2.1) = v.2.2) := by
    simp only [CNFClause.satisfies_cons, CNFClause.satisfies_nil, or_false,
      CNFLiteral.satisfies_def, lit]; cases u.2.2 <;> cases v.2.2 <;> cases σ (var u.1 u.2.1) <;>
        cases σ (var v.1 v.2.1) <;> decide
  constructor
  · intro h u v ha; apply (H u v).mp; apply h; apply List.mem_map.mpr
    exact ⟨(u, v), List.mem_filter.mpr
      ⟨List.mem_product.mpr ⟨complete _, complete _⟩, by simp [ha]⟩, rfl⟩
  · intro h C hC; obtain ⟨⟨u, v⟩, hm, rfl⟩ := List.mem_map.mp hC
    apply (H u v).mpr; apply h; simpa using (List.mem_filter.mp hm).2

/-- **Size and width of the compiled formula.**
At an anchor there are at most $16n^2$ negative replies to convert into binary clauses.
Each literal uses a variable number strictly below $2n$, including when tags repeat.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7(2), p. 163;
the clause and variable bounds are for this reconstruction, not counts stated in the source. -/
theorem size (a : Fin n → Tag n → Tag n → Bool) (i : Fin n) : IsTwoCNF (constraints a i) ∧
    (constraints a i).length ≤ 16 * n ^ 2 ∧ ∀ C ∈ constraints a i, ∀ z ∈ C, z.1 < 2 * n := by
  have len : (tags n).length = 4 * n := by
    unfold tags; rw [show ∀ (p : List Bool) (q : List (Fin n × Bool)), (p.product q).length =
      p.length * q.length from List.length_product,
      show ((List.finRange n).product [false, true]).length = _ from List.length_product ..]
    simp; ring
  refine ⟨?_, ?_, ?_⟩
  · intro C hC; obtain ⟨⟨u, v⟩, _, rfl⟩ := List.mem_map.mp hC; exact le_rfl
  · rw [constraints, List.length_map]; apply List.length_filter_le .. |>.trans
    have e := List.length_product (tags n) (tags n)
    change ((tags n).product (tags n)).length = _ at e; rw [e, len]; nlinarith
  · intro C hC z hz; obtain ⟨⟨u, v⟩, _, rfl⟩ := List.mem_map.mp hC
    rcases (by simpa using hz : z = lit u ∨ z = lit v) with rfl | rfl <;> exact var_lt _ _

private def extend (P : Bool → Word n) (j : ℕ) : Bool :=
  if h : j < n then P false ⟨j, h⟩ else if h' : j - n < n then P true ⟨j - n, h'⟩ else false
private lemma ext_var (P : Bool → Word n) (b : Bool) (i : Fin n) : extend P (var b i) = P b i := by
  cases b <;> simp [var, extend, i.isLt]
private lemma exists_anchor {a : Answers n} {x y : Word n} (ha : Fits a x y) (hn : 0 < n) :
    ∃ i, CNFSat (constraints a i) := by
  obtain ⟨i, P, hx, hy, _⟩ := aligned hn x y
  refine ⟨i, cnfSat_iff_exists_satisfies.mpr ⟨extend P, (model_iff ..).mpr ?_⟩⟩
  simpa only [ext_var] using actual_ok ha i P hx hy

private def unit (φ : CNF) (k : ℕ) (b : Bool) : CNF := [(k, b)] :: φ
private lemma unit_two {φ : CNF} (h : IsTwoCNF φ) (k : ℕ) (b : Bool) : IsTwoCNF (unit φ k b) := by
  intro C hC; rcases List.mem_cons.mp hC with E | E
  · subst C; exact (by decide : 1 ≤ 2)
  · exact h _ E
private lemma unit_model (φ : CNF) (k : ℕ) (b : Bool) (σ : ℕ → Bool) :
    (unit φ k b).Satisfies σ ↔ σ k = b ∧ φ.Satisfies σ := by
  rw [unit, CNF.satisfies_cons, CNFClause.satisfies_cons]; simp

-- Descend through the variable indices. Keep false whenever that unit restriction is SAT.
private def pin (φ : CNF) : ℕ → (ℕ → Bool) × ℕ × ℕ
  | 0 => (fun _ ↦ false, 0, 0)
  | k + 1 => let b := !decide2SAT (unit φ k false)
           let r := pin (unit φ k b) k
           (fun j ↦ if j = k then b else r.1 j, r.2.1 + 1, max (unit φ k false).length r.2.2)
private lemma pin_spec (φ : CNF) (k : ℕ) (h : IsTwoCNF φ) (sat : CNFSat φ) :
    ∃ σ, φ.Satisfies σ ∧ ∀ j < k, σ j = (pin φ k).1 j := by
  induction k generalizing φ with
  | zero => obtain ⟨σ, hσ⟩ := cnfSat_iff_exists_satisfies.mp sat; exact ⟨σ, hσ, by simp⟩
  | succ k ih =>
    let b := !decide2SAT (unit φ k false)
    have E := decide2SAT_eq_true_iff (unit_two h k false)
    have sat' : CNFSat (unit φ k b) := by
      cases H : decide2SAT (unit φ k false)
      · obtain ⟨σ, hσ⟩ := cnfSat_iff_exists_satisfies.mp sat
        have hb : σ k ≠ false := fun hf ↦ Bool.false_ne_true (H.symm.trans (E.mpr
          (cnfSat_iff_exists_satisfies.mpr
          ⟨σ, (unit_model ..).mpr ⟨hf, hσ⟩⟩)))
        exact cnfSat_iff_exists_satisfies.mpr
          ⟨σ, (unit_model ..).mpr ⟨by simpa [b, H] using hb, hσ⟩⟩
      · simpa [b, H] using E.mp H
    obtain ⟨σ, hσ, hr⟩ := ih (unit φ k b) (unit_two h k b) sat'
    obtain ⟨hb, hφ⟩ := (unit_model ..).mp hσ; refine ⟨σ, hφ, fun j hj ↦ ?_⟩
    by_cases e : j = k
    · subst j; simpa [pin, b] using hb
    · simpa [pin, e, b] using hr j (by omega)
private lemma pin_cost (φ : CNF) (k : ℕ) : (pin φ k).2.1 = k := by
  induction k generalizing φ with | zero => rfl | succ k ih => simp [pin, ih]

private lemma peak (φ : CNF) (k : ℕ) : (pin φ k).2.2 ≤ φ.length + k := by
  induction k generalizing φ with
  | zero => simp [pin]
  | succ k ih =>
    simp only [pin, max_le_iff]; constructor
    · simp [unit]
    · exact (ih _).trans_eq (by simp [unit]; omega)

/-- **Bit-fixing search for a model at a chosen anchor.**
Starting from `constraints a i`, treat the variables $2n-1,\dots,0$ in turn: add the unit clause
setting the variable to false if the 2-SAT decision procedure reports the formula with that
clause satisfiable, and the unit clause setting it to true otherwise. Return the resulting
assignment (false at every variable $\ge 2n$), the number of 2-SAT decision calls made, and the
largest clause count of a formula passed to the decision procedure ($0$ if there is none).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7(2), p. 163;
this additional reconstruction budget is specific to the width-two reduction given here. -/
def recover (a : Fin n → Tag n → Tag n → Bool) (i : Fin n) : (ℕ → Bool) × ℕ × ℕ :=
  pin (constraints a i) (2 * n)

/-- **Number and maximum size of the restricted instances.**
For each anchor, the second and third readouts of `recover` record the number of calls and
the peak clause count. Both bounds also apply to an unsatisfiable initial instance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7(2), p. 163;
these are counts of the local decision-to-search subroutine, not claims about CPU time. -/
theorem recovery_cost (a : Fin n → Tag n → Tag n → Bool) (i : Fin n) :
    (recover a i).2.1 = 2 * n ∧ (recover a i).2.2 ≤ 16 * n ^ 2 + 2 * n :=
  ⟨pin_cost .., (peak ..).trans (Nat.add_le_add_right (size a i).2.1 _)⟩

private def locate (a : Answers n) : List (Fin n) → Option (Fin n) × ℕ
  | [] => (none, 0)
  | i :: rest => if decide2SAT (constraints a i) then (some i, 1) else
      let r := locate a rest; (r.1, r.2 + 1)

private lemma located (a : Answers n) (is : List (Fin n)) : (locate a is).2 ≤ is.length ∧
    (∀ i, (locate a is).1 = some i → CNFSat (constraints a i)) ∧
    ((locate a is).1 = none → ∀ i ∈ is, ¬ CNFSat (constraints a i)) := by
  induction is with
  | nil => simp [locate]
  | cons i is ih =>
    have E := decide2SAT_eq_true_iff (size a i).1
    cases H : decide2SAT (constraints a i)
    · have hn : ¬ CNFSat (constraints a i) := fun hs ↦ Bool.false_ne_true (H.symm.trans (E.mpr hs))
      simpa [locate, H, hn] using ih
    · simp [locate, H, E.mp H]

/-- **Reconstruction without listing the possible secrets.**
Given the full fixed transcript, scan the $n$ anchors for a satisfiable binary formula.
At the first such anchor, obtain its $2n$ bits by successively fixing a variable and testing
2-SAT, then read off the two words. Return their set and the number of 2-SAT decisions.
If no anchor gives a satisfiable formula, return the singleton of the all-false word and the
number of 2-SAT decisions made by the scan.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7(2), p. 163;
this reconstruction uses a binary constraint reduction, not the list-decoding algorithm mentioned
in Part (1). -/
def decode (a : Fin n → Tag n → Tag n → Bool) : Finset (Fin n → Bool) × ℕ :=
  let r := locate a (List.finRange n)
  match r.1 with
  | none => ({fun _ ↦ false}, r.2)
  | some i => let z := recover a i
              ({fun j ↦ z.1 (var false j), fun j ↦ z.1 (var true j)}, r.2 + z.2.1)

/-- **Output list and decision budget.**
For every transcript the decoder outputs at most two words and uses at most $3n$ calls to
the merged 2-SAT solver. If the transcript switches arbitrarily between words $x,y$, at
least one of them belongs to that same list. This includes $x=y$ and dimension zero. The
budgets count fixed questions and decision calls, not machine instructions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7(2), pp. 162–163;
the book asks for polynomially many questions and notes a list of two can suffice. This proves
the list bound for the explicit tagged family, whose $16n^3$ questions `budget` counts, with a
separate decision-call bound. -/
theorem reconstruct (a : Fin n → Tag n → Tag n → Bool) :
    (decode a).1.card ≤ 2 ∧ (decode a).2 ≤ 3 * n ∧
    ∀ x y, Fits a x y → x ∈ (decode a).1 ∨ y ∈ (decode a).1 := by
  obtain ⟨hc, yes, no⟩ := located a (List.finRange n); rw [List.length_finRange] at hc
  simp only [decode]; cases H : (locate a (List.finRange n)).1 with
  | none =>
    refine ⟨by simp, by dsimp; omega, fun x y ha ↦ ?_⟩
    by_cases hn : 0 < n
    · obtain ⟨i, hi⟩ := exists_anchor ha hn; exact (no H i (by simp) hi).elim
    · have hz : n = 0 := by omega
      subst n; left; exact Finset.mem_singleton.mpr (Subsingleton.elim ..)
  | some i =>
    let φ := constraints a i
    obtain ⟨σ, hm, hσ⟩ := pin_spec φ (2 * n) (size a i).1 (yes i H)
    let P (b : Bool) (j : Fin n) := (pin φ (2 * n)).1 (var b j)
    have hP : OK a i P := by
      have eq : P = fun b j ↦ σ (var b j) := funext fun b ↦ funext fun j ↦ (hσ _ (var_lt b j)).symm
      rw [eq]; exact (model_iff ..).mp hm
    refine ⟨Finset.card_le_two, ?_, fun x y ha ↦ ?_⟩
    · dsimp only; rw [(recovery_cost a i).1]; omega
    · change x ∈ ({P false, P true} : Finset _) ∨ y ∈ ({P false, P true} : Finset _)
      rcases cover ha hP with hx | hy
      · left; cases h : x i <;> simp [h] at hx <;> simp [← hx]
      · right; cases h : y i <;> simp [h] at hy <;> simp [← hy]

/-- **Why a list can be necessary even with every question available.**
With three distinct possible words, taking the majority of their responses to each question
makes a transcript compatible with each of their three pairs. No single word hits all
three pairs. This applies to arbitrary question families, not just coordinate tests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, pp. 162–163;
the preamble notes the obstruction to guaranteed identification. The majority-vote transcript is
the argument of N. Alon, V. Guruswami, T. Kaufman and M. Sudan, *Guessing secrets efficiently via
list decoding* (§2), the solution that the book's chapter notes cite for this problem. -/
theorem singleton_obstruction {Q W : Type*} (query : Q → W → Bool) (x y z : W)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a : Q → Bool, (∀ q, (a q = query q x ∨ a q = query q y) ∧
      (a q = query q x ∨ a q = query q z) ∧ (a q = query q y ∨ a q = query q z)) ∧
      ¬ ∃ w, (w = x ∨ w = y) ∧ (w = x ∨ w = z) ∧ (w = y ∨ w = z) := by
  refine ⟨fun q ↦ if query q x = query q y then query q x else query q z, ?_, ?_⟩
  · intro q; dsimp only; cases query q x <;> cases query q y <;> cases query q z <;> decide
  · rintro ⟨w, h⟩; rcases h with ⟨h1, h2, h3⟩; rcases h1 with rfl | rfl <;> tauto

end Cslib.CodingTheory.SecretQueries
