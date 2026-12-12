/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA

/-! # Strict surplus in an ordered pair of unary blocks -/

@[expose] public section

namespace StrictBlockSurplus

/-- **Ordered blocks with a strictly longer zero run.**
A word belongs to this binary language if it consists of $m$ zeros followed by $n$ ones with
$n<m$. A positive all-zero word qualifies; the empty word, equal-length blocks and words with
a zero after a one do not.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.9.1, fourth example, p. 72, specifies the ordered strict-inequality language
and proves its nonregularity. Here false and true represent zero and one respectively. -/
def lang : Language Bool :=
  {w | ∃ m n : ℕ, n < m ∧ w = List.replicate m false ++ List.replicate n true}

/-- **Two counter phases for all right continuations.**
Before any one is read, the left state stores the number of zeros seen. Each zero adds one;
the first one switches to a right state and spends one unit of credit. A right state counts
down on ones, with natural subtraction truncated at zero. A zero in this phase kills the run
by setting credit to zero. Both phases accept exactly when their credit is positive. This is
an infinite-state deterministic recognizer, not a witness of regularity.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.9.1, fourth example, p. 72, describes acceptance by relative lengths of two
ordered blocks. This deterministic state representation of the continuation languages is
constructed here; the source uses pumping. -/
def counter : DFA Bool (Sum ℕ ℕ) where
  start := .inl 0
  step q b := match q, b with
    | .inl m, false => .inl (m+1)
    | .inl m, true => .inr (m-1)
    | .inr d, true => .inr (d-1)
    | .inr _, false => .inr 0
  accept := {q | match q with | .inl m | .inr m => 0 < m}

private theorem left_zeros (m k : ℕ) :
    counter.evalFrom (.inl m) (List.replicate k false) = .inl (m+k) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,DFA.evalFrom_cons]
    change counter.evalFrom (.inl (m+1)) _ = _
    rw [ih]; congr 1; omega

private theorem right_ones (m k : ℕ) :
    counter.evalFrom (.inr m) (List.replicate k true) = .inr (m-k) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,DFA.evalFrom_cons]
    change counter.evalFrom (.inr (m-1)) _ = _
    rw [ih]; congr 1; omega

private theorem left_ones (m k : ℕ) :
    counter.evalFrom (.inl m) (List.replicate (k+1) true) = .inr (m-(k+1)) := by
  rw [List.replicate_succ,DFA.evalFrom_cons]
  change counter.evalFrom (.inr (m-1)) _ = _
  rw [right_ones]; congr 1; omega

private def Invariant (w : List Bool) : Sum ℕ ℕ → Prop
  | .inl m => w = List.replicate m false
  | .inr d => d = 0 ∨ ∃ m n, w = List.replicate m false ++ List.replicate n true ∧ d = m-n

private theorem inv (w : List Bool) : Invariant w (counter.eval w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [DFA.eval_append_singleton]
    cases h : counter.eval w with
    | inl m =>
      rw [h] at ih
      have he : w = List.replicate m false := ih
      subst w; cases b with
      | false => exact List.replicate_succ'.symm
      | true => exact Or.inr ⟨m,1,rfl,rfl⟩
    | inr d =>
      have ht : Invariant w (.inr d) := h ▸ ih
      cases b with
      | false => exact Or.inl rfl
      | true =>
        rcases ht with rfl | ⟨m,n,rfl,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨m,n+1,by rw [List.replicate_succ' (n := n),List.append_assoc],by omega⟩

private theorem accepts_ones (m k : ℕ) :
    (counter.evalFrom (.inl m) (List.replicate k true) ∈ counter.accept ↔ k < m) ∧
    (counter.evalFrom (.inr m) (List.replicate k true) ∈ counter.accept ↔ k < m) := by
  constructor
  · cases k with
    | zero => rfl
    | succ k => rw [left_ones]; change 0 < m-(k+1) ↔ _; omega
  · rw [right_ones]; change 0 < m-k ↔ _; omega

/-- **The counter states are reachable and distinguishable by suffixes.**
The two-phase counter accepts the strict ordered-block language. Every state is reached by a
finite prefix. Two states have identical acceptance on every continuation exactly when they
are equal: a string of ones distinguishes unequal credits within one phase, and one zero
distinguishes phases. Thus no finite-state recognizer can have this language.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.9.1, fourth example, p. 72, proves nonregularity by a pumping contradiction.
The exact reachable residual-state classification is derived here, not stated in the text. -/
theorem residuals : counter.accepts = lang ∧ Function.Surjective counter.eval ∧
    ∀ q r, (∀ v, counter.evalFrom q v ∈ counter.accept ↔ counter.evalFrom r v ∈ counter.accept) ↔
      q = r := by
  have hsep (i j : ℕ) (h : ∀ k, (k < i ↔ k < j)) : i = j := by
    have := h i; have := h j; omega
  refine ⟨?_,?_,?_⟩
  · ext w
    constructor
    · intro hw
      change counter.eval w ∈ counter.accept at hw
      have hi := inv w
      cases he : counter.eval w with
      | inl m =>
        rw [he] at hi hw
        change w = List.replicate m false at hi
        exact ⟨m,0,hw,by simpa using hi⟩
      | inr d =>
        rw [he] at hi hw
        change 0 < d at hw
        rcases hi with rfl | ⟨m,n,e,rfl⟩
        · omega
        · exact ⟨m,n,by omega,e⟩
    · rintro ⟨m,n,hm,rfl⟩
      change counter.evalFrom (.inl 0) _ ∈ counter.accept
      rw [DFA.evalFrom_of_append,left_zeros,Nat.zero_add]
      exact ((accepts_ones m n).1).mpr hm
  · intro q; cases q with
    | inl m => exact ⟨List.replicate m false,by
        change counter.evalFrom (.inl 0) _ = _
        simpa using left_zeros 0 m⟩
    | inr d =>
      refine ⟨List.replicate (d+1) false ++ [true],?_⟩
      change counter.evalFrom (.inl 0) _ = _
      rw [DFA.evalFrom_of_append,left_zeros,Nat.zero_add]; rfl
  · intro q r
    refine ⟨fun h => ?_,by rintro rfl; simp⟩
    cases q with
    | inl i => cases r with
      | inl j => exact congrArg Sum.inl (hsep i j fun k =>
          ((accepts_ones i k).1).symm.trans ((h _).trans (accepts_ones j k).1))
      | inr j => exact (Nat.lt_irrefl 0 ((h [false]).mp (Nat.zero_lt_succ i))).elim
    | inr i => cases r with
      | inr j => exact congrArg Sum.inr (hsep i j fun k =>
          ((accepts_ones i k).2).symm.trans ((h _).trans (accepts_ones j k).2))
      | inl j => exact (Nat.lt_irrefl 0 ((h [false]).mpr (Nat.zero_lt_succ j))).elim

/-- **Deleting any permissible early pump consumes a one-unit lead.**
At pumping length $p$, the word with $p+1$ zeros then $p$ ones is accepted. In any split
$xyz$ with $y$ nonempty and $|xy|\le p$, removing $y$ leaves the right block unchanged and
makes the left block no longer strictly longer. This proves that the ordered strict-surplus
language is not regular.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.9.1, fourth example, p. 72, gives the one-unit-lead witness and pumps down.
Here its length calculation is verified for every admissible split, including an empty prefix. -/
theorem pump_down : (∀ (p : ℕ) (x y z : List Bool),
    List.replicate (p+1) false ++ List.replicate p true = x ++ y ++ z →
    x.length + y.length ≤ p → y ≠ [] → x ++ z ∉ lang) ∧ ¬lang.IsRegular := by
  have cut (p : ℕ) (x y z : List Bool)
      (he : List.replicate (p+1) false ++ List.replicate p true = x ++ y ++ z)
      (hp : x.length + y.length ≤ p) (hy : y ≠ []) : x ++ z ∉ lang := by
    have hx := congrArg (List.take x.length) he
    have hxy := congrArg (List.drop (x.length + y.length)) he
    have hl : x.length ≤ p+1 := by omega
    have hl' : x.length + y.length ≤ p+1 := by omega
    have ex : x = List.replicate x.length false := by
      simpa [List.append_assoc,List.take_append,List.take_replicate,Nat.min_eq_left hl,
        Nat.sub_eq_zero_of_le hl] using hx.symm
    have ez : z = List.replicate (p+1-(x.length+y.length)) false ++ List.replicate p true := by
      have hbound : x.length+y.length ≤ (List.replicate (p+1) false).length := by simpa using hl'
      rw [List.drop_append_of_le_length hbound,List.drop_replicate] at hxy
      simpa only [← List.length_append,List.drop_left] using hxy.symm
    intro h
    have ha : x++z ∈ counter.accepts := by rw [residuals.1]; exact h
    change counter.evalFrom (.inl 0) (x++z) ∈ counter.accept at ha
    rw [ex,ez,← List.append_assoc,List.replicate_append_replicate,DFA.evalFrom_of_append,
      left_zeros,Nat.zero_add] at ha
    have hk := (accepts_ones _ _).1.mp ha
    have := List.length_pos_iff.mpr hy
    omega
  refine ⟨cut,?_⟩
  rintro ⟨σ,hσ,D,hd⟩
  let p := Fintype.card σ
  have hw : List.replicate (p+1) false ++ List.replicate p true ∈ D.accepts :=
    hd ▸ (show _ ∈ lang from ⟨p+1,p,by omega,rfl⟩)
  obtain ⟨x,y,z,he,hl,hy,hAll⟩ := D.pumping_lemma hw (by simp [p])
  have hn : [] ∈ KStar.kstar ({y} : Language Bool) := Language.nil_mem_kstar _
  have hm := hAll (Language.mem_mul.mpr ⟨_,Language.mem_mul.mpr ⟨x,rfl,[],hn,rfl⟩,z,rfl,rfl⟩)
  rw [hd] at hm
  change (x++[])++z ∈ lang at hm
  exact cut p x y z he hl hy (by simpa only [List.append_nil] using hm)

end StrictBlockSurplus
