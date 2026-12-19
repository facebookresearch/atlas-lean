/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

/-!
# Removing a polynomial-time oracle from an adaptive word computation

An oracle request costs one step and adds an answer bit to a selected stack. A local subprogram
is different: its ordinary instructions are executed, and saving and restoring the caller,
copying the argument and disposing of the callee's stacks are explicitly charged. Replacing
requests by such calls produces syntax containing no oracle instructions. There is no free
external computation in that syntax. Persistence of previous answers is included in the size
of the caller. The result concerns the two-stack instruction language below, not an asserted
identification with a separate Turing-machine class under specific encodings.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), p. 70, proof p. 71,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

public section

namespace ComplexityTheory.AdaptiveOracle

open Function Polynomial

/-- **Two mutable bit stacks.**
A frame maps each of two register names to a binary word, with
its head on top. Computations start with the input in register false and the other register
empty. The head bit of the false register is the return value, with an empty stack read as false.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), pp. 70–71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft uses oracle Turing machines;
these frames specify the different operational model used here. -/
abbrev Frame := Bool → List Bool

/-- **Input frame of a word subprogram.**
An input word occupies the false register with its
first bit on top; the true register is empty. The same convention is used for top-level runs.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), pp. 70–71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the calling convention here. -/
@[expose] def input (x : List Bool) : Frame := fun i ↦ if i then [] else x

/-- **Size of a live word frame.**
Count bits on both stacks, including saved replies that
have not been discarded. Register names and the finite program are fixed, not part of this size.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), pp. 70–71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This size is used for explicit copying
and cleanup charges in the two-stack simulation proved here. -/
@[expose] def bits (s : Frame) := (s false).length + (s true).length

/-- **Programs with adaptive queries and ordinary local subprograms.**
Finite syntax permits pushing or popping one bit on either stack, sequencing, and branching
or looping on a predicate of a single stack head (including the empty case). A query on a
source stack pushes the oracle's answer on a destination stack. A local call instead runs
the indicated program on its own frame and pushes its return bit. Later queries may depend
on the complete state left by earlier computation.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), pp. 70–71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source states $P^O=P$ if $O\in P$
for deterministic oracle Turing machines. This is the instruction language for our simulation. -/
inductive Code where
  | skip
  | push (dst bit : Bool)
  | pop (dst : Bool)
  | query (src dst : Bool)
  | seq (first second : Code)
  | branch (src : Bool) (test : Option Bool → Bool) (yes no : Code)
  | loop (src : Bool) (test : Option Bool → Bool) (body : Code)
  | call (src dst : Bool) (body : Code)

/-- **Oracle-free syntax.**
A finite two-stack program is ordinary when no query instruction
occurs anywhere in its syntax, including unexecuted branches, loop bodies and callees.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), pp. 70–71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is a syntactic test in our model. -/
@[expose] def Code.Ordinary : Code → Prop
  | .query .. => False
  | .seq p q | .branch _ _ p q => p.Ordinary ∧ q.Ordinary
  | .loop _ _ p | .call _ _ p => p.Ordinary
  | _ => True

/-- **Costed terminating runs with a Boolean membership oracle.**
Fix an oracle $O$ on bitstrings. A run takes a program and initial frame to a final frame,
recording both steps and oracle requests. Skip, push, pop, a head test and an oracle request
each charge one; sequencing adds costs. A local call on argument $y$ saves and restores the
caller of size $b$, copies $y$, runs the callee, discards its final frame of size $c$, and
pushes its return bit. In addition to the callee's steps it charges $1+2b+|y|+c$. All requests
inside a local call are counted. Popping an empty stack leaves it empty.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), pp. 70–71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft charges one step per oracle
query. The local-call charges and the two-stack semantics are the conventions proved about here. -/
inductive Runs (O : List Bool → Bool) : Code → Frame → Frame → ℕ → ℕ → Prop where
  | skip (s) : Runs O .skip s s 1 0
  | push (s : Frame) (i b) : Runs O (.push i b) s (update s i (b :: s i)) 1 0
  | pop (s : Frame) (i) : Runs O (.pop i) s (update s i (s i).tail) 1 0
  | query (s : Frame) (i j) : Runs O (.query i j) s (update s j (O (s i) :: s j)) 1 1
  | seq {p q s t u a b m n} : Runs O p s t a m → Runs O q t u b n →
      Runs O (.seq p q) s u (a + b) (m + n)
  | branch {s t : Frame} {p q a m} (i : Bool) (test : Option Bool → Bool)
      (h : Runs O (if test (s i).head? then p else q) s t a m) :
      Runs O (.branch i test p q) s t (a + 1) m
  | stop (s : Frame) (i : Bool) (test : Option Bool → Bool) (p) (h : test (s i).head? = false) :
      Runs O (.loop i test p) s s 1 0
  | again {s t u : Frame} {p a b m n} (i : Bool) (test : Option Bool → Bool)
      (h : test (s i).head? = true) : Runs O p s t a m →
      Runs O (.loop i test p) t u b n → Runs O (.loop i test p) s u (a + b + 1) (m + n)
  | call {p t a m} (s : Frame) (i j) : Runs O p (input (s i)) t a m → Runs O (.call i j p) s
      (update s j ((t false).headD false :: s j)) (a + (1 + 2 * bits s + (s i).length + bits t)) m

/-- **Determinacy of a terminating oracle computation.**
For a fixed Boolean oracle, finite program and initial frame, any two terminating executions
have the same final stack contents, step count and request count. This also applies to nested
local subprograms and loops: neither their answers nor their costs can be chosen by a witness.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), pp. 70–71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The claim concerns deterministic polynomial
time; this is a determinacy property of the costed semantics used here. -/
theorem Runs.deterministic {O C s t a m u b n} (r : Runs O C s t a m) (h : Runs O C s u b n) :
    t = u ∧ a = b ∧ m = n := by
  induction r generalizing u b n <;> cases h <;> grind

private theorem input_bits (x : List Bool) : bits (input x) = x.length := by simp [bits, input]

private theorem word_le (s : Frame) (i : Bool) : (s i).length ≤ bits s := by cases i <;> simp [bits]

private theorem pushed (s : Frame) (i b) : bits (update s i (b :: s i)) = bits s + 1 := by
  cases i <;> simp [bits, update, Nat.add_right_comm, Nat.add_assoc]

private theorem popped (s : Frame) (i) : bits (update s i (s i).tail) ≤ bits s := by
  cases i <;> simp [bits, update]

/-- **Bit and query growth in a terminating run.**
With any membership oracle, a two-stack run of $t$ charged steps asks at most $t$ queries.
Its final frame has at most its initial bit count plus $t$ bits. This bound also applies to
every executed prefix, so adaptive history is not an uncharged extra input to future queries.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), pp. 70–71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the substitution argument;
these resource inequalities are derived here for the operational model. -/
theorem Runs.account {O C s t a m} (r : Runs O C s t a m) : bits t ≤ bits s + a ∧ m ≤ a := by
  induction r with
  | skip | stop => exact ⟨by omega, by omega⟩
  | push | query | call => rw [pushed]; constructor <;> omega
  | pop s i => exact ⟨(popped s i).trans (by omega), by omega⟩
  | seq | branch | again => constructor <;> omega

private theorem ordinary_run {O C s t a m} (r : Runs O C s t a m) (hc : C.Ordinary)
    (O' : List Bool → Bool) : Runs O' C s t a m ∧ m = 0 := by
  induction r with
  | skip => exact ⟨.skip _, rfl⟩
  | push => exact ⟨.push .., rfl⟩
  | pop => exact ⟨.pop .., rfl⟩
  | query => exact hc.elim
  | seq _ _ ih jh => exact ⟨.seq (ih hc.1).1 (jh hc.2).1, by rw [(ih hc.1).2, (jh hc.2).2]⟩
  | branch i b h ih =>
    obtain ⟨hr, hz⟩ := ih (by split <;> first | exact hc.1 | exact hc.2)
    exact ⟨.branch i b hr, hz⟩
  | stop _ _ _ _ h => exact ⟨.stop _ _ _ _ h, rfl⟩
  | again i test h _ _ ih jh => exact ⟨.again i test h (ih hc).1 (jh hc).1,
      by rw [(ih hc).2, (jh hc).2]⟩
  | call s i j _ ih => exact ⟨.call s i j (ih hc).1, (ih hc).2⟩

/-- **Substituting an ordinary decider for every oracle request.**
Replace every query from stack $i$ into stack $j$ by an ordinary local call from $i$ into $j$
using the supplied implementation. All other instructions, including adaptive branches and
loops, retain their control flow. When the supplied program contains no requests, the resulting
syntax is oracle-free.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), pp. 70–71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source suggests replacing calls by
the oracle's computation. This is the corresponding syntactic operation on two-stack programs. -/
@[expose] def Code.inline (D : Code) : Code → Code
  | .query i j => .call i j D
  | .seq p q => .seq (Code.inline D p) (Code.inline D q)
  | .branch i b p q => .branch i b (Code.inline D p) (Code.inline D q)
  | .loop i b p => .loop i b (Code.inline D p)
  | .call i j p => .call i j (Code.inline D p)
  | c => c

private theorem inline_ordinary {D : Code} (hd : D.Ordinary) (C : Code) :
    (Code.inline D C).Ordinary := by
  induction C <;> simp_all [Code.inline, Code.Ordinary]

/-- **An ordinary word program decides a language within a given clock.**
For every input $x$, the oracle-free program must terminate on its input frame with the correct
return bit within $q(|x|)$ steps, for a polynomial $q$ with natural coefficients. The dummy
oracle in the run relation is immaterial because there is no request instruction.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), pp. 70–71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source assumes a polynomial-time
ordinary decider for the oracle. This is that hypothesis for our instruction set. -/
@[expose] def Decider (D : Code) (O : List Bool → Bool) (q : Polynomial ℕ) : Prop := D.Ordinary ∧
  ∀ x, ∃ t a, Runs (fun _ ↦ false) D (input x) t a 0 ∧
    (t false).headD false = O x ∧ a ≤ q.eval x.length

private theorem poly_mono (q : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : q.eval x ≤ q.eval y := by
  simp only [eval_eq_sum, Polynomial.sum_def]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private theorem simulate {D C : Code} {O s t a m} {q : Polynomial ℕ} (hd : Decider D O q)
    (r : Runs O C s t a m) (B : ℕ) (hb : bits s + a ≤ B) :
    ∃ a', Runs (fun _ ↦ false) (Code.inline D C) s t a' 0 ∧
      a' ≤ a + m * (2 * q.eval B + 4 * B) := by
  induction r with
  | skip => exact ⟨1, .skip _, by simp⟩
  | push => exact ⟨1, .push .., by simp⟩
  | pop => exact ⟨1, .pop .., by simp⟩
  | query s i j =>
    obtain ⟨u, k, hrun, hout, hk⟩ := hd.2 (s i)
    have hsize := hrun.account.1
    rw [input_bits] at hsize
    have hw := word_le s i
    have hk' := hk.trans (poly_mono q (show (s i).length ≤ B by omega))
    refine ⟨k + (1 + 2 * bits s + (s i).length + bits u), ?_, ?_⟩
    · rw [← hout]; exact Runs.call s i j hrun
    · simp only [one_mul]; omega
  | seq r₁ _ ih jh =>
    have bound := r₁.account.1
    obtain ⟨u, hu, h₁⟩ := ih (by omega)
    obtain ⟨v, hv, h₂⟩ := jh (by omega)
    exact ⟨u + v, .seq hu hv, by rw [Nat.add_mul]; omega⟩
  | @branch s t p q' a m i test r ih =>
    obtain ⟨k, hk, hle⟩ := ih (by omega)
    refine ⟨k + 1, .branch i test ?_, by omega⟩
    cases he : test (s i).head? <;>
      simpa only [he, Bool.false_eq_true, ite_false, ite_true] using hk
  | stop s i test p h => exact ⟨1, .stop _ _ _ _ h, by simp⟩
  | again i test h r₁ _ ih jh =>
    have bound := r₁.account.1
    obtain ⟨u, hu, h₁⟩ := ih (by omega)
    obtain ⟨v, hv, h₂⟩ := jh (by omega)
    exact ⟨u + v + 1, .again i test h hu hv, by rw [Nat.add_mul]; omega⟩
  | call s i j _ ih =>
    obtain ⟨k, hk, hle⟩ := ih (by rw [input_bits]; omega)
    exact ⟨_, .call s i j hk, by omega⟩

/-- **Inlining preserves the final state and pays for each adaptive query.**
Suppose an ordinary two-stack program computes the membership bit of $O$ on every word of
length $l$ in at most $q(l)$ steps, with $q$ a natural-coefficient polynomial. Consider any
terminating oracle run using $a$ steps and $m$ queries from a frame with $b$ bits. Write
$B=b+a$. Replacing queries by calls to the decider produces an ordinary program reaching the
identical final frame with no oracle requests in at most $a+m(2q(B)+4B)$ steps. The bound
charges the saved caller and callee frames, so it also covers histories kept between queries.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), p. 70, proof p. 71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. For $O\in P$ the source gives $P^O=P$ by
simulating each request. The charged state-preserving bound is derived here for word stacks. -/
theorem inline_run {D C : Code} {O s t a m} {q : Polynomial ℕ} (hd : Decider D O q)
    (r : Runs O C s t a m) : (Code.inline D C).Ordinary ∧
    ∃ a', Runs (fun _ ↦ false) (Code.inline D C) s t a' 0 ∧
      a' ≤ a + m * (2 * q.eval (bits s + a) + 4 * (bits s + a)) :=
  ⟨inline_ordinary hd.1 C, simulate hd r _ le_rfl⟩

/-- **Polynomial-time two-stack decisions with a fixed oracle.**
A language $L$ of binary words has a polynomial-time oracle decider if a single finite program
using the specified membership function $O$ terminates with the bit $L(x)$ on every input
$x$, within $p(|x|)$ charged steps for some natural-coefficient polynomial $p$. Oracle requests
cost one step; ordinary local subprograms pay all execution, frame and copying costs.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definitions 3.6–3.7 and Claim 3.8(2), p. 70,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses oracle Turing machines.
This is the class in the two-stack instruction model, not a definition of canonical TM time. -/
@[expose] def WithOracle (O L : List Bool → Bool) : Prop :=
  ∃ (C : Code) (p : Polynomial ℕ), ∀ x, ∃ t a m,
    Runs O C (input x) t a m ∧ (t false).headD false = L x ∧ a ≤ p.eval x.length

/-- **A polynomial-time oracle adds no languages to the costed two-stack model.**
Let $O$ and $L$ be arbitrary Boolean decisions on finite bitstrings. Suppose a fixed ordinary
program decides $O$ within a polynomial in the query length. Then a polynomial-time two-stack
program with unit-cost adaptive queries to $O$ decides $L$ if and only if an ordinary program
in the same model decides $L$ within polynomial time. With caller clock $p(n)$ and oracle clock
$q(l)$ one can use $p(n)+p(n)(2q(n+p(n))+4(n+p(n)))$ as the ordinary clock.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 3.8(2), p. 70, proof p. 71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft states the equality for oracle
Turing machines, with no numerical slowdown constant. Here both inclusions and the displayed
clock are proved for the stated two-stack model; no machine-model equivalence is assumed. -/
theorem withOracle_iff {O L : List Bool → Bool} {D : Code} {q : Polynomial ℕ}
    (hd : Decider D O q) : WithOracle O L ↔ ∃ (C : Code) (p : Polynomial ℕ), Decider C L p := by
  constructor
  · rintro ⟨C, p, hp⟩
    let B := X + p
    refine ⟨Code.inline D C, p + p * (2 * q.comp B + 4 * B), inline_ordinary hd.1 C, fun x ↦ ?_⟩
    obtain ⟨t, a, m, hr, hout, htime⟩ := hp x
    have hB : bits (input x) + a ≤ x.length + p.eval x.length := by rw [input_bits]; omega
    obtain ⟨k, hk, hle⟩ := simulate hd hr _ hB
    refine ⟨t, k, hk, hout, hle.trans ?_⟩
    simp only [B, eval_add, eval_mul, eval_comp, eval_X, eval_ofNat]
    exact Nat.add_le_add htime (Nat.mul_le_mul_right _ (hr.account.2.trans htime))
  · rintro ⟨C, p, hc, hp⟩
    refine ⟨C, p, fun x ↦ ?_⟩
    obtain ⟨t, k, hr, hout, hk⟩ := hp x
    exact ⟨t, k, 0, (ordinary_run hr hc O).1, hout, hk⟩

end ComplexityTheory.AdaptiveOracle
