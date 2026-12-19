/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Deterministic interaction and one-message transcript verification

We use a clocked finite-control tape model. Each tick reads the input and work heads, sends a
fixed-width question, receives a fixed-width answer, and executes one multitape action. A
certificate verifier instead reads a fixed-width symbol from a one-way proof tape per tick.
Widths and tape count are machine constants. Certificates contain actual question/answer pairs:
the simulation rejects a false question, rather than trusting the claimed conversation.
The converse sends no question bits, so the entire response stream can be supplied up front.

These classes are defined operationally for this model. The result does not assert a compiler
from these tape machines to the repository's separate canonical multistack complexity classes.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
January 2007 web draft, Definition 8.2 and Theorem 8.3, p. 148,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

public section

namespace Cslib.Complexity.DeterministicInteraction

open Turing

private abbrev Bits (w : ℕ) := Fin w → Bool

/-- **One-pass certificate verifier with finite transition tables.**
With $k$ binary work tapes, a read-only binary instance, and control states $Q$, one tick reads
one $w$-bit certificate symbol and the current tape-head symbols. The deterministic table either
rejects or supplies one ordinary multitape action; the table cannot access entire tapes or read
its own output. Acceptance at the end of the certificate is by final control state. For the
complexity classes $Q$ is finite, and $k,w$ are constants of the verifier.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Theorem 8.3, p. 148 ($\mathrm{dIP}=\mathrm{NP}$ via transcripts),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The single-pass fixed-block reader with one local
multitape action per tick is defined here. -/
structure Reader (k w : ℕ) (Q : Type) where
  start : Q
  accept : Q → Bool
  transition : Q → HeadSymbols k Bool → (Fin w → Bool) → Option (Action k Bool Q)

/-- **Deterministic bit-block proof protocol.**
On a binary input with $k$ work tapes, a live state in $Q$ and the current head symbols determine
one $q$-bit public question. An unrestricted prover returns $r$ bits. The response and the same
local observations select the next tape action or rejection. Only the public conversation, not
the work tapes, is exposed to the prover. States are required to be finite in the class theorem.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Theorem 8.3, p. 148 ($\mathrm{dIP}=\mathrm{NP}$ via transcripts),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The fixed-width bit blocks, observations at the tape heads
and transition-table protocol are defined here. -/
structure Dialogue (k q r : ℕ) (Q : Type) extends Reader k r Q where
  send : Q → HeadSymbols k Bool → Fin q → Bool

variable {k q r w : ℕ} {Q : Type} {x : List Bool}

private def advance (R : Reader k w Q) (c : Cfg k Bool Q x) (a : Bits w) := do
  let s ← c.state
  let act ← R.transition s c.headSymbols a
  return act.apply c

private def finish (R : Reader k w Q) (c : Cfg k Bool Q x) := c.state.elim false R.accept

/-- **Running a supplied certificate.**
A verifier with $k$ work tapes and control states $Q$ starts in configuration $c$ on binary
input $x$. It consumes the offered list of $w$-bit blocks from left to right, executing at most
one local tape action per block. A failed step rejects; when the list ends it checks the final
state. Thus an empty proof makes no transitions.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Theorem 8.3, p. 148 ($\mathrm{dIP}=\mathrm{NP}$ via transcripts),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The tick-by-block replay semantics and the
empty-certificate convention are defined here. -/
def Reader.check (R : Reader k w Q) (c : Cfg k Bool Q x) : List (Fin w → Bool) → Bool
  | [] => finish R c
  | a :: rest => (advance R c a).elim false (fun c' ↦ R.check c' rest)

private def question (D : Dialogue k q r Q) (c : Cfg k Bool Q x) : Bits q :=
  c.state.elim (fun _ ↦ false) (fun s ↦ D.send s c.headSymbols)

/-- **An unrestricted response strategy.**
For a $q$-bit question and $r$-bit reply channel, the prover has the round index, the public
question/reply history (most recent first), and the current question. It may compute its reply
without any time or space limit.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Theorem 8.3, p. 148 ($\mathrm{dIP}=\mathrm{NP}$ via transcripts),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The strategy's clock and its most-recent-first history
representation are defined here. -/
abbrev Strategy (q r : ℕ) := ℕ → List ((Fin q → Bool) × (Fin r → Bool)) →
  (Fin q → Bool) → (Fin r → Bool)

/-- **Clocked execution of a deterministic dialogue.**
Starting on binary input $x$ in configuration $c$ with public history $h$, run $t$ further
rounds (or reject earlier). Each round obtains a $q$-bit question from the verifier, gets the
unrestricted strategy's $r$-bit response and uses it in one multitape transition. A missing
transition rejects; the final live control state determines acceptance. The strategy's time
index counts rounds starting at the beginning of this invocation.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Theorem 8.3, p. 148 ($\mathrm{dIP}=\mathrm{NP}$ via transcripts),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The finite-horizon tape semantics, including early
rejection and acceptance by a live state, are defined here. -/
def Dialogue.play (D : Dialogue k q r Q) (t : ℕ) (P : Strategy q r) (c : Cfg k Bool Q x)
    (h : List ((Fin q → Bool) × (Fin r → Bool))) : Bool := match t with
  | 0 => finish D.toReader c
  | t + 1 =>
    let u := question D c
    let v := P 0 h u
    (advance D.toReader c v).elim false (fun c' ↦ D.play t (fun j ↦ P (j + 1)) c' ((u, v) :: h))

/-- **Verifier compiled to replay a complete transcript.**
Given a deterministic protocol with $k$ binary work tapes, control states $Q$, $q$-bit questions
and $r$-bit answers, the new table uses the same states and tapes. One certificate symbol has
$q+r$ bits. Its first $q$ bits must match the question recomputed from the current state and
head symbols. Only then does the verifier execute the tape action selected by the last $r$ bits.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Theorem 8.3, p. 148 ($\mathrm{dIP}=\mathrm{NP}$ via transcripts),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The local checker comparing exactly $q$ question bits
before processing $r$ reply bits is constructed here. -/
def Dialogue.checker (D : Dialogue k q r Q) : Reader k (q + r) Q where
  start := D.start
  accept := D.accept
  transition s heads block :=
    if block ∘ Fin.castAdd r = D.send s heads then D.transition s heads (block ∘ Fin.natAdd q)
    else none

private theorem honest_step (D : Dialogue k q r Q) (c : Cfg k Bool Q x) (a : Bits r) :
    advance D.checker c (Fin.append (question D c) a) = advance D.toReader c a := by
  have hleft (b : Bits q) : Fin.append b a ∘ Fin.castAdd r = b := funext (Fin.append_left b a)
  have hright (b : Bits q) : Fin.append b a ∘ Fin.natAdd q = a := funext (Fin.append_right b a)
  cases hs : c.state <;> simp [advance, Dialogue.checker, question, hs, hleft, hright]

private theorem checked_step (D : Dialogue k q r Q) (c c' : Cfg k Bool Q x) (z : Bits (q + r))
    (hz : advance D.checker c z = some c') : advance D.toReader c (z ∘ Fin.natAdd q) = some c' := by
  cases hs : c.state with
  | none => simp [advance, hs] at hz
  | some s =>
    by_cases he : z ∘ Fin.castAdd r = D.send s c.headSymbols
    · simpa [advance, Dialogue.checker, hs, he] using hz
    · simp [advance, Dialogue.checker, hs, he] at hz

-- Local table simulation; two instances below are the transcript table and the unchanged reader.
private theorem replay_iff (D : Dialogue k q r Q) (R : Reader k w Q)
    (put : Bits q → Bits r → Bits w) (get : Bits w → Bits r) (hf : R.accept = D.accept)
    (hp : ∀ (c : Cfg k Bool Q x) a, advance R c (put (question D c) a) = advance D.toReader c a)
    (hg : ∀ (c c' : Cfg k Bool Q x) a, advance R c a = some c' →
      advance D.toReader c (get a) = some c')
    (t : ℕ) (c : Cfg k Bool Q x) (h : List (Bits q × Bits r)) :
    (∃ P, D.play t P c h = true) ↔ ∃ z, z.length = t ∧ R.check c z = true := by
  induction t generalizing c h with
  | zero =>
    simp [Dialogue.play, Reader.check, finish, hf]
  | succ t ih =>
    constructor
    · rintro ⟨P, hP⟩
      let a := P 0 h (question D c)
      change (advance D.toReader c a).elim false _ = true at hP
      cases he : advance D.toReader c a with
      | none => simp only [he, Option.elim_none, Bool.false_eq_true] at hP
      | some c' =>
        have hnext : D.play t (fun j ↦ P (j + 1)) c' ((question D c, a) :: h) = true := by
          simpa only [he, Option.elim_some] using hP
        obtain ⟨z, hz, hz'⟩ := (ih c' _).1 ⟨_, hnext⟩
        exact ⟨put (question D c) a :: z, by simp [hz], by simp [Reader.check, hp, he, hz']⟩
    · rintro ⟨z, hlen, hz⟩
      cases z with
      | nil => simp at hlen
      | cons v z =>
        have ht : z.length = t := Nat.succ.inj hlen
        cases he : advance R c v with
        | none => simp [Reader.check, he] at hz
        | some c' =>
          have hnext : R.check c' z = true := by simpa [Reader.check, he] using hz
          obtain ⟨P, hP⟩ := (ih c' ((question D c, get v) :: h)).2 ⟨z, ht, hnext⟩
          let P' : Strategy q r := fun j ↦ Nat.casesOn j (fun _ _ ↦ get v) P
          exact ⟨P', by simpa [P', Dialogue.play, hg c c' v he] using hP⟩

/-- **A successful conversation exists exactly when a checked transcript exists.**
For a deterministic finite-control verifier on input $x$, from any configuration $c$ and public
history $h$, an unrestricted prover can obtain acceptance in $t$ rounds exactly when the
compiled verifier accepts a certificate of $t$ blocks. Each block holds a $q$-bit question and
an $r$-bit answer, so the certificate has $(q + r)t$ bits. The state type is arbitrary.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Theorem 8.3, p. 148 ($\mathrm{dIP}=\mathrm{NP}$ via transcripts),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The exact $t$-block, $(q+r)t$-bit witness, from arbitrary initial configurations and
histories, is proved here. -/
-- By the definition of `Reader.check`, which takes at most one tape action per block, replaying
-- the $t$-block certificate takes at most $t$ tape actions.
theorem Dialogue.exists_checked_transcript_iff (D : Dialogue k q r Q) (t : ℕ) (c : Cfg k Bool Q x)
    (h : List ((Fin q → Bool) × (Fin r → Bool))) :
    (∃ P, D.play t P c h = true) ↔ ∃ z : List (Fin (q + r) → Bool), z.length = t ∧
      D.checker.check c z = true ∧ (z.flatMap List.ofFn).length = (q + r) * t := by
  rw [replay_iff D D.checker Fin.append (fun v ↦ v ∘ Fin.natAdd q) rfl (honest_step D)
    (checked_step D)]
  constructor
  · rintro ⟨z, hz, hc⟩
    refine ⟨z, hz, hc, ?_⟩
    have len : (z.flatMap List.ofFn).length = (q + r) * z.length := by
      clear hz hc
      induction z with
      | nil => simp
      | cons a z ih => simp only [List.flatMap_cons, List.length_append, List.length_ofFn, ih,
          List.length_cons, Nat.mul_add, Nat.mul_one]; omega
    rw [len, hz]
  · rintro ⟨z, hz, hc, _⟩; exact ⟨z, hz, hc⟩

/-- **Polynomial clock for adaptive proofs.**
A language of binary inputs has an adaptive proof in this model if some fixed deterministic
verifier with finitely many control states and binary work tapes and constant block widths
and positive reply width accepts its members on some prover strategy within a polynomial number of
ticks in input length.
On nonmembers no strategy can reach an accepting state within that budget. The prover can use
all preceding messages and the current public question.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Theorem 8.3, p. 148 ($\mathrm{dIP}=\mathrm{NP}$ via transcripts),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The bounded-tick, constant-block multitape formulation is
defined here. -/
def HasDialogue (L : Set (List Bool)) : Prop :=
  ∃ (k q r states : ℕ) (D : Dialogue k q (r + 1) (Fin states)) (p : Polynomial ℕ), ∀ x,
    x ∈ L ↔ ∃ t ≤ p.eval x.length, ∃ P, D.play t P (.init D.start x) [] = true

/-- **Polynomial clock for a single certificate message.**
A language of binary inputs has a one-message proof when a fixed deterministic verifier with
finitely many states and binary work tapes reads an up-front certificate once, left to right,
one positive constant-width block per tick. Membership is equivalent to the existence of an accepted
certificate of at most $p(|x|)$ blocks, for a fixed polynomial $p$ with natural coefficients.
No verifier questions are sent. The input and work tapes retain their usual movable heads.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Theorem 8.3, p. 148 ($\mathrm{dIP}=\mathrm{NP}$ via transcripts),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The single-forward-pass certificate class, using
constant-width blocks, is defined here. -/
def HasCertificate (L : Set (List Bool)) : Prop :=
  ∃ (k w states : ℕ) (R : Reader k (w + 1) (Fin states)) (p : Polynomial ℕ), ∀ x,
    x ∈ L ↔ ∃ z, z.length ≤ p.eval x.length ∧ R.check (.init R.start x) z = true

/-- **Deterministic interaction collapses to one certificate message.**
For binary languages in the finite-control multitape model, polynomially many adaptive rounds
with fixed-width questions and answers recognize exactly the languages verified from one
up-front certificate read in polynomially many ticks: a language has an adaptive proof
(`HasDialogue`) if and only if it has a one-message proof (`HasCertificate`).

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Theorem 8.3, p. 148 ($\mathrm{dIP}=\mathrm{NP}$ via transcripts),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The two directions for these two finite-control models are proved here. -/
-- In the proof, the forward direction uses the compiled reader `D.checker` (one block per round,
-- holding the question and the reply) with the same polynomial $p$, so a round budget $p(n)$
-- gives certificates of at most $p(n)$ blocks; the converse uses a dialogue that sends no
-- question bits. The theorem itself states only the equivalence of the two classes.
theorem hasDialogue_iff_hasCertificate (L : Set (List Bool)) :
    HasDialogue L ↔ HasCertificate L := by
  constructor
  · rintro ⟨k, q, r, states, D, p, hD⟩
    refine ⟨k, q + r, states, D.checker, p, fun x ↦ (hD x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨t, ht, h⟩
      obtain ⟨z, rfl, hz, _⟩ := (D.exists_checked_transcript_iff t _ []).1 h
      exact ⟨z, ht, hz⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨z.length, hz, (replay_iff D D.checker Fin.append _ rfl (honest_step D)
        (checked_step D) z.length _ []).2 ⟨z, rfl, h⟩⟩
  · rintro ⟨k, w, states, R, p, hR⟩
    let D : Dialogue k 0 (w + 1) (Fin states) := ⟨R, fun _ _ ↦ Fin.elim0⟩
    refine ⟨k, 0, w, states, D, p, fun x ↦ (hR x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨z.length, hz, (replay_iff D R (fun _ ↦ id) id rfl (fun _ _ ↦ rfl)
        (fun _ _ _ ↦ id) z.length _ []).2 ⟨z, rfl, h⟩⟩
    · rintro ⟨t, ht, h⟩
      obtain ⟨z, rfl, hz⟩ := (replay_iff D R (fun _ ↦ id) id rfl (fun _ _ ↦ rfl)
        (fun _ _ _ ↦ id) t _ []).1 h
      exact ⟨z, ht, hz⟩

private theorem certificate_path (R : Reader k w Q) (M : MultiTapeNTM k Bool Q)
    (htr : ∀ q a h act, M.Tr q a h act ↔ ∃ v, R.transition q ⟨a, h⟩ v = some act)
    (c : Cfg k Bool Q x) (t : ℕ) :
    (∃ z, z.length = t ∧ R.check c z = true) ↔
      ∃ p : M.RunPath x, p.head = c ∧ p.length = t ∧ finish R p.last = true := by
  have step {v : Cfg k Bool Q x} (hv : v.state ≠ none) (v' : Cfg k Bool Q x) :
      M.Step v v' ↔ ∃ a, advance R v a = some v' := by
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hv
    rw [MultiTapeNTM.Step, hq]
    constructor
    · rintro ⟨act, ha, rfl⟩
      obtain ⟨z, hz⟩ := (htr ..).1 ha
      exact ⟨z, by simp [advance, hq, Cfg.headSymbols, hz]⟩
    · rintro ⟨z, hz⟩
      cases ha : R.transition q v.headSymbols z with
      | none => simp [advance, hq, ha] at hz
      | some act =>
        refine ⟨act, (htr ..).2 ⟨z, ha⟩, ?_⟩
        exact (by simpa [advance, hq, ha] using hz : act.apply v = v').symm
  constructor
  · rintro ⟨z, rfl, hz⟩
    induction z generalizing c with
    | nil => exact ⟨RelSeries.singleton _ c, rfl, rfl, hz⟩
    | cons a z ih =>
      cases he : advance R c a with
      | none => simp [Reader.check, he] at hz
      | some c' =>
        obtain ⟨p, hp, ht, ha⟩ := ih c' (by simpa [Reader.check, he] using hz)
        have hv : c.state ≠ none := by intro h; simp [advance, h] at he
        have hh : M.Step c p.head := hp ▸ (step hv c').2 ⟨a, he⟩
        exact ⟨p.cons c hh, rfl, by simp [ht], by simpa only [RelSeries.last_cons] using ha⟩
  · rintro ⟨p, rfl, rfl, hp⟩
    induction p using RelSeries.inductionOn with
    | singleton c => exact ⟨[], rfl, hp⟩
    | cons p v h ih =>
      have ha : finish R p.last = true := by simpa only [RelSeries.last_cons] using hp
      have hv : v.state ≠ none := by
        intro hn
        have he := (MultiTapeNTM.step_of_halt hn).1 h
        have hl := MultiTapeNTM.RunPath.last_eq_of_head_halted (ntm := M) p (he ▸ hn)
        simp only [finish, hl, he, hn, Option.elim_none, Bool.false_eq_true] at ha
      obtain ⟨a, hstep⟩ := (step hv p.head).1 h
      obtain ⟨z, hz, hacc⟩ := ih ha
      exact ⟨a :: z, by simp [hz], by simpa [Reader.check, hstep] using hacc⟩

/-- **Polynomial dialogue equals clocked nondeterministic tape acceptance.**
For a language of binary strings, the following are equivalent: an adaptive deterministic
finite-control block protocol accepts exactly its members within a polynomial tick budget;
or a nondeterministic binary multitape machine with a fixed finite state set has a path from
its initial configuration into a designated accepting state within a polynomial step budget
exactly on members. Both budgets depend only on input length. This is clocked acceptance:
longer paths are outside the test. A halted state without a live accepting label does not win.
No complexity bound on the prover or assertion about canonical multistack encodings is used.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Theorem 8.3, p. 148 ($\mathrm{dIP}=\mathrm{NP}$ via transcripts),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The equivalence with bounded accepting paths of this
nondeterministic multitape machine is proved here, without identifying another machine
encoding's class by assumption. -/
theorem hasDialogue_iff_clocked_nondeterministic (L : Set (List Bool)) : HasDialogue L ↔
    ∃ (k states : ℕ) (M : MultiTapeNTM k Bool (Fin states)) (final : Fin states → Bool)
      (p : Polynomial ℕ), ∀ x, x ∈ L ↔ ∃ path : M.ComputationPath x,
      path.time ≤ p.eval x.length ∧ path.last.state.elim false final = true := by
  rw [hasDialogue_iff_hasCertificate]
  classical
  suffices bridge : ∀ {k w states : ℕ} (R : Reader k w (Fin states))
      (M : MultiTapeNTM k Bool (Fin states)) (x : List Bool) (T : ℕ), R.start = M.q₀ →
      (∀ q a h act, M.Tr q a h act ↔ ∃ v, R.transition q ⟨a, h⟩ v = some act) →
      ((∃ z, z.length ≤ T ∧ R.check (.init R.start x) z = true) ↔
        ∃ path : M.ComputationPath x, path.time ≤ T ∧ path.last.state.elim false R.accept = true) by
    constructor
    · rintro ⟨k, w, s, R, p, hr⟩
      let M : MultiTapeNTM k Bool (Fin s) := ⟨R.start, fun q a h act ↦
        ∃ v, R.transition q ⟨a, h⟩ v = some act⟩
      exact ⟨k, s, M, R.accept, p, fun x ↦ (hr x).trans (bridge R M x _ rfl (by intros; rfl))⟩
    · rintro ⟨k, s, M, final, p, hm⟩
      let A := Action k Bool (Fin s)
      have : Finite A := Finite.of_injective (fun t : A ↦
        (t.inputTape, t.workTapes, t.output, t.state)) (by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.ext_iff.mp h |>.imp_right Prod.ext_iff.mp |>.imp_right
            (fun h ↦ h.imp_right Prod.ext_iff.mp)
          rfl)
      let _ := Fintype.ofFinite A
      let w := Fintype.card A
      obtain ⟨code⟩ : Nonempty (A ↪ (Fin (w + 1) → Bool)) :=
        Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          exact (Nat.lt_two_pow_self (n := w)).le.trans
            (Nat.pow_le_pow_right (by decide) w.le_succ))
      let R : Reader k (w + 1) (Fin s) := ⟨M.q₀, final, fun q h v ↦
        if he : ∃ t : A, code t = v ∧ M.Tr q h.inputSymbol h.workTapeSymbols t then some he.choose
        else none⟩
      refine ⟨k, w, s, R, p, fun x ↦ (hm x).trans (bridge R M x _ rfl ?_).symm⟩
      intro q a h act
      constructor
      · intro hh
        refine ⟨code act, ?_⟩
        have he : ∃ t : A, code t = code act ∧ M.Tr q a h t := ⟨act, rfl, hh⟩
        exact (dite_eq_left he).trans (congrArg some (code.injective he.choose_spec.1))
      · rintro ⟨v, hv⟩
        dsimp only [R] at hv
        split at hv
        next he => exact Option.some.inj hv ▸ he.choose_spec.2
        next => contradiction
  intro k w s R M x T hstart htr
  constructor
  · rintro ⟨z, hz, ha⟩
    obtain ⟨q, hq, ht, hfin⟩ := (certificate_path R M htr _ z.length).1 ⟨z, rfl, ha⟩
    exact ⟨⟨q, by simpa only [hstart, MultiTapeNTM.initCfg] using hq⟩, ht.trans_le hz, hfin⟩
  · rintro ⟨q, hq, hfin⟩
    obtain ⟨z, hz, ha⟩ := (certificate_path R M htr (.init R.start x) q.time).2
      ⟨q.toRunPath, by simpa only [hstart, MultiTapeNTM.initCfg] using q.head_eq, rfl, hfin⟩
    exact ⟨z, hz.trans_le hq, ha⟩

end Cslib.Complexity.DeterministicInteraction
