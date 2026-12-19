/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.EpsilonNFA
public import Mathlib.Data.ZMod.Basic

/-! # Guessing between two modular cycles on a unary word -/

@[expose] public section

namespace UnaryCycleGuess

local notation "Q" m "," n => Option (ZMod (m+1) ⊕ ZMod (n+1))

/-- **A silent guess between two disjoint unary counters.**
The sole input letter represents zero. From a fresh start vertex there are two silent edges,
one to the zero residue on each of two disjoint cycles of lengths $m+1$ and $n+1$. A letter
advances the chosen residue by one. Both zero residues accept; the fresh start itself does not.
A cycle of length one is allowed, and equal lengths still give distinct tagged cycles.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.4.3, pp. 38–39, displays a silent choice between cycles of lengths two and
three on the singleton alphabet. The two arbitrary positive lengths are a generalization here. -/
def machine (m n : ℕ) : εNFA Unit (Q m,n) where
  start := {none}
  accept := {t | t = some (.inl 0) ∨ t = some (.inr 0)}
  step s c := {t | match s, c with
    | none, none => t = some (.inl 0) ∨ t = some (.inr 0)
    | some (.inl i), some _ => t = some (.inl (i+1))
    | some (.inr j), some _ => t = some (.inr (j+1))
    | _, _ => False}

private abbrev boot {m n : ℕ} (t : Q m,n) := t = some (.inl 0) ∨ t = some (.inr 0)

private theorem silent {m n : ℕ} (s t : Q m,n) :
    t ∈ (machine m n).step s none ↔ s = none ∧ boot t := by
  cases s with
  | none => simp [machine, boot]
  | some u => cases u <;> simp [machine]

private theorem closure {m n : ℕ} (S : Set (Q m,n)) (t : Q m,n) :
    t ∈ (machine m n).εClosure S ↔ t ∈ S ∨ none ∈ S ∧ boot t := by
  constructor
  · apply (machine m n).εClosure_min (T := {s | s ∈ S ∨ none ∈ S ∧ boot s}) (fun _ h => Or.inl h) _
    intro x hx y hy
    obtain ⟨rfl, hboot⟩ := (silent _ _).mp hy
    rcases hx with hin | ⟨hin,_⟩ <;> exact Or.inr ⟨hin,hboot⟩
  · rintro (hin | ⟨hin,hboot⟩)
    · exact (machine m n).subset_εClosure S hin
    · exact (machine m n).mem_εClosure_of_mem_step ((silent _ _).mpr ⟨rfl,hboot⟩)
        ((machine m n).subset_εClosure S hin)

private theorem no_start {m n : ℕ} (s : Q m,n) : none ∉ (machine m n).step s (some ()) := by
  cases s with
  | none => simp [machine]
  | some u => cases u <;> simp [machine]

/-- **Reachable residues after the unary input.**
For a word of length $k$, the two tagged residues of $k$ in cycles of lengths $m+1$ and $n+1$
are both reachable and no other cycle vertices are. The silent-choice vertex is additionally
reachable exactly for the empty word. The two branches are not identified even if their
residues are numerically equal.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.4.3, pp. 38–39, describes the two checks after the initial guess for
lengths two and three. Here we give the entire reachable set for any positive cycle lengths. -/
theorem eval_iff (m n : ℕ) (w : List Unit) (t : Q m,n) : t ∈ (machine m n).eval w ↔
    (w = [] ∧ t = none) ∨ t = some (.inl (w.length : ZMod (m+1))) ∨
      t = some (.inr (w.length : ZMod (n+1))) := by
  induction w using List.reverseRecOn generalizing t with
  | nil =>
    rw [εNFA.eval_nil, closure]
    simp [machine, boot]
  | append_singleton w a ih =>
    cases a
    rw [εNFA.eval_append_singleton, εNFA.mem_stepSet_iff]
    simp only [closure, no_start, false_and, or_false, ih]
    simp [exists_or, or_and_right, machine, Nat.cast_add]

/-- **The two-cycle machine recognizes the union of divisibility tests.**
For every unary input $w$, the silent-choice machine with cycle lengths $m+1$ and $n+1$
accepts precisely if at least one of those positive integers divides $|w|$. In particular,
zero length is accepted by both branches. The disjunction allows either or both divisors.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.4.3, pp. 38–39, displays the union for lengths divisible by two or three.
Here the equality is established in epsilon-NFA semantics for arbitrary positive moduli. -/
theorem accepts_iff (m n : ℕ) (w : List Unit) : w ∈ (machine m n).accepts ↔
    m+1 ∣ w.length ∨ n+1 ∣ w.length := by
  change (∃ t, boot t ∧ t ∈ (machine m n).eval w) ↔ _
  simp only [boot, or_and_right, exists_or, exists_eq_left, eval_iff]
  simp [ZMod.natCast_eq_zero_iff, eq_comm]

/-- **The two-or-three length test requires six deterministic states.**
Any deterministic automaton on the one-letter alphabet with a finite set of states that
accepts the same words as the specific two-cycle and three-cycle machine has at least six
states. This includes machines with unreachable states. The six initial prefixes have
lengths zero through five and can be distinguished by unary continuations of length at most
five.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.4.3, pp. 38–39, gives the nondeterministic machine and its divisibility
language. The deterministic state lower bound for this particular union is proved here. -/
theorem six_le_states {σ : Type*} [Finite σ] (D : DFA Unit σ)
    (hD : D.accepts = (machine 1 2).accepts) : 6 ≤ Nat.card σ := by
  let u (k : ℕ) := List.replicate k ()
  have sep : ∀ i j : Fin 6, i ≠ j → ∃ k : Fin 6,
      ¬ ((2 ∣ i.val+k.val ∨ 3 ∣ i.val+k.val) ↔ (2 ∣ j.val+k.val ∨ 3 ∣ j.val+k.val)) := by decide
  have inj : Function.Injective (fun i : Fin 6 => D.eval (u i.val)) := by
    intro i j he
    by_contra hn
    obtain ⟨k,hk⟩ := sep i j hn
    apply hk
    have eq : D.eval (u i.val ++ u k.val) = D.eval (u j.val ++ u k.val) := by
      change D.evalFrom D.start _ = D.evalFrom D.start _
      simp only [D.evalFrom_of_append]
      exact congrArg (fun q => D.evalFrom q (u k.val)) he
    have iff' : (u i.val ++ u k.val ∈ D.accepts) ↔ (u j.val ++ u k.val ∈ D.accepts) := by
      simp only [DFA.mem_accepts, eq]
    rw [hD, accepts_iff, accepts_iff] at iff'
    simpa [u] using iff'
  simpa using Nat.card_le_card_of_injective _ inj

end UnaryCycleGuess
