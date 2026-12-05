/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Multi-tape automata on infinite words
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.MultiTapeInfiniteWordsWanted

/-!
# Multi-tape automata on infinite words

A `d`-tape automaton reads `d` infinite words in parallel: every transition
consumes a nonempty word on every tape, possibly of different lengths, and a
configuration (an infinite word over the product alphabet) is accepted from a
state if some infinite run spells it out on all tapes. A state is *universal*
if it accepts every configuration; a finite word is a *universal prefix* for a
state if every infinite continuation of it is accepted.

The different lengths on different tapes are what make the model powerful: with
equal lengths on every transition it is no more powerful than a finite
automaton on the product alphabet (Remark 2.2 of the source, an informal
observation recorded here as prose, not as a formal claim).

Indexing follows the page: configurations and tapes are `0`-based, runs are
`0`-indexed sequences of transitions.
-/

/-- **A `d`-tape automaton.** `Q` is the finite set of states and `trans` the
finite set of transitions, each reading a nonempty word on every tape (there
are no `ε`-transitions). -/
structure MultiTapeAutomaton (d : ℕ) (A : Fin d → Type*) (Q : Type*) [Finite Q]
    [∀ k, Finite (A k)] where
  /-- The transition relation: source, target, and one word per tape. -/
  trans : Set (Q × Q × ((k : Fin d) → List (A k)))
  /-- There are finitely many transitions. -/
  trans_finite : trans.Finite
  /-- Every transition reads a nonempty word on every tape. -/
  trans_nonempty : ∀ t ∈ trans, ∀ k, t.2.2 k ≠ []

/-- **Spelling an infinite word.** `Spells w s` says the infinite concatenation
`w 0 ++ w 1 ++ ⋯` equals the stream `s`, witnessed by the cumulative-length
segmentation `pos`. -/
def Spells {α : Type*} (w : ℕ → List α) (s : ℕ → α) : Prop :=
  ∃ pos : ℕ → ℕ,
    pos 0 = 0 ∧
      (∀ n, pos (n + 1) = pos n + (w n).length) ∧
      ∀ n j (h : j < (w n).length), s (pos n + j) = (w n).get ⟨j, h⟩

/-- **Runs.** An infinite sequence of transitions of `M` starting at `q`, with
consecutive transitions chained target-to-source. -/
def IsRun {d : ℕ} {A : Fin d → Type*} {Q : Type*} [Finite Q] [∀ k, Finite (A k)]
    (M : MultiTapeAutomaton d A Q) (q : Q)
    (t : ℕ → Q × Q × ((k : Fin d) → List (A k))) : Prop :=
  (t 0).1 = q ∧ (∀ n, (t n).2.1 = (t (n + 1)).1) ∧ ∀ n, t n ∈ M.trans

/-- **`q`-acceptance.** `c` is accepted from `q` if some infinite run from `q`
spells out every tape of `c`. -/
def IsAccepted {d : ℕ} {A : Fin d → Type*} {Q : Type*} [Finite Q]
    [∀ k, Finite (A k)] (M : MultiTapeAutomaton d A Q) (q : Q)
    (c : ℕ → ((k : Fin d) → A k)) : Prop :=
  ∃ t, IsRun M q t ∧ ∀ k, Spells (fun n => (t n).2.2 k) (fun n => c n k)

/-- **Universal states.** `q` is universal if every configuration is
`q`-accepted. -/
def IsUniversal {d : ℕ} {A : Fin d → Type*} {Q : Type*} [Finite Q]
    [∀ k, Finite (A k)] (M : MultiTapeAutomaton d A Q) (q : Q) : Prop :=
  ∀ c, IsAccepted M q c

/-- **Finite prefix before an infinite continuation.** -/
def appendStream {σ : Type*} (x : List σ) (y : ℕ → σ) : ℕ → σ :=
  fun n => if h : n < x.length then x.get ⟨n, h⟩ else y (n - x.length)

/-- **Universal prefixes.** `x` is a universal prefix for `q` if `x ++ y` is
`q`-accepted for every infinite continuation `y`. -/
def IsUniversalPrefix {d : ℕ} {A : Fin d → Type*} {Q : Type*}
    [Finite Q] [∀ k, Finite (A k)] (M : MultiTapeAutomaton d A Q) (q : Q)
    (x : List ((k : Fin d) → A k)) : Prop :=
  ∀ y, IsAccepted M q (appendStream x y)

/-- **The automaton of Example 2.4.** The `1`-tape, `1`-state automaton over
`{0, 1}` (`false` and `true`) whose transitions are labelled `1`, `10` and `00`. -/
def separatingAutomaton : MultiTapeAutomaton 1 (fun _ => Bool) Unit where
  trans := {((), (), fun _ => [true]), ((), (), fun _ => [true, false]),
    ((), (), fun _ => [false, false])}
  trans_finite := ((Set.finite_singleton _).insert _).insert _
  trans_nonempty := by
    rintro t (rfl | rfl | rfl) k <;> simp

/-- **A universal prefix without a universal state.** In the automaton of
Example 2.4, the word `1` is a universal prefix for its state, every
configuration starting with `01` is rejected, and so its state is not universal.

Source: T. Jolivet and J. Kari, "Undecidable properties of self-affine sets
and multi-tape automata", in *Mathematical Foundations of Computer Science
2014*, Lecture Notes in Computer Science 8634, pp. 352–364, Springer, 2014,
doi:10.1007/978-3-662-44522-8_30 (numbering of arXiv:1401.0705v2: Section 2.3
and Example 2.4). -/
theorem_wanted universalPrefix_and_not_isUniversal_separatingAutomaton :
    IsUniversalPrefix separatingAutomaton () [fun _ => true] ∧
      (∀ c : ℕ → (Fin 1 → Bool),
        c 0 = (fun _ => false) → c 1 = (fun _ => true) →
          ¬IsAccepted separatingAutomaton () c) ∧
      ¬IsUniversal separatingAutomaton ()

end Cslib.MultiTapeInfiniteWordsWanted
