/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi

/-!
# One tape for finitely many tracks with a common head

The source stores the tracks separately, indexed first by track and then by position. The target
is the existing `CSLibExt.Computability.OneTapeMachine.Machine`. Its tape is indexed only by
position; a symbol is a finite code for the entire column. Both machines use integer positions,
allow stationary moves, and fix accepting and rejecting configurations. In particular, neither
machine crashes on moving left from zero. `iterate_step_encode` concerns these two-sided machines,
not a change of tape boundary convention.
-/

@[expose] public section

namespace CSLibExt.Computability.OneTapeMachine.Multitrack

variable {k q : ℕ} {Γ : Fin k → Type*}

/-- **Shared-head transition table.** With $k$ tracks of alphabets $\Gamma_i$ and $q+3$ states,
a rule reads the state and the column under the common head. It gives a new state, one symbol to
write on each track, and a single move (left, stay or right). States 0, 1 and 2 are the initial,
accepting and rejecting states; the entries for 1 and 2 are not executed.

Source: Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016,
compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Shared-head rule;
stationary moves and numbered states follow the ATLAS one-tape model. -/
abbrev Rule (q : ℕ) {k : ℕ} (Γ : Fin k → Type*) :=
  Fin (q + 3) → (∀ i, Γ i) → Fin (q + 3) × (∀ i, Γ i) × Move

/-- **Configuration of separate tracks with a shared head.** There is one of $q+3$ states, one
integer head position, and, for each of $k$ tracks, a function giving its symbol at every integer
position. This configuration space permits arbitrary contents, including finite words on otherwise
blank tracks.

Source: Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016,
compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Separate track contents
and common head; integer positions and unrestricted contents are the two-sided variant here. -/
@[ext] structure Config (q : ℕ) {k : ℕ} (Γ : Fin k → Type*) where
  state : Fin (q + 3)
  head : ℤ
  tracks : (i : Fin k) → ℤ → Γ i

/-- **A simultaneous track step.** In a nonhalting state the transition reads all tracks at the
common head, writes one symbol per track there, changes state and displaces the common head by
$-1$, $0$ or $1$. States 1 and 2 are absorbing.

Source: Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016,
compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Simultaneous read and
write; this ATLAS variant uses a two-sided tape, permits staying put and fixes halted states. -/
def step (δ : Rule q Γ) (c : Config q Γ) : Config q Γ :=
  if c.state = 1 ∨ c.state = 2 then c else
    let (p, w, d) := δ c.state (fun i ↦ c.tracks i c.head)
    ⟨p, c.head + d.displacement, fun i ↦ Function.update (c.tracks i) c.head (w i)⟩

variable [∀ i, Inhabited (Γ i)]

/-- **Initial tape contents from separate words.** In state 0 with the head at zero, track $i$
contains its prescribed finite word starting at zero and its own default blank everywhere else.
In particular, giving empty words on the auxiliary tracks leaves them blank.

Source: Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016,
compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Generalizes the
first-track input and blank auxiliary tracks to separate initial words on two-sided tracks. -/
def ofWords (q : ℕ) (words : (i : Fin k) → List (Γ i)) : Config q Γ where
  state := 0
  head := 0
  tracks i z := if 0 ≤ z then (words i)[z.toNat]?.getD default else default

variable [∀ i, Fintype (Γ i)]

/-- **Finite column alphabet.** A column of $k$ finite pointed alphabets is encoded injectively
as a numbered symbol. The all-blank column has code zero. The alphabet has the cardinality of
the product, padded to three symbols if smaller, as required by the ATLAS one-tape machine.

Source: Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016,
compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Finite product
alphabet; the numbering and minimum alphabet size belong to the target model. -/
noncomputable def columnCode : (∀ i, Γ i) ↪ Fin (Fintype.card (∀ i, Γ i) - 3 + 3) :=
  let e := Fintype.equivFin (∀ i, Γ i)
  let numbered := e.trans (Equiv.swap (e default) ⟨0, Fintype.card_pos⟩)
  numbered.toEmbedding.trans (Fin.castLEEmb (by omega))

/-- **Blank column.** The tuple of all track blanks has single-tape code zero.

Source: Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016,
compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The product blank,
numbered zero as in the ATLAS one-tape model. -/
@[simp] theorem columnCode_blank : columnCode (Γ := Γ) default = 0 := by
  apply Fin.ext
  simp [columnCode]

/-- **Single-tape simulator.** For $k$ finite track alphabets with specified blanks, the simulator
uses the same $q+3$ states and reads and writes a code for a full column in a single transition.
It makes the move specified by the shared-head rule. An unused padding symbol reads as the
all-blank column. The underlying machine has a two-sided tape and absorbing accept/reject states.

Source: Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016,
compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Product-symbol
simulation on the ATLAS two-sided machine, without the lecture's left-boundary crash. -/
noncomputable def compile (δ : Rule q Γ) : Machine where
  extraStates := q
  extraSymbols := Fintype.card (∀ i, Γ i) - 3
  transition p a :=
    let (p', w, d) := δ p ((Function.partialInv columnCode a).getD default)
    (p', columnCode w, d)

/-- **Configuration encoding.** The product-symbol tape contains at every integer position $z$
the code for the tuple of the separate tracks' symbols at $z$. The state, including the two
halting states, and the absolute head position are unchanged.

Source: Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016,
compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The column
representation, here with numbered symbols at integer positions. -/
noncomputable def encode (δ : Rule q Γ) (c : Config q Γ) : Configuration (compile δ) :=
  ⟨c.state, c.head, fun z ↦ columnCode (fun i ↦ c.tracks i z)⟩

/-- **Initial single-tape contents for separate words.** At a nonnegative position the encoded
initial tape contains the code for the symbols at that index in the $k$ words, with a blank on
each track whose word has ended. All negative positions contain the target blank, zero.

Source: Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016,
compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Column encoding of
initial contents, generalized to separate words of different lengths on two-sided tracks. -/
theorem encode_ofWords_tape (δ : Rule q Γ) (words : (i : Fin k) → List (Γ i)) (z : ℤ) :
    (encode δ (ofWords q words)).tape z =
      if 0 ≤ z then columnCode (Γ := Γ) (fun i ↦ (words i)[z.toNat]?.getD default) else 0 := by
  by_cases hz : 0 ≤ z
  · simp only [encode, ofWords, hz, ite_true]
    rfl
  · simp only [encode, ofWords, hz, ite_false]
    exact columnCode_blank

/-- **Faithfulness of the column representation.** Two configurations of $k$ finite pointed
tracks with a shared head have the same single-tape encoding exactly when their states, head
positions and all individual track contents agree.

Source: Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016,
compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Erickson describes the
product-symbol representation for a shared head on a semi-infinite tape; injectivity for the
two-sided configuration space is proved here. -/
theorem encode_injective (δ : Rule q Γ) : Function.Injective (encode δ) := by
  intro c b h
  apply Config.ext (congrArg Configuration.state h) (congrArg Configuration.head h)
  funext i z
  have hz := congrArg (fun x : Configuration (compile δ) ↦ x.tape z) h
  exact congrFun (columnCode.injective hz) i

/-- **One step commutes with column encoding.** For every shared-head transition table on $k$
finite pointed alphabets and every two-sided configuration, one ATLAS one-tape step from the
encoded configuration gives precisely the encoding of the simultaneous track step. A step fixes
an accepting or rejecting configuration on both sides.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 6, §6.6, “Multiple
Tracks”, p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
lecture describes representing a fixed number of shared tracks by a product alphabet on a
semi-infinite tape. The exact step identity on a two-sided tape with stationary moves and
absorbing halted states is proved here. -/
theorem step_encode (δ : Rule q Γ) (c : Config q Γ) :
    OneTapeMachine.step (compile δ) (encode δ c) = encode δ (step δ c) := by
  by_cases halt : c.state = 1 ∨ c.state = 2
  · rw [OneTapeMachine.step_of_halted _ (show Halted (encode δ c) from halt)]
    simp [step, halt]
  · have running : ¬((encode δ c).state = 1 ∨ (encode δ c).state = 2) := halt
    rw [OneTapeMachine.step, ite_eq_right running]
    simp only [encode, compile, step, halt, ite_false,
      Function.partialInv_left columnCode.injective, Option.getD_some]
    congr 1
    funext z
    by_cases hz : z = c.head <;> simp [Function.update, hz]

/-- **Exact simulation of any finite number of shared-head steps.** From any configuration of $k$
tracks with finite pointed alphabets, the ordinary single-tape configuration after $n$ steps is
the encoding of the separate-track configuration after exactly $n$ steps, for every $n\ge 0$.
State and absolute head position agree, and each target cell encodes the entire column there.
Both machines use two-sided tapes and leave accepting and rejecting configurations fixed.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 6, §6.6, “Multiple
Tracks”, p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
lecture describes representing a fixed number of shared tracks by a product alphabet on a
semi-infinite tape. Exact agreement after every finite number of steps, including for
unrestricted initial contents on the two-sided tape, is proved here. -/
theorem iterate_step_encode (δ : Rule q Γ) (c : Config q Γ) (n : ℕ) :
    (OneTapeMachine.step (compile δ))^[n] (encode δ c) = encode δ ((step δ)^[n] c) :=
  (Function.Semiconj.iterate_right (fun x ↦ (step_encode δ x).symm) n c).symm

end CSLibExt.Computability.OneTapeMachine.Multitrack
