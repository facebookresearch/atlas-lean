/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage
public import MathlibExt.Computability.Complexity
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Interactive proofs and arguments for functions

Justin Thaler, *Proofs, Arguments, and Zero-Knowledge*, manuscript dated July 18, 2023,
§3.1, Definition 3.1, and §3.2, Definition 3.2 (pp. 23–24).

The channel has a polynomial number of slots, each of polynomial bit capacity. A sender
can fill a slot with a shorter word, including the empty word; only the prefix fitting in
the slot goes on the wire. Fixed polynomial schedules include constant schedules and allow
padding. Tags and end markers below are for local computation, not extra messages.
-/

@[expose] public section

namespace Cslib.Crypto.Interaction

open MetaMathlibExt BitstringEncoding Turing Polynomial Framework

/-- Symbols on the local machine input: tagged bits of the common input, initial claim,
private tape and messages. An end marker delimits each message, even an empty one. -/
inductive Symbol where
  | input (b : Bool) | claim (b : Bool) | coin (b : Bool) | payload (b : Bool) | stop
  deriving DecidableEq, Fintype

/-- Local view of an interaction: the bitstring input, encoded claim, tape and chronological
message history. Supplying the empty tape gives precisely the public view. -/
def view (x y r : List Bool) (t : List (List Bool)) : List Symbol :=
  x.map .input ++ y.map .claim ++ r.map .coin ++ t.flatMap (fun m => m.map .payload ++ [.stop])

/-- A deterministic strategy supplies an initial value on the input alone. Its later replies
read only the public view. No running-time condition is imposed by the strategy type. -/
structure Strategy (R : Type) where
  claim : List Bool → R
  reply : List Symbol → List Bool

/-- A uniform verifier: two fixed polynomial-time multi-stack Turing computations, for
sending and deciding. The protocol fixes the first sender, the number of later messages,
the number of private fair bits, and the maximum bits per message as functions of input length
(the three numerical schedules are natural-coefficient polynomials). -/
structure Verifier where
  verifierFirst : Bool
  messages : Polynomial ℕ
  coins : Polynomial ℕ
  width : Polynomial ℕ
  send : List Symbol → List Bool
  accept : List Symbol → Bool
  sendTM : TM2ComputableInPolyTime id id send
  acceptTM : TM2ComputableInPolyTime id bitEncode accept

variable {R : Type} [BitstringEncoding R]

/-- The first `i` messages on a fixed verifier tape. The initial value is separate. A
verifier turn reads the tape; a prover turn receives only the public view, including the
previously transmitted (not merely proposed) words. -/
def Verifier.history (V : Verifier) (P : Strategy R) (x r : List Bool) : ℕ → List (List Bool)
  | 0 => []
  | i + 1 =>
    let t := V.history P x r i
    let y := bitEncode (P.claim x)
    let m := if V.verifierFirst = decide (i % 2 = 0) then V.send (view x y r t)
      else P.reply (view x y [] t)
    t ++ [m.take (V.width.eval x.length)]

/-- The history of `i` slots has exactly `i` messages and at most `i` times the slot
capacity in payload bits, regardless of the strategy or the contents of the tape. -/
theorem Verifier.history_bounds (V : Verifier) (P : Strategy R) (x r : List Bool) (i : ℕ) :
    (V.history P x r i).length = i ∧
      (V.history P x r i).flatten.length ≤ i * V.width.eval x.length := by
  induction i with
  | zero => simp [history]
  | succ i ih =>
    simp only [history, List.length_append, List.length_cons, List.length_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_take, ih.1, Nat.succ_mul]
    exact ⟨trivial, Nat.add_le_add ih.2 (min_le_left _ _)⟩

/-- For a fixed verifier and a finite range with a fixed bitstring encoding, there exists a
polynomial in input length such that, for every deterministic strategy, every input and
every tape (of any length), the bit length of the initial claim plus the total payload bits
in all scheduled messages is at most the polynomial evaluated at that input length. -/
theorem Verifier.communication_bound [Finite R] (V : Verifier) : ∃ q : Polynomial ℕ,
    ∀ (P : Strategy R) (x r : List Bool), (bitEncode (P.claim x)).length +
      (V.history P x r (V.messages.eval x.length)).flatten.length ≤ q.eval x.length := by
  classical
  let _ := Fintype.ofFinite R
  refine ⟨C (Finset.univ.sup (fun y : R => (bitEncode y).length)) + V.messages * V.width, ?_⟩
  intro P x r
  rw [eval_add, eval_C, eval_mul]
  exact Nat.add_le_add (Finset.le_sup (f := fun y : R => (bitEncode y).length)
    (Finset.mem_univ (P.claim x))) (V.history_bounds P x r _).2

private theorem length_view (x y r : List Bool) (t : List (List Bool)) :
    (view x y r t).length = x.length + y.length + r.length + t.flatten.length + t.length := by
  have aux : (t.flatMap (fun m => m.map Symbol.payload ++ [.stop])).length =
      t.flatten.length + t.length := by
    induction t with
    | nil => rfl
    | cons m t ih => simp [ih]; omega
  simp [view, aux, Nat.add_assoc]

/-- For a fixed verifier and finite encoded range, there exists a polynomial $q$ with the
following property. For every strategy, input of length $n$, tape of the scheduled length
and prefix of $i \leq k(n)$ messages, let $v_i$ be the supplied verifier view at that prefix.
Then $(k(n)+1)(p_s(|v_i|)+p_d(|v_i|)) \leq q(n)$, where $k$ is the message schedule and
$p_s,p_d$ are the send and decision machine clocks. -/
theorem Verifier.clock_bound [Finite R] (V : Verifier) : ∃ q : Polynomial ℕ,
    ∀ (P : Strategy R) (x r : List Bool) (i : ℕ), r.length = V.coins.eval x.length →
    i ≤ V.messages.eval x.length →
    let v := view x (bitEncode (P.claim x)) r (V.history P x r i)
    (V.messages.eval x.length + 1) *
      (V.sendTM.time.eval v.length + V.acceptTM.time.eval v.length) ≤ q.eval x.length := by
  classical
  let _ := Fintype.ofFinite R
  let c := Finset.univ.sup (fun y : R => (bitEncode y).length)
  let size := X + C c + V.coins + V.messages * V.width + V.messages
  refine ⟨(V.messages + 1) * ((V.sendTM.time + V.acceptTM.time).comp size), ?_⟩
  intro P x r i hr hi v
  have hc : (bitEncode (P.claim x)).length ≤ c :=
    Finset.le_sup (f := fun y : R => (bitEncode y).length) (Finset.mem_univ (P.claim x))
  obtain ⟨hlen, hbits⟩ := V.history_bounds P x r i
  have hb := hbits.trans (Nat.mul_le_mul_right _ hi)
  have hv : v.length ≤ size.eval x.length := by
    simp only [v, length_view, size, eval_add, eval_X, eval_C, eval_mul, hlen, hr]
    omega
  simp only [eval_add, eval_one, eval_mul, eval_comp]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (TM2Composition.eval_mono V.sendTM.time hv)
    (TM2Composition.eval_mono V.acceptTM.time hv))

/-- For fixed private bits, run the designated number of alternating messages and decide on
the resulting transcript with those very same bits. -/
def Verifier.out (V : Verifier) (P : Strategy R) (x tape : List Bool) : Bool :=
  V.accept (view x (bitEncode (P.claim x)) tape (V.history P x tape (V.messages.eval x.length)))

/-- Acceptance probability, sampling the finite private tape uniformly once per interaction. -/
noncomputable def Verifier.acceptance (V : Verifier) (P : Strategy R) (x : List Bool) : ℝ :=
  winProb ((Cslib.Probability.PMF.uniformOfFintype (Fin (V.coins.eval x.length) → Bool)).map
    fun r => V.out P x (List.ofFn r))

/-- Statistical and computational soundness bound wrong-claim acceptance on every input,
respectively for all deterministic strategies and for uniform polynomial-time ones.
Eventual computational soundness is a separate fixed-error variant with a length threshold
for each efficient strategy. -/
inductive Soundness where
  | statistical | computational | eventualComputational
  deriving DecidableEq

/-- In this bounded-channel model for functions on bitstrings with a finite encoded range,
the fixed errors `δc` and `δs` lie in `[0,1]`. On every input the prescribed computable
prover claims the correct value and is accepted with probability at least `1 - δc`; it
need not run in polynomial time. An interactive proof bounds the acceptance probability
by `δs` on every wrong-claim input for every deterministic strategy. An argument keeps
the same every-input bound, testing only strategies whose claim and reply both have
uniform polynomial-time Turing implementations. The separate `eventualComputational`
variant allows a length threshold per efficient strategy; it requires the fixed bound
on all wrong-claim inputs at or above that threshold. -/
def IsSystem [Finite R] (kind : Soundness) (V : Verifier) (P : Strategy R)
    (f : List Bool → R) (δc δs : ℝ) : Prop :=
  δc ∈ Set.Icc 0 1 ∧ δs ∈ Set.Icc 0 1 ∧
  Nonempty (TM2Computable id bitEncode P.claim) ∧ Nonempty (TM2Computable id id P.reply) ∧
  (∀ x, P.claim x = f x ∧ 1 - δc ≤ V.acceptance P x) ∧
  let bounded := fun (A : Strategy R) x => A.claim x ≠ f x → V.acceptance A x ≤ δs
  let efficient := fun (A : Strategy R) => Nonempty (TM2ComputableInPolyTime id bitEncode A.claim) ∧
    Nonempty (TM2ComputableInPolyTime id id A.reply)
  match kind with
  | .statistical => ∀ A x, bounded A x
  | .computational => ∀ A, efficient A → ∀ x, bounded A x
  | .eventualComputational => ∀ A, efficient A → ∃ N : ℕ, ∀ x, N ≤ x.length → bounded A x

/-- A statistical proof for a function with finite encoded range gives an argument with the
same verifier, prescribed prover and errors: restrict the strategies, not the inputs. -/
theorem IsSystem.toArgument [Finite R] {V : Verifier} {P : Strategy R} {f : List Bool → R}
    {δc δs : ℝ} (h : IsSystem .statistical V P f δc δs) :
    IsSystem .computational V P f δc δs := by
  obtain ⟨hc, hs, hclaim, hreply, hcomplete, hsound⟩ := h
  exact ⟨hc, hs, hclaim, hreply, hcomplete, fun A _ => hsound A⟩

/-- An argument for a function with finite encoded range satisfies the eventual condition
with the same verifier, prover and errors: take threshold zero for each efficient strategy. -/
theorem IsSystem.toEventual [Finite R] {V : Verifier} {P : Strategy R} {f : List Bool → R}
    {δc δs : ℝ} (h : IsSystem .computational V P f δc δs) :
    IsSystem .eventualComputational V P f δc δs := by
  obtain ⟨hc, hs, hclaim, hreply, hcomplete, hsound⟩ := h
  exact ⟨hc, hs, hclaim, hreply, hcomplete, fun A hA => ⟨0, fun x _ => hsound A hA x⟩⟩

end Cslib.Crypto.Interaction
