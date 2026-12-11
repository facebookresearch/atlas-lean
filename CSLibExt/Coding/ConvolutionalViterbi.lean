/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.Sequential
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# Binary convolutional encoders and Viterbi maximum-likelihood decoding

Reference: D. J. C. MacKay, [*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
§§48.1–48.3, pp. 574–578, especially Figures 48.1 and 48.6.
-/

public section

namespace Cslib.CodingTheory.Convolutional.BinaryTrellis

variable {N : ℕ} {O A : Type*} (next : Fin N → Bool → Fin N)
  (extend : O → Fin N → Bool → A → A) (terminal : Fin N → A)

/-- Evaluate a labelled path from its starting state, including its terminal score. On unequal
lengths only the matched prefix is scored; the decoder specification uses equal lengths. -/
private def wordScore : List O → Fin N → List Bool → A
  | o :: os, s, b :: bs => extend o s b (wordScore os (next s b) bs)
  | _, s, _ => terminal s

variable [LinearOrder A]

private def better (x y : A × List Bool) := if y.1 ≤ x.1 then x else y

private def branch (o : O) (s : Fin N) (v : Vector (A × List Bool) N) (b : Bool) : A × List Bool :=
  let tail := v[next s b]
  (extend o s b tail.1, b :: tail.2)

/-- Compare the two labelled branches at each state using the supplied suffix table.
Prepend the chosen bit to the stored tail. -/
private def stage (o : O) (v : Vector (A × List Bool) N) : Vector (A × List Bool) N :=
  Vector.ofFn fun s ↦ better (branch next extend o s v false) (branch next extend o s v true)

/-- Tabulate a score and an attaining input in one reverse pass, taking the false branch
on ties. The score is optimal when every branch extension is monotone in the suffix score. -/
private def decode (obs : List O) (start : Fin N) : A × List Bool :=
  (obs.foldr (stage next extend) (Vector.ofFn fun s ↦ (terminal s, [])))[start]

/-- If every branch extension is monotone in the suffix score, the decoder returns one bit
per observation and attains a score at least as large as every equal-length input's score
from the same starting state. -/
private theorem decode_spec (hmono : ∀ o s b, Monotone (extend o s b))
    (obs : List O) (start : Fin N) :
    let ans := decode next extend terminal obs start
    ans.2.length = obs.length ∧ wordScore next extend terminal obs start ans.2 = ans.1 ∧
      ∀ w : List Bool, w.length = obs.length →
        wordScore next extend terminal obs start w ≤ ans.1 := by
  induction obs generalizing start with
  | nil =>
    simp [decode, wordScore]
  | cons o os ih =>
    let cand (b : Bool) : A × List Bool :=
      let t := decode next extend terminal os (next start b)
      (extend o start b t.1, b :: t.2)
    have eqn : decode next extend terminal (o :: os) start = better (cand false) (cand true) := by
      simp [decode, stage, branch, cand]
    have att (b : Bool) : (cand b).2.length = (o :: os).length ∧
        wordScore next extend terminal (o :: os) start (cand b).2 = (cand b).1 := by
      obtain ⟨hlen, hscore, -⟩ := ih (next start b)
      exact ⟨congrArg Nat.succ hlen, congrArg (extend o start b) hscore⟩
    have bound (b : Bool) (bs : List Bool) (hlen : bs.length = os.length) :
        wordScore next extend terminal (o :: os) start (b :: bs) ≤ (cand b).1 :=
      hmono o start b ((ih (next start b)).2.2 bs hlen)
    dsimp only
    rw [eqn]
    have choice : ∃ b, better (cand false) (cand true) = cand b ∧ ∀ j, (cand j).1 ≤ (cand b).1 := by
      unfold better
      split <;> rename_i h
      · exact ⟨false, rfl, fun j ↦ by cases j <;> first | exact le_rfl | exact h⟩
      · exact ⟨true, rfl, fun j ↦ by cases j <;> first | exact le_rfl | exact le_of_not_ge h⟩
    obtain ⟨b, he, hb⟩ := choice
    rw [he]
    refine ⟨(att b).1, (att b).2, ?_⟩
    intro w hlen
    cases w with
    | nil => simp at hlen
    | cons j js => exact (bound j js (Nat.succ.inj hlen)).trans (hb j)

end Cslib.CodingTheory.Convolutional.BinaryTrellis

namespace Cslib.CodingTheory.Convolutional
open Cslib.Automata Finset

variable {m b : ℕ}

/-- **Taps of a binary convolutional encoder.** With $m$ memory bits, a feedback mask selects
which stored bits are added modulo two to the input before shifting. Each of the $b$ output
coordinates may tap the previous register, the new feedback-adjusted bit, and the input bit.

Source: D. J. C. MacKay,
[*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
Cambridge University Press 2003, online Version 7.2 of March 28, 2005, §48.2, pp. 575–576,
for two-output encoders; the description with any output width is this definition's. -/
structure Taps (m b : ℕ) where
  /-- Stored-bit taps for feedback. -/
  feedback : BitVec m
  /-- Stored-bit taps for each output coordinate. -/
  output : Fin b → BitVec m
  /-- Include the feedback-adjusted input in this output. -/
  pushed : Fin b → Bool
  /-- Include the raw input in this output. -/
  direct : Fin b → Bool

/-- XOR of the selected register bits (the low bit of their population count). -/
private def parity (mask s : BitVec m) : Bool := (mask &&& s).cpop.getLsbD 0

/-- **Binary convolutional encoder.** On each input bit, form the feedback-adjusted bit,
shift it into the register, and emit the $b$ tap parities. The initial register is zero.

Source: D. J. C. MacKay,
[*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
Cambridge University Press 2003, online Version 7.2 of March 28, 2005, §48.2, pp. 574–576,
for the two-output case; arbitrary output width is this definition's. -/
def machine (g : Taps m b) : MealyMachine (BitVec m) Bool (Fin b → Bool) where
  start := 0
  step s u :=
    let v := u ^^ parity g.feedback s
    ((s <<< 1) ||| (BitVec.ofBool v).setWidth m,
      fun j ↦ parity (g.output j) s ^^ (g.pushed j && v) ^^ (g.direct j && u))

/-- Transition on the integer state index used by the trellis table. -/
private def next (g : Taps m b) (s : Fin (2 ^ m)) (u : Bool) : Fin (2 ^ m) :=
  ((machine g).step (BitVec.ofFin s) u).1.toFin

/-- Output block on this labelled edge. The full encoded word is `(machine g).transduce bits`. -/
private def emit (g : Taps m b) (s : Fin (2 ^ m)) (u : Bool) : Fin b → Bool :=
  ((machine g).step (BitVec.ofFin s) u).2

/-- One Hamming branch metric in the argument order needed by `BinaryTrellis.decode`. -/
private def edgeCost (g : Taps m b) (obs : Fin b → Bool) (s : Fin (2 ^ m)) (u : Bool) : ℕ :=
  hammingDist (emit g s u) obs

@[simp] private theorem runOut_cons (g : Taps m b) (s : Fin (2 ^ m)) (u : Bool) (us : List Bool) :
    (machine g).runOut (BitVec.ofFin s) (u :: us) =
      emit g s u :: (machine g).runOut (BitVec.ofFin (next g s u)) us := rfl

@[simp] private theorem runOut_length (g : Taps m b) (s : Fin (2 ^ m)) (us : List Bool) :
    ((machine g).runOut (BitVec.ofFin s) us).length = us.length := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih => rw [runOut_cons, List.length_cons, ih, List.length_cons]

/-- Product of the match and mismatch factors for one pair of blocks. -/
private noncomputable def blockLikelihood (ε : ℝ) (x y : Fin b → Bool) : ℝ :=
  ∏ j, if x j ≠ y j then ε else 1 - ε

private theorem blockLikelihood_eq (ε : ℝ) (x y : Fin b → Bool) :
    blockLikelihood ε x y = ε ^ hammingDist x y * (1 - ε) ^ (b - hammingDist x y) := by
  rw [blockLikelihood, prod_ite, prod_const, prod_const]
  have h := univ.card_filter_add_card_filter_not (fun i ↦ x i ≠ y i)
  simp only [card_univ, Fintype.card_fin] at h
  unfold hammingDist
  congr 2
  omega

/-- **Trellis Hamming cost.** Sum the Hamming distances between corresponding blocks of
the encoded and received sequences, stopping at the end of the shorter sequence.

Source: D. J. C. MacKay,
[*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
Cambridge University Press 2003, online Version 7.2 of March 28, 2005, §48.3, p. 578, for
equal-length sequences of two-bit blocks; the truncation at the shorter sequence and
arbitrary block width are this definition's. -/
def distance : List (Fin b → Bool) → List (Fin b → Bool) → ℕ
  | x :: xs, y :: ys => hammingDist x y + distance xs ys
  | _, _ => 0

/-- **Bit-product score for a binary symmetric channel.** For a real parameter $f$, multiply
$f$ for each mismatch and $1-f$ for each match over corresponding blocks, stopping when
either sequence ends. For independent flips with probability $0 \le f \le 1$, this is the
likelihood of the paired observations given the paired transmitted bits.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*,
[fourth printing, v7.2](https://inference.org.uk/mackay/itprnn/booktext.txt), Ch. 1
(three-bit repetition decoder) for the factors and §48.3, p. 578, for the two-bit trellis.
Arbitrary block width and truncation at the shorter sequence are conventions here. -/
noncomputable def likelihood (ε : ℝ) : List (Fin b → Bool) → List (Fin b → Bool) → ℝ
  | x :: xs, y :: ys => blockLikelihood ε x y * likelihood ε xs ys
  | _, _ => 1

private lemma blockDist_le (x y : Fin b → Bool) : hammingDist x y ≤ b := by
  simpa using (hammingDist_le_card_fintype (x := x) (y := y))

private theorem distance_le (xs ys : List (Fin b → Bool)) : distance xs ys ≤ b * xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact Nat.zero_le _
  | cons x xs ih =>
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      change hammingDist x y + distance xs ys ≤ b * (xs.length + 1)
      rw [Nat.mul_succ, Nat.add_comm (b * xs.length)]
      exact Nat.add_le_add (blockDist_le x y) (ih ys)

/-- The actual independent bit-product depends only on the total number of disagreements. -/
private theorem likelihood_eq (ε : ℝ) (xs ys : List (Fin b → Bool)) (hlen : xs.length = ys.length) :
    likelihood ε xs ys = ε ^ distance xs ys * (1 - ε) ^ (b * xs.length - distance xs ys) := by
  induction xs generalizing ys with
  | nil => simp [likelihood, distance]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hb := blockDist_le x y
      have ht := distance_le xs ys
      have he : b * xs.length + b - (hammingDist x y + distance xs ys) =
          (b - hammingDist x y) + (b * xs.length - distance xs ys) := by omega
      rw [likelihood, blockLikelihood_eq, ih _ (Nat.succ.inj hlen), distance, List.length_cons,
        Nat.mul_succ, he, pow_add, pow_add]; ring

/-- Monotonicity without division by `ε` or `1-ε`, including the noiseless and fair channels. -/
private theorem powLikelihood_le {ε : ℝ} (h₀ : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) {L d d' : ℕ}
    (hd : d ≤ d') (hL : d' ≤ L) : ε ^ d' * (1 - ε) ^ (L - d') ≤ ε ^ d * (1 - ε) ^ (L - d) := by
  have hstep : ε ≤ 1 - ε := by linarith
  have hn := h₀.trans hstep
  calc
    _ = ε ^ d * ε ^ (d' - d) * (1 - ε) ^ (L - d') := by rw [← pow_add, Nat.add_sub_of_le hd]
    _ ≤ ε ^ d * (1 - ε) ^ (d' - d) * (1 - ε) ^ (L - d') := by gcongr
    _ = _ := by rw [mul_assoc, ← pow_add, show d' - d + (L - d') = L - d by omega]

/-- With a common received block sequence, lower Hamming cost always gives at least as great
likelihood. This one-way statement remains valid at `ε = 0` and `ε = 1/2`, where ties matter. -/
private theorem likelihood_antitone {ε : ℝ} (h₀ : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (xs zs ys : List (Fin b → Bool)) (hx : xs.length = ys.length) (hz : zs.length = ys.length)
    (hd : distance xs ys ≤ distance zs ys) : likelihood ε zs ys ≤ likelihood ε xs ys := by
  rw [likelihood_eq ε _ _ hz, likelihood_eq ε _ _ hx, hz, hx]
  exact powLikelihood_le h₀ hhalf hd (hz ▸ distance_le zs ys)

/-- Closed form of the bit-product score for the encoder output from a given initial state. -/
private theorem likelihood_runOut (g : Taps m b) (ε : ℝ) (s : Fin (2 ^ m)) (us : List Bool)
    (ys : List (Fin b → Bool)) (hlen : us.length = ys.length) :
    let xs := (machine g).runOut (BitVec.ofFin s) us
    likelihood ε xs ys = ε ^ distance xs ys * (1 - ε) ^ (b * us.length - distance xs ys) := by
  dsimp only
  simpa only [runOut_length] using
    likelihood_eq ε ((machine g).runOut (BitVec.ofFin s) us) ys ((runOut_length ..).trans hlen)

end Cslib.CodingTheory.Convolutional

namespace Cslib.CodingTheory.Convolutional

open OrderDual
variable {m b : ℕ}

private def extendCost (g : Taps m b) (o : Fin b → Bool) (s : Fin (2 ^ m)) (i : Bool)
    (z : ℕᵒᵈ) : ℕᵒᵈ := toDual (edgeCost g o s i + ofDual z)

private lemma score_distance (g : Taps m b) (os : List (Fin b → Bool))
    (s : Fin (2 ^ m)) (w : List Bool) :
    ofDual (BinaryTrellis.wordScore (next g) (extendCost g) (fun _ ↦ toDual 0) os s w) =
      distance ((machine g).runOut (BitVec.ofFin s) w) os := by
  induction os generalizing s w with
  | nil => cases w <;> rfl
  | cons o os ih =>
    cases w with
    | nil => rfl
    | cons i w =>
      change edgeCost g o s i + _ = distance ((machine g).runOut _ (i :: w)) (o :: os)
      rw [runOut_cons, distance, ← ih]
      rfl

/-- **Viterbi decoder for a binary convolutional code.** Starting from the zero register,
return an input word with one bit per received block. For each suffix and each register
state, compare the two input branches by adding the number of mismatched output bits to
the best suffix cost; retain the lower-cost branch, preferring zero on ties.

Source: D. J. C. MacKay,
[*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
Cambridge University Press 2003, online Version 7.2 of March 28, 2005, §48.3, p. 578, for
the rate-$1/2$ trellis; arbitrary numbers of output bits per input bit are this
definition's. -/
def viterbi (g : Taps m b) (obs : List (Fin b → Bool)) : List Bool :=
  (BinaryTrellis.decode (next g) (extendCost g) (fun _ ↦ toDual 0) obs 0).2

/-- **Maximum-likelihood decoding on the binary symmetric channel.** For a zero-initialized
binary convolutional encoder with known observation length and unrestricted final state,
Viterbi decoding returns an input of that length. The encoded path minimizes Hamming distance
and maximizes the product likelihood of the received bits under independent channel flips
of probability $0\le f\le1/2$.

Source: D. J. C. MacKay,
[*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
Cambridge University Press 2003, online Version 7.2 of March 28, 2005, §48.3, p. 578, for
the rate-$1/2$ trellis; the statement for arbitrary register size and output-block width,
including likelihood ties, is proved here. -/
theorem viterbi_maximumLikelihood (g : Taps m b) (obs : List (Fin b → Bool)) {f : ℝ}
    (hf : 0 ≤ f) (hfhalf : f ≤ 1 / 2) :
    let u := viterbi g obs
    u.length = obs.length ∧ ∀ w : List Bool, w.length = obs.length →
      distance ((machine g).transduce u) obs ≤ distance ((machine g).transduce w) obs ∧
      likelihood f ((machine g).transduce w) obs ≤ likelihood f ((machine g).transduce u) obs := by
  intro u
  have hmono : ∀ o s i, Monotone (extendCost g o s i) := by
    intro o s i x y hxy
    exact Nat.add_le_add_left hxy _
  obtain ⟨hlen, heq, hbest⟩ := BinaryTrellis.decode_spec (next g) (extendCost g)
    (fun _ ↦ toDual 0) hmono obs 0
  refine ⟨hlen, fun w hw ↦ ?_⟩
  have hle := hbest w hw
  rw [← heq] at hle
  have hd : distance ((machine g).transduce u) obs ≤ distance ((machine g).transduce w) obs := by
    change distance ((machine g).runOut (BitVec.ofFin 0) u) obs ≤
      distance ((machine g).runOut (BitVec.ofFin 0) w) obs
    rw [← score_distance, ← score_distance]
    exact hle
  apply And.intro hd
  apply likelihood_antitone hf hfhalf _ _ _ _ _ hd
  · exact (runOut_length g 0 u).trans hlen
  · exact (runOut_length g 0 w).trans hw

end Cslib.CodingTheory.Convolutional
