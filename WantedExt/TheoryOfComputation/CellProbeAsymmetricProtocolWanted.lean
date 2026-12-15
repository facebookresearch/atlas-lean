/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.CellProbe
public import MathlibExt.Computability.CommunicationComplexity.Asymmetric

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.TheoryOfComputation.CellProbeAsymmetricProtocolWanted

open MathlibExt.Computability.CommunicationComplexity Cslib.Algorithms.Lean.CellProbe

/-- The speakers of the bits announced along the run of a protocol on `(x, y)`, in order:
`true` for a bit Alice announces and `false` for a bit Bob announces. -/
def speakers {X Y : Type*} : Protocol X Y → X → Y → List Bool
  | .output _, _, _ => []
  | .alice g p₀ p₁, x, y => true :: if g x then speakers p₁ x y else speakers p₀ x y
  | .bob g p₀ p₁, x, y => false :: if g y then speakers p₁ x y else speakers p₀ x y

/-- The number of maximal blocks of equal consecutive entries of a list: the number of messages
when consecutive bits of one speaker form one message. -/
def runCount : List Bool → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: rest => (if a = b then 0 else 1) + runCount (b :: rest)

/-- **Static cell-probe structures yield asymmetric protocols.** Let `f : D × Q → A` be a
static problem with a static cell-probe structure (`staticCellProbeStructure`) with `S` cells
of `w` bits and query time `t`. In the communication problem Alice holds the query `q` and Bob
the input `d`. Then:

1. there are a protocol and a function giving Alice's answer from her query and the
   transcript, such that on every input Alice announces at most `t ⌈log₂ S⌉` bits, Bob at most
   `t w` bits, the run consists of at most `2 t` messages (maximal blocks of bits of one
   speaker), and Alice's answer is `f (d, q)`;
2. if `A = Bool`, there is a protocol that computes `f`, its output determined by the
   transcript, in which Alice announces at most `t ⌈log₂ S⌉ + 1` bits and Bob at most `t w`
   bits: a `[t ⌈log₂ S⌉ + 1, t w]`-protocol (`Protocol.IsABProtocol`);
3. for `f (y, x) = x ⊕ y` on bits, with Alice holding `x` and Bob `y`, a static cell-probe
   structure with one cell of one bit and query time `1` holding `y`, and a protocol and
   answer function as in item 1 for `S = w = t = 1` whose transcript on every input is Bob's
   bit `y` alone: Alice, not the transcript, knows the answer.

`⌈log₂ S⌉` is `Nat.clog 2 S`.

Source: [P. B. Miltersen, N. Nisan, S. Safra and A. Wigderson, *On Data Structures and
Asymmetric Communication Complexity*, BRICS Report RS-94-41 (§1 and §2, Lemma 1,
pp. 1–4)][miltersen1994asymmetric], which defines `[a, b]`- and `[t, a, b]_A`-protocols for
Boolean problems and states (Lemma 1, from Miltersen's earlier work) that a structure with
parameters `s`, `b` and `t` gives a `[2t, ⌈log s⌉, b]_A`-protocol: at most `2t` messages,
Alice first, each of Alice's messages at most `⌈log s⌉` bits and each of Bob's at most `b`
bits. The statement here bounds the totals sent by each player and the number of messages,
as the planned page does, without requiring Alice to speak first. -/
public theorem_wanted cell_probe_to_asymmetric_protocol :
    (∀ {D Q A : Type} (f : D × Q → A) (S w t : ℕ),
      staticCellProbeStructure D Q A f S w t →
        ∃ (p : Protocol Q D) (answer : Q → List Bool → A),
          p.IsABProtocol (t * Nat.clog 2 S) (t * w) ∧
          (∀ q d, runCount (speakers p q d) ≤ 2 * t) ∧
          ∀ q d, answer q (p.transcript q d) = f (d, q)) ∧
    (∀ {D Q : Type} (f : D × Q → Bool) (S w t : ℕ),
      staticCellProbeStructure D Q Bool f S w t →
        ∃ p : Protocol Q D,
          p.IsABProtocol (t * Nat.clog 2 S + 1) (t * w) ∧ p.Computes fun q d => f (d, q)) ∧
    Nonempty (staticCellProbeStructure Bool Bool Bool (fun yx => xor yx.2 yx.1) 1 1 1) ∧
      ∃ (p : Protocol Bool Bool) (answer : Bool → List Bool → Bool),
        p.IsABProtocol (1 * Nat.clog 2 1) (1 * 1) ∧
        (∀ x y, runCount (speakers p x y) ≤ 2 * 1) ∧
        (∀ x y, answer x (p.transcript x y) = xor x y) ∧
        ∀ x y, p.transcript x y = [y]

end MathlibExt.TheoryOfComputation.CellProbeAsymmetricProtocolWanted
