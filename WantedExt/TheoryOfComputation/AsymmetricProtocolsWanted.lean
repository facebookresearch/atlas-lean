/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.CommunicationComplexity.Randomized

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

/-- The numbers of bits sent by Alice and Bob, respectively, on an input pair. -/
def Protocol.bitsSent {X Y : Type*} : Protocol X Y → X → Y → ℕ × ℕ
  | .output _, _, _ => (0, 0)
  | .alice g p₀ p₁, x, y =>
      let c := if g x then p₁.bitsSent x y else p₀.bitsSent x y
      (c.1 + 1, c.2)
  | .bob g p₀ p₁, x, y =>
      let c := if g y then p₁.bitsSent x y else p₀.bitsSent x y
      (c.1, c.2 + 1)

/-- A deterministic protocol with worst-case communication budgets `a` and `b`. -/
def Protocol.IsABProtocol {X Y : Type*} (p : Protocol X Y) (a b : ℕ) : Prop :=
  ∀ x y, (p.bitsSent x y).1 ≤ a ∧ (p.bitsSent x y).2 ≤ b

/-- A public-coin protocol obeying the budgets for every shared random string. -/
def PublicCoinProtocol.IsABProtocol {X Y R : Type*}
    (P : PublicCoinProtocol X Y R) (a b : ℕ) : Prop :=
  ∀ r, (P.run r).IsABProtocol a b

/-- A rectangle on which the Boolean function is identically `true`. -/
def IsOneRectangle {X Y : Type*} (f : X → Y → Bool) (A : Set X) (B : Set Y) : Prop :=
  Set.EqOn (Function.uncurry f) (fun _ => true) (A ×ˢ B)

/-- **Asymmetric `[a, b]`-protocols and `1`-rectangles.** On every input, Alice sends at
most `a` bits in total and Bob sends at most `b` bits in total. The sum of the two counts
equals the length of the existing protocol transcript. Thus an `[a, b]`-protocol has
transcript length at most `a + b` on every input. For a public-coin protocol, this bound
holds for every shared random string. A rectangle `A × B` is a `1`-rectangle exactly when
it is contained in the preimage of `{true}` under `Function.uncurry f`.

The public-coin model here uses a nonempty finite type of uniformly sampled shared random
strings. The communication budgets are independent of the accuracy requirement; the page
specifies no error threshold. Deterministic correctness can be imposed with
`Protocol.Computes`, and randomized error with `PublicCoinProtocol.errorProb`.

Source: P. B. Miltersen, N. Nisan, S. Safra, and A. Wigderson, "On Data Structures and
Asymmetric Communication Complexity", Journal of Computer and System Sciences 57(1)
(1998), 37–49; ATLAS, "Asymmetric [a, b]-protocols". -/
public theorem_wanted asymmetric_protocols_wanted {X Y R : Type*}
    [Fintype R] [Nonempty R] (f : X → Y → Bool) (p : Protocol X Y)
    (P : PublicCoinProtocol X Y R) (a b : ℕ) (A : Set X) (B : Set Y) :
    (∀ x y, (p.bitsSent x y).1 + (p.bitsSent x y).2 = (p.transcript x y).length) ∧
    (p.IsABProtocol a b → ∀ x y, (p.transcript x y).length ≤ a + b) ∧
    (P.IsABProtocol a b → ∀ r x y, ((P.run r).transcript x y).length ≤ a + b) ∧
    (IsOneRectangle f A B ↔ A ×ˢ B ⊆ (Function.uncurry f) ⁻¹' {true})

end MathlibExt.Computability.CommunicationComplexity
