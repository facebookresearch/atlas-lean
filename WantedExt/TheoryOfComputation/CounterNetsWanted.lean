/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.DFA
public import MathlibExt.TheoryOfComputation.CounterNets

/-!
# Counter nets

A `k`-dimensional counter net is a nondeterministic finite automaton with `k`
counters over the natural numbers, where every transition changes the counters
by a fixed integer vector and there are no zero tests; a word is accepted when
some run from the zero vector reaches an accepting state without a counter
going negative.

The model (`CounterNet`, with runs, accepting runs and the accepted language)
is defined in `MathlibExt.TheoryOfComputation.CounterNets`; deterministic nets
are defined transparently below. The theorem
`isRegular_iff_exists_zeroCN_language` is proved in
`MathlibExt.TheoryOfComputation.CounterNets`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CounterNetsWanted

namespace CounterNet

/-- **Deterministic counter net.** A counter net with $k$ counters is *deterministic* ($k$-DCN)
when $|Q_0| = 1$ and each pair $(p, \sigma)$ has at most one transition. -/
def IsDeterministic {α : Type*} {Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) : Prop :=
  A.init.card = 1 ∧
    ∀ (p : Q) (σ : α) (e₁ : Fin k → ℤ) (q₁ : Q) (e₂ : Fin k → ℤ) (q₂ : Q),
      (p, σ, e₁, q₁) ∈ A.trans → (p, σ, e₂, q₂) ∈ A.trans → (e₁, q₁) = (e₂, q₂)

end CounterNet

end Cslib.CounterNetsWanted
