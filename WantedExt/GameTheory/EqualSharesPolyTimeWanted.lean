/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.TuringMachine.Computable
public import MathlibExt.GameTheory.MethodOfEqualShares

/-! # Bit-complexity of approval Equal Shares

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2.
-/

@[expose] public section

namespace WantedExt.GameTheory.EqualSharesPolyTime

open MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

/-- A unit-cost committee election with an explicitly indexed approval matrix.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.1. -/
structure Election where
  n : ℕ
  m : ℕ
  k : ℕ
  n_pos : 0 < n
  k_pos : 0 < k
  k_le : k ≤ m
  approvals : Fin n → Fin m → Bool

/-- Convert the explicit row of approval bits to the ballot used by the rule.

Derived here for the machine-input representation.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.1. -/
def Election.ballots (E : Election) (i : Fin E.n) : Finset (Fin E.m) :=
  Finset.univ.filter fun c => E.approvals i c = true

/-- Encode the three dimensions by ones followed by zero, then append all
approval bits in row order. The positive dimensions and the explicit matrix
make the length polynomially equivalent to a binary header with the same
matrix; a succinctly represented profile is not claimed.

Derived here as a self-delimiting encoding of the explicit approval input.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.1–2.2. -/
def Election.encode (E : Election) : List Bool :=
  List.replicate E.n true ++ [false] ++ List.replicate E.m true ++ [false] ++
    List.replicate E.k true ++ [false] ++ (List.ofFn fun i => List.ofFn (E.approvals i)).flatten

/-- Some deterministic tie resolution of uncompleted unit-cost Equal
Shares computes a terminal outcome in time polynomial in the explicit
approval input length. The output is the membership bit vector for the
selected set. This is an actual bit-machine target, not a bound obtained
by counting each exact real arithmetic operation as one step.

A finite breakpoint scan yields rational prices. A common money denominator
starts at `n` and is multiplied at each round by at most `n` (the number of
unexhausted supporters in the price formula), so its bit size is polynomial.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2. -/
theorem_wanted mes_terminal_polyTime :
    ∃ f : (E : Election) → Finset (Fin E.m),
      (∀ E, IsMESOutput E.ballots E.k (f E)) ∧
        Nonempty (Turing.TM2ComputableInPolyTime Election.encode id
          (fun E => List.ofFn (fun c : Fin E.m => decide (c ∈ f E))))

end WantedExt.GameTheory.EqualSharesPolyTime
