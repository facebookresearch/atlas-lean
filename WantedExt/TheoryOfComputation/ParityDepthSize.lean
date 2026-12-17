/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.ACGateBridge
public import CSLibExt.Logics.Propositional.CNF.ResK
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Cslib.Complexity.Classes

open Cslib.Circuits Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.ResK

/-- **Depth–size tradeoff for parity.** On $n\ge1$ bits, both odd and even parity require
exactly $2^{n-1}$ terms in a smallest DNF and exactly $2^{n-1}$ clauses in a smallest CNF.
These depth-two sizes count terms or clauses, not the output connective or input literals.

At each fixed depth $d\ge2$, both functions have unbounded fan-in AND/OR circuits of depth
at most $d$ and size $2^{O(n^{1/(d-1)})}$. Conversely, for some $\varepsilon_d>0$ and all
sufficiently large $n$, no such circuit of size at most $2^{\varepsilon_d n^{1/(d-1)}}$
computes odd parity. Here variables and their negations are available as inputs for free;
size counts operation gates. In particular, parity does not belong to $\mathsf{AC}^0$.

Source: R. Williams, *CS294-152: Lower Bounds*, MIT (2018), lecture notes on restricted circuit
lower bounds, <https://people.csail.mit.edu/rrw/cs294-2018/ac0-switching-lemma.txt>: the
depth-two theorem, the all-depth upper bound and Håstad's lower bound. -/
public theorem_wanted parity_depth_size_tradeoff :
    let parity (n : ℕ) (neg : Bool) (x : Fin n → Bool) : Bool := xor neg (parityDec (List.ofFn x))
    let dnfFor (n : ℕ) (neg : Bool) (F : DNF) : Prop :=
      (∀ term ∈ F, ∀ l ∈ term, l.1 < n) ∧ ∀ a : ℕ → Bool,
        F.Satisfies a ↔ parity n neg (fun i => a i) = true
    let cnfFor (n : ℕ) (neg : Bool) (φ : CNF) : Prop :=
      (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < n) ∧ ∀ a : ℕ → Bool,
        CNF.Satisfies a φ ↔ parity n neg (fun i => a i) = true
    let computesAtDepth (n d : ℕ) (neg : Bool) (C : Circuit acSignature (n + n) 1) : Prop :=
      C.depth ≤ d ∧ (∀ j : Fin C.size, match (C.program.lines j).op with
        | .and k | .or k => 0 < k
        | _ => False) ∧ ∀ x : Fin n → Bool,
          C.eval acInterpretation (Fin.addCases x (fun i => !x i)) 0 = parity n neg x
    (∀ n : ℕ, 1 ≤ n → ∀ neg : Bool,
      (∃ F : DNF, dnfFor n neg F ∧ F.card = 2 ^ (n - 1)) ∧
      (∀ F : DNF, dnfFor n neg F → 2 ^ (n - 1) ≤ F.card) ∧
      (∃ φ : CNF, cnfFor n neg φ ∧ φ.length = 2 ^ (n - 1)) ∧
      (∀ φ : CNF, cnfFor n neg φ → 2 ^ (n - 1) ≤ φ.length)) ∧
    (∀ d : ℕ, 2 ≤ d → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ neg : Bool,
      ∃ C, computesAtDepth n d neg C ∧
        (C.size : ℝ) ≤ (2 : ℝ) ^ (K * (n : ℝ) ^ (1 / ((d : ℝ) - 1)))) ∧
    (∀ d : ℕ, 2 ≤ d → ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ ∀ n ≥ N, ∀ C,
      computesAtDepth n d false C → (2 : ℝ) ^ (ε * (n : ℝ) ^ (1 / ((d : ℝ) - 1))) < C.size) ∧
    parityDec ∉ AC0

end Cslib.Complexity.Classes
