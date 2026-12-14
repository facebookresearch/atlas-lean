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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Cslib.Complexity.Classes

open Cslib.Circuits Cslib.Logic.LegacyPL.ResK

/-- **Few-term DNF for a bounded-depth circuit.** A circuit on $n\ge1$ inputs with NOT gates
and AND/OR gates of arbitrary positive fan-in, of size $s$ counting the input nodes and depth
at most $d\ge1$, admits an equivalent DNF on the same variables with at most $P(n)s2^{n(1-\mu)}$
terms. Here $P$ is a polynomial for fixed depth, and $\mu$ is at least the reciprocal of
$[K(\log_2(s/n)+d\log_2 d)]^{d-1}$ for an absolute positive constant $K$.

Source: R. Chen, V. Kabanets, A. Kolokolova, R. Shaltiel and D. Zuckerman, *Mining Circuit
Lower Bound Proofs for Meta-Algorithms*, Computational Complexity 24 (2015),
[authors' copy](https://www.cs.mun.ca/~kol/papers/shrink-journal.pdf), §3.2, Lemma 3.1, p. 16;
R. Impagliazzo, W. Matthews and R. Paturi, *A Satisfiability Algorithm for AC0*, SODA 2012,
read as [arXiv:1107.3127v1](https://arxiv.org/abs/1107.3127v1), Theorem 1.2; both for the term
bound. Neither source states the nontrivial range $s\le2^{\varepsilon n^{1/d}}$ for the term
count. -/
public theorem_wanted exists_small_dnf_for_ac0 :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 1 ≤ d → ∃ P : Polynomial ℕ,
      ∀ (n : ℕ), 1 ≤ n → ∀ C : Circuit acSignature n 1, C.depth ≤ d →
        (∀ j : Fin C.size, match (C.program.lines j).op with
          | .not => True
          | .and k | .or k => 0 < k
          | _ => False) →
        let s : ℝ := (n + C.size : ℕ)
        ∃ (μ : ℝ) (F : DNF),
          1 / (K * (Real.logb 2 (s / n) + d * Real.logb 2 d)) ^ (d - 1) ≤ μ ∧
          (∀ term ∈ F, ∀ l ∈ term, l.1 < n) ∧
          (∀ a : ℕ → Bool, F.Satisfies a ↔ C.eval acInterpretation (fun i => a i) 0 = true) ∧
          (F.card : ℝ) ≤ P.eval n * s * (2 : ℝ) ^ ((n : ℝ) * (1 - μ))

end Cslib.Complexity.Classes
