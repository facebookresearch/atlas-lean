/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.QMA.Definitions
public import CSLibExt.Computability.Complexity.QMA.KFoldThreshold
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.QMAErrorReduction

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open MetaMathlibExt.ComplexityTheory
open scoped Matrix

/-- The exact number $\lceil 2 \ln 2 \cdot q(n)^2 \, (p(n) + 1) \rceil$ of parallel verifier copies,
for polynomials $p$ and $q$ with natural-number coefficients and $n \in \mathbb{N}$, where $\ln$ is
the natural logarithm. -/
noncomputable def parallelRepetitionCount (p q : Polynomial ℕ) (n : ℕ) : ℕ :=
  ⌈2 * Real.log 2 * (↑(q.eval n) : ℝ) ^ 2 * ((↑(p.eval n) : ℝ) + 1)⌉₊

/-- The integer threshold $\lfloor k \, (c(n) + s(n))/2 \rfloor + 1$ (the floor taken in
$\mathbb{N}$) for strictly more than $k \, (c(n) + s(n))/2$ accepting copies when $c(n)+s(n) \ge 0$,
for $k, n \in \mathbb{N}$ and real-valued completeness and soundness bounds $c$ and $s$ on
$\mathbb{N}$.
-/
noncomputable def parallelRepetitionThreshold (c s : ℕ → ℝ) (k n : ℕ) : ℕ :=
  ⌊(k : ℝ) * (c n + s n) / 2⌋₊ + 1

/-- **QMA error reduction by parallel repetition.** A uniform polynomial-size verifier with
completeness `c(n)` and soundness `s(n)` in `[0, 1]`, separated by at least `1/q(n)` for a
positive polynomial `q`, admits error at most `2⁻ᵖ⁽ⁿ⁾` by running exactly
`⌈2 ln 2 · q(n)² · (p(n) + 1)⌉` copies on distinct witness registers and accepting strictly
above the midpoint count. The witness has exactly `k(n) * m(n)` qubits. The repeated circuit
is generated in polynomial time and its witness, ancilla and gate counts are polynomially
bounded. Completeness uses the repeated product of any successful single-copy witness;
soundness quantifies over every normalized joint witness, including entangled witnesses.

This statement uses the exact rational-threshold instance of the source's computability
condition: `hc_time` and `hs_time` supply polynomial-time `RatEnc` outputs with nonzero
denominators whose real values are `c(|x|)` and `s(|x|)`. Time is measured on bitstrings `x`,
not on binary encodings of their lengths. No encoding of arbitrary real numbers is assumed.
The resource polynomials have natural coefficients, as in `QMAPromiseWith`. The verifier
hypotheses are the concrete witnesses of that definition. `hwidth` requires an output wire
and ensures the existing `kfoldGates` layout is valid.

The strict threshold is implemented by the natural floor plus one, rather than a ceiling.
The bound `O(q²(p+1))` includes `p = 0`; `O(q²p)` is asserted when `p` is eventually positive.
The final `QMAPromiseWith` conclusion permits padding to polynomial register lengths; the
explicit circuit conclusions retain the exact unpadded witness length.

Sources: C. Marriott and J. Watrous, "Quantum Arthur–Merlin games", arXiv:cs/0506068,
Definition 3.1, the following paragraph and Theorem 3.2 (Kitaev), with the subsequent
parallel-repetition discussion; Theorem 3.2 is proved in A. Y. Kitaev, A. H. Shen and M. N. Vyalyi,
Classical and Quantum Computation, American Mathematical Society, 2002, Section 14.2, as cited
there; J. Watrous, "Quantum computational complexity", arXiv:0804.3401, Section V.3;
R. de Wolf, Quantum Computing: Lecture Notes, arXiv:1907.09415v6, Section 14.1.
The sources state the construction for sufficiently many copies; they do not state this count,
which is derived here.
This is witness-length-increasing amplification. -/
public theorem_wanted qma_error_reduction_by_parallel_repetition
    (Yes No : Set (List Bool)) (c s : ℕ → ℝ) (p q m a size : Polynomial ℕ)
    (gates : List Bool → List QGate)
    (hc_time : ∃ enc : List Bool → RatEnc, IsPolyTime enc ∧
      ∀ x, (enc x).2.2 ≠ 0 ∧ (toRat (enc x) : ℝ) = c x.length)
    (hs_time : ∃ enc : List Bool → RatEnc, IsPolyTime enc ∧
      ∀ x, (enc x).2.2 ≠ 0 ∧ (toRat (enc x) : ℝ) = s x.length)
    (hc_range : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1)
    (hs_range : ∀ n, s n ∈ Set.Icc (0 : ℝ) 1)
    (hq_pos : ∀ n, 0 < q.eval n)
    (hgap : ∀ n : ℕ, 1 / (↑(q.eval n) : ℝ) ≤ c n - s n)
    (hg_time : IsPolyTime gates)
    (hg_size : ∀ x, (gates x).length ≤ size.eval x.length)
    (hg_wf : ∀ x, ∀ g ∈ gates x,
      QGateWellFormed (x.length + m.eval x.length + a.eval x.length) g)
    (hwidth : ∀ x : List Bool, 0 < x.length + m.eval x.length + a.eval x.length)
    (hcomplete : ∀ x ∈ Yes, ∃ ψ : Fin (2 ^ m.eval x.length) → ℂ,
      sqNorm ψ = 1 ∧ c x.length ≤ acceptProb
        (applyCircuit (x.length + m.eval x.length + a.eval x.length) (gates x)
          (initState x (m.eval x.length) (a.eval x.length) ψ)))
    (hsound : ∀ x ∈ No, ∀ ψ : Fin (2 ^ m.eval x.length) → ℂ, sqNorm ψ = 1 →
      acceptProb
        (applyCircuit (x.length + m.eval x.length + a.eval x.length) (gates x)
          (initState x (m.eval x.length) (a.eval x.length) ψ)) ≤ s x.length) :
    let k := parallelRepetitionCount p q
    let T := fun n => parallelRepetitionThreshold c s (k n) n
    let witness := fun n => k n * m.eval n
    let ancilla := fun n => kfoldAncilla (k n) n (a.eval n)
    let repeated := fun x : List Bool =>
      kfoldGates (k x.length) (T x.length) x.length (m.eval x.length)
        (a.eval x.length) (gates x)
    let acceptance := fun (x : List Bool) (Ψ : Fin (2 ^ witness x.length) → ℂ) =>
      acceptProb (applyCircuit (x.length + witness x.length + ancilla x.length)
        (repeated x) (initState x (witness x.length) (ancilla x.length) Ψ))
    IsPolyTime repeated ∧
    (∃ M A G : Polynomial ℕ,
      (∀ n, witness n ≤ M.eval n) ∧ (∀ n, ancilla n ≤ A.eval n) ∧
      ∀ x, (repeated x).length ≤ G.eval x.length) ∧
    (∀ n, 0 < k n ∧ k n ≤ 2 * q.eval n ^ 2 * (p.eval n + 1)) ∧
    Asymptotics.IsBigO Filter.atTop (fun n => (k n : ℝ))
      (fun n => (↑(q.eval n) : ℝ) ^ 2 * ((↑(p.eval n) : ℝ) + 1)) ∧
    ((∀ᶠ n in Filter.atTop, 0 < p.eval n) →
      Asymptotics.IsBigO Filter.atTop (fun n => (k n : ℝ))
        (fun n => (↑(q.eval n) : ℝ) ^ 2 * (↑(p.eval n) : ℝ))) ∧
    (∀ n j : ℕ, T n ≤ j ↔ (k n : ℝ) * (c n + s n) / 2 < (j : ℝ)) ∧
    (∀ x, ∀ g ∈ repeated x,
      QGateWellFormed (x.length + witness x.length + ancilla x.length) g) ∧
    (∀ (x : List Bool) (Ψ : Fin (2 ^ witness x.length) → ℂ),
      acceptance x Ψ =
        (star Ψ ⬝ᵥ (thresholdOp (k x.length)
          (acceptOp x (m.eval x.length) (a.eval x.length) (gates x))
          (T x.length : ℝ) *ᵥ Ψ)).re) ∧
    (∀ x ∈ Yes, ∀ ψ : Fin (2 ^ m.eval x.length) → ℂ,
      sqNorm ψ = 1 →
      c x.length ≤ acceptProb
        (applyCircuit (x.length + m.eval x.length + a.eval x.length) (gates x)
          (initState x (m.eval x.length) (a.eval x.length) ψ)) →
      sqNorm (blockProd (fun _ : Fin (k x.length) => ψ)) = 1 ∧
      1 - ((2 : ℝ) ^ p.eval x.length)⁻¹ ≤
        acceptance x (blockProd (fun _ : Fin (k x.length) => ψ))) ∧
    (∀ x ∈ No, ∀ Ψ : Fin (2 ^ witness x.length) → ℂ, sqNorm Ψ = 1 →
      acceptance x Ψ ≤ ((2 : ℝ) ^ p.eval x.length)⁻¹) ∧
    QMAPromiseWith (fun x => 1 - ((2 : ℝ) ^ p.eval x.length)⁻¹)
      (fun x => ((2 : ℝ) ^ p.eval x.length)⁻¹) Yes No

end MetaMathlibExt.Complexity.KeyTheorems.QMAErrorReduction
