/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Cslib.Algorithms.Lean.TimeM
public import CSLibExt.Bioinformatics.RNA.SparseSankoff

/-!
# Optimality and quadratic complexity of ensemble-sparsified Sankoff alignment

The proved `SparseSankoff` module supplies the structure ensembles, sparse triples, (C2)/(C3)-gated
loop recursion, predecessor lemma, and concrete entry/case counts. What remains is an implementation
of the full timed SPARSE dynamic program and a proof that its output attains the external-loop
optimum for the lightweight score of Equation (1).
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.SparseSankoffOptimalityWanted

open Set
open Cslib.Algorithms.Lean
open Cslib.Bioinformatics.RNA.SparseSankoff

/-- The SPARSE dynamic program for two fixed structure ensembles, positive probability thresholds,
and a nonpositive gap score. It returns the finite `D`, `I_A`, and `I_B` recurrence data and the
recovered structure-alignment triple, charging stored entries and evaluated recursion cases in
`TimeM`. The internal and external `M` tables are generated from `D` by `recurrenceLoopTable` and
`externalLoopTable`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", *Bioinformatics* 31(15) (2015),
Section 2.1.1, Equation (1), and Sections 3.2–3.3.3, doi:10.1093/bioinformatics/btv185. -/
public def_wanted sparseSankoff {B B' : Type*} {pairA : B → B → Prop} {hA : ℕ} {sA : List B}
    {pairB : B' → B' → Prop} {hB : ℕ} {sB : List B'} {𝕜 R : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (EA : Ensemble pairA hA sA 𝕜) (EB : Ensemble pairB hB sB 𝕜)
    (θ₁ θ₂ θ₃ : 𝕜) (score : ScoreModel R)
    (h₁ : θ₁ ∈ Ioc (0 : 𝕜) 1) (h₂ : θ₂ ∈ Ioc (0 : 𝕜) 1)
    (h₃ : θ₃ ∈ Ioc (0 : 𝕜) 1) (hgap : score.gap ≤ 0) :
    TimeM ResourceCount (Computation R)

/-- **SPARSE optimizes in quadratic time and space.** For fixed positive thresholds
`θ₁, θ₂, θ₃ ≤ 1`, the deferred `sparseSankoff` implementation must satisfy the SPARSE recurrence,
return a maximum-score sparse structure-alignment triple whose score is the final external-loop
entry, and charge exactly the stored entries and recursion cases counted by `entryCount` and
`caseCount`. Their proved scaled bounds are respectively `5 n m` and `15 n m`.

The equality with the external-loop entry ties traceback to the dynamic-programming tables; the
`TimeM` equality ties both resource counts to this computation rather than to independent counters.
The result ranges over every sparse triple, including triples with loop insertions and deletions.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", *Bioinformatics* 31(15) (2015),
Section 2.1.1, Equation (1); Section 3.3.1, Definition 2; Section 3.3.2, Lemma 1; and Section 3.3.3,
Theorem 1, doi:10.1093/bioinformatics/btv185. -/
public theorem_wanted sparseSankoff_correct_and_quadratic {B B' : Type*}
    {pairA : B → B → Prop} {hA : ℕ} {sA : List B}
    {pairB : B' → B' → Prop} {hB : ℕ} {sB : List B'} {𝕜 R : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (EA : Ensemble pairA hA sA 𝕜) (EB : Ensemble pairB hB sB 𝕜)
    (θ₁ θ₂ θ₃ : 𝕜) (score : ScoreModel R)
    (h₁ : θ₁ ∈ Ioc (0 : 𝕜) 1) (h₂ : θ₂ ∈ Ioc (0 : 𝕜) 1)
    (h₃ : θ₃ ∈ Ioc (0 : 𝕜) 1) (hgap : score.gap ≤ 0) :
    let run := ❰sparseSankoff❱ EA EB θ₁ θ₂ θ₃ score h₁ h₂ h₃ hgap
    SatisfiesRecurrence EA EB θ₁ θ₂ θ₃ score run.ret.tables ∧
      IsBestSparse EA EB θ₁ θ₂ θ₃ score run.ret.result ∧
      tripleScore score sA.length sB.length run.ret.result.structureA
          run.ret.result.structureB run.ret.result.alignment =
        externalLoopTable EA EB θ₁ score.baseSimilarity score.gap
          (pairMatchScore score run.ret.tables) sA.length sB.length ∧
      run.time = ⟨entryCount EA EB θ₁ θ₂ θ₃, caseCount EA EB θ₁ θ₂ θ₃⟩ ∧
      (entryCount EA EB θ₁ θ₂ θ₃ : 𝕜) * (θ₁ ^ 2 * min θ₂ θ₃ ^ 2) ≤
        5 * ((sA.length : 𝕜) * sB.length) ∧
      (caseCount EA EB θ₁ θ₂ θ₃ : 𝕜) * (θ₁ ^ 2 * min θ₂ θ₃ ^ 2) ≤
        15 * ((sA.length : 𝕜) * sB.length)

end WantedExt.Biology.ComputationalBiology.SparseSankoffOptimalityWanted
