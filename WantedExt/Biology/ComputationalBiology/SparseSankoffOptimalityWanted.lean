/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.RNA.SparseSankoff

/-!
# Optimality and quadratic complexity of ensemble-sparsified Sankoff alignment

The proved `SparseSankoff` module supplies the structure ensembles, sparse triples, loop recursion,
predecessor lemma, and concrete entry/case counts. What remains is the full SPARSE dynamic program
and its proof of optimality for the lightweight score of Equation (1).
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.SparseSankoffOptimalityWanted

open Set
open Cslib.Bioinformatics.RNA.SparseSankoff

/-- The SPARSE dynamic program for two fixed structure ensembles, positive probability thresholds,
and a nonpositive gap score. The computation carries the four tables of the complete recursion and
the structure-alignment triple recovered from them.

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
    (h₃ : θ₃ ∈ Ioc (0 : 𝕜) 1) (hgap : score.gap ≤ 0) : Computation R

/-- **SPARSE optimizes in quadratic time and space.** For the positive fixed thresholds
`θ₁, θ₂, θ₃ ≤ 1` and the lightweight score of Equation (1), `sparseSankoff` fills the complete
recurrence and returns a sparse structure-alignment triple of maximum score. The concrete
`entryCount` and `caseCount` of the proved SPARSE model count the stored entries and evaluated
recursion cases. Their scaled bounds are respectively `5 n m` and `15 n m`, giving `O(nm)` space
and time when the thresholds are fixed.

The result ranges over every sparse triple, including triples with loop insertions and deletions;
only the score model is lightweight. The constants `5` and `15` are the explicit accounting already
proved by `entryCount_mul_le` and `caseCount_mul_le`, rather than claims printed by the source.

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
    SatisfiesRecurrence EA EB θ₁ score run.tables ∧
      IsBestSparse EA EB θ₁ θ₂ θ₃ score run.result ∧
      (entryCount EA EB θ₁ θ₂ θ₃ : 𝕜) * (θ₁ ^ 2 * min θ₂ θ₃ ^ 2) ≤
        5 * ((sA.length : 𝕜) * sB.length) ∧
      (caseCount EA EB θ₁ θ₂ θ₃ : 𝕜) * (θ₁ ^ 2 * min θ₂ θ₃ ^ 2) ≤
        15 * ((sA.length : 𝕜) * sB.length)

end WantedExt.Biology.ComputationalBiology.SparseSankoffOptimalityWanted
