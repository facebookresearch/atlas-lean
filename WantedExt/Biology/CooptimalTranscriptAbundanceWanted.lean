/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Transcriptomics.ReferenceAbundanceFiber

/-! # Linear-programming ranges of co-optimal transcript abundances -/

@[expose] public section

namespace WantedExt.Biology.CooptimalTranscriptAbundanceWanted

open Domains.Biology.Transcriptomics.ReferenceAbundanceFiber Set Matrix Convexity
open scoped NNReal

/-- Nonnegative raw transcript abundances with the anchor's contiguous phasing-path totals.
There is no constraint on total molecular abundance. -/
def rawFiber {V E J I : Type*} [Fintype J] [DecidableEq E]
    (P : Panel V E J I) (c : J → ℝ) : Set (J → ℝ) :=
  {d | (∀ j, 0 ≤ d j) ∧ incidence P *ᵥ d = incidence P *ᵥ c}

/-- On a finite reference transcript panel with finitely many fragments and phasing paths,
equal raw phasing totals give the same fragment law and preserve maximum iid likelihood.
Each fragment maps to one phasing path, every phasing row is represented by a fragment,
and the affinity is the same nonnegative value on every compatible transcript.
Effective lengths are the strictly positive affinity-column sums in `U`; selection
weights molecule fractions by these lengths and conditional emission divides by them.

The nonzero raw anchor is `t • τ.weights`, with `t > 0`. Every nonzero nonnegative raw vector
has such a representation by its positive total and normalized molecule fractions. Normalization
is used only to apply `U.copyLaw` and `U.copyLikelihood`; the feasible set and range endpoints
remain in raw-abundance units, and feasible vectors may have different total abundances.
Positive column sums and `hU` ensure that each transcript occurs in a phasing constraint,
so this nonempty finite-dimensional feasible polytope is compact as well as convex.

For each transcript, minimizing and maximizing its linear coordinate over this polytope
attains both range endpoints (two linear programs). Its coordinate image is the entire closed
interval between them. When the anchor is a maximum-likelihood estimate, every vector attaining
an intermediate value is also optimal. This implication does not assert that the polytope
contains every likelihood maximizer.

Sources: H. Zheng, C. Ma and C. Kingsford, "Deriving ranges of optimal estimated transcript
expression due to nonidentifiability", Journal of Computational Biology 29(2) (2022), 121–139,
Sections 2.1, 2.2 and 2.5, https://doi.org/10.1089/cmb.2021.0444;
C. Ma, H. Zheng and C. Kingsford, "Exact transcript quantification over splice graphs",
Algorithms for Molecular Biology 16:5 (2021), Methods, "Reparameterization", Lemma 2,
Equation (1) and Theorem 1, https://doi.org/10.1186/s13015-021-00184-7. -/
public theorem_wanted linearProgrammingRange_of_equal_phasing_totals
    {V E J I Z : Type*} [Fintype J] [Fintype I] [Fintype Z] [DecidableEq E]
    (P : Panel V E J I) (U : Affinity Z J) (phasing : Z → I) (a : Z → ℝ≥0)
    (hphasing : Function.Surjective phasing)
    (hU : ∀ z j, U.mass z j = (a z : ℝ) * incidence P (phasing z) j)
    (τ : StdSimplex ℝ J) (t : ℝ) (ht : 0 < t) (reads : List Z) :
    let S := rawFiber P (t • (τ.weights : J → ℝ))
    (∀ d ∈ S, ∃ s > (0 : ℝ), ∃ σ : StdSimplex ℝ J,
      d = s • (σ.weights : J → ℝ) ∧ U.copyLaw σ = U.copyLaw τ) ∧
    (IsMaxOn (U.copyLikelihood reads) univ τ →
      ∀ (σ : StdSimplex ℝ J) (s : ℝ), 0 < s →
        s • (σ.weights : J → ℝ) ∈ S → IsMaxOn (U.copyLikelihood reads) univ σ) ∧
    IsCompact S ∧ Convex ℝ S ∧
    (∀ j : J, ∃ x ∈ S, ∃ y ∈ S,
      IsMinOn (fun d : J → ℝ ↦ d j) S x ∧
      IsMaxOn (fun d : J → ℝ ↦ d j) S y ∧
      x j ≤ y j ∧ (fun d ↦ d j) '' S = Icc (x j) (y j))

end WantedExt.Biology.CooptimalTranscriptAbundanceWanted
