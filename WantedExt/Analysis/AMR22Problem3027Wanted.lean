/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# AMR 22, Problem 3027
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.AMR22Problem3027Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-3027`), CC BY 4.0. -/
-- Harmonic on an open set in ℝⁿ: twice continuously differentiable and
-- vanishing Laplacian. The Laplacian is the sum of second pure partial
-- derivatives, i.e. ∑ᵢ (∂²u/∂xᵢ²) = 0, expressed via the iterated
-- Fréchet derivative evaluated on the standard orthonormal basis of
-- EuclideanSpace.
/-- `u` is harmonic on `D`: it is `C²` on `D` and, at every `x ∈ D`, the sum over the standard
basis vectors `eᵢ` of the second iterated Fréchet derivative of `u` at `x`, evaluated at
`(eᵢ, eᵢ)`, vanishes. The derivative is the unrestricted `iteratedFDeriv`, not the one within
`D`. -/
def IsHarmonicOn {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u D ∧
    ∀ x ∈ D, ∑ i : Fin n,
      (iteratedFDeriv ℝ 2 u x) ![EuclideanSpace.single i (1 : ℝ),
                                 EuclideanSpace.single i (1 : ℝ)] = 0

-- Problem 3.27 (Hayman): Let D be an unbounded domain in ℝⁿ, n ≥ 2.
-- Is there a positive continuous function ε(|x|) depending on D such that
-- every harmonic u in D with |u(x)| < ε(|x|) on D is identically 0?
-- Quantifier order is ∀ n≥2 ∀ unbounded domains D ∃ ε (positive continuous
-- on [0,∞) with value ε(‖x‖)) ∀ harmonic u , matching the source.
-- The case n=2 is retained as in the source (known to be settled).
/-- Problem 3.27 as encoded: for every `n ≥ 2` and every open, connected, unbounded `D ⊆ ℝⁿ` there
is `ε : ℝ → ℝ`, continuous and positive on `[0, ∞)`, such that every `u` harmonic on `D` with
`|u x| < ε ‖x‖` for all `x ∈ D` vanishes on `D`. -/
def conjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (D : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen D → IsConnected D → ¬Bornology.IsBounded D →
        ∃ (ε : ℝ → ℝ),
          ContinuousOn ε (Set.Ici (0 : ℝ)) ∧
          (∀ r ∈ Set.Ici (0 : ℝ), 0 < ε r) ∧
          ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
            IsHarmonicOn D u →
              (∀ x ∈ D, |u x| < ε ‖x‖) → ∀ x ∈ D, u x = 0

-- Carried source audit `UM-02303027-Q001` (see the Moved/ record).

/--
Resolved true: The maintained problem book records a positive answer to Problem 3.27 exactly as
posed: for every unbounded domain D in R^n, n>=2, there is a positive continuous eps(|x|) such
that a harmonic u on D with |u(x)|<eps(|x|) on D vanishes identically. The Lean target has the
same quantifier order (for all n>=2, for all unbounded open connected D, exists eps positive and
continuous on [0,inf), for all u that are C^2 on D with zero Laplacian), and the same strict
bound, conclusion and polarity. The primary paper is paywalled and was not read, so the scope
rests on the book's update text. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: W. K. Hayman and E. F. Lingham, Research
Problems in Function Theory (Fiftieth Anniversary Edition), arXiv:1809.07200, Problem 3.27 and
Update 3.27, https://arxiv.org/html/1809.07200; D. H. Armitage, T. Bagby, P. M. Gauthier, Note
on the decay of solutions of elliptic equations, Bull. London Math. Soc. 17 (1985), no. 6,
554-556, https://doi.org/10.1112/blms/17.6.554. Moved from
`OpenConjectures/Analysis/AMR22Problem3027`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Analysis.AMR22Problem3027Wanted
