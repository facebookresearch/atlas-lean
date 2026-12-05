/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Convex.Cone.Face.Lattice
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import MathlibExt.Analysis.Convex.SparseMomentSDP

/-!
# Sharp breakpoint budgets and the geometry of sparse moments

Source: Z. Rosen, G. Scholten and C. Vinzant, *Sparse moments of univariate step functions and
allele frequency spectra*, [arXiv:2012.14467v1](https://arxiv.org/abs/2012.14467v1), §§1, 2, 4.
All equalities of moment sets are up to the closures in their definitions. In particular the
breakpoint bound does not assert exact realization of a point mass by a density.
-/

namespace SparseMoment

/-- The nonnegative step densities with at most `k` breakpoints fill the whole sparse moment
cone up to closure exactly for `k ≥ |A| - 1` (Theorem 1.5 and Corollary 1.12). -/
public theorem_wanted stepMoments_eq_momentCone_iff (A : Finset ℕ) (k : ℕ) :
    stepMoments A k = momentCone A ↔ A.card - 1 ≤ k

/-- Every proper face of the sparse moment cone is simplicial (Corollary 1.9). The face
lattice includes the zero face and the whole cone, not the empty set; `F ≠ ⊤` excludes
only the whole cone. No supporting functional or exposedness is assumed. -/
public theorem_wanted properFace_isSimplicial (A : Finset ℕ) (F : (momentPointedCone A).Face)
    (hF : F ≠ ⊤) : F.toPointedCone.IsSimplicial

/-- For each direction separately, monotone step densities fill the cone of all nonnegative
monotone densities, up to closure, exactly at `k ≥ ⌊|A|/2⌋` (Propositions 2.4–2.5). -/
public theorem_wanted monotoneStepMoments_eq_monotoneMoments_iff
    (A : Finset ℕ) (k : ℕ) (dir : Direction) :
    monotoneStepMoments A k dir = monotoneMoments A dir ↔ A.card / 2 ≤ k

/-- For consecutive exponents, the two parity-dependent Hankel inequalities characterize
membership in the moment cone: K. Schmüdgen, *The Moment Problem* (2017), Theorems 10.1–10.2,
as cited in Rosen–Scholten–Vinzant, Theorem 4.1. Degree zero reduces to `0 ≤ m₀`. -/
public theorem_wanted consecutiveMomentCone_eq_psd (d : ℕ) :
    momentCone (Finset.Iic d) = {m | hausdorffPSD d m}

/-- Each of the three cones is the indicated linear image of the full consecutive moment
cone, with no outer closure (Corollary 4.2). `none` uses shifted exponents when `0 ∉ A`;
the other choices use Definition 2.1's increasing or decreasing polynomial curve. Together
with the Hankel criterion this gives linear-matrix feasibility for membership. Minimizing
`t` with the additional constraint `distancePencil (v - p) t` positive semidefinite finds
a nearest point to `p` by `distancePencil_posSemidef_iff`. -/
public theorem_wanted image_consecutiveMomentCone (A : Finset ℕ) (hA : A.Nonempty)
    (dir : Option Direction) :
    momentProjection A hA dir '' momentCone (Finset.Iic (A.max' hA)) =
      dir.elim (momentCone A) (monotoneMoments A)

end SparseMoment
