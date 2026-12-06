/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import MathlibExt.Topology.BrouwerFixedPoint

/-! # Schauder–Tychonoff fixed-point theorem -/

namespace WantedExt.Analysis.SchauderTychonoffWanted

/-- Every continuous self-map of a nonempty compact convex subset of a Hausdorff locally
convex real topological vector space has a fixed point. The subset carries the subspace
topology, and convexity uses real coefficients. This includes complex locally convex spaces
by restriction to real scalars; no normability, metrizability, or completeness is assumed.

Sources: S. Cobzaș, ["Fixed point theorems in locally convex spaces—the Schauder mapping
method"](https://doi.org/10.1155/FPTA/2006/57950), Fixed Point Theory and Applications
(2006), Article 57950, §2, Lemma 2.1 and Theorem 2.3; F. Paulin, *Topologie, analyse et
calcul différentiel* (ENS 2008–09), §4.6, Theorem 4.26, p. 136. -/
public theorem_wanted schauder_tychonoff_fixedPoint {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [LocallyConvexSpace ℝ E] (C : Set E) (hCne : C.Nonempty)
    (hCc : IsCompact C) (hCcv : Convex ℝ C) (f : C → C) (hf : Continuous f) :
    ∃ x : C, f x = x

end WantedExt.Analysis.SchauderTychonoffWanted
