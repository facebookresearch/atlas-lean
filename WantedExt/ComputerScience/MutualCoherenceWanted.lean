/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Mutual coherence of a unit-norm dictionary or frame

The mutual coherence is the largest absolute inner product between distinct
atoms of a finite family of unit vectors.
-/

@[expose] public section

namespace WantedExt.ComputerScience.MutualCoherence

open scoped InnerProductSpace

/-- **Mutual coherence of a unit-norm dictionary or frame.** Let $E$ be an inner product space
over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, and let $(f_i)_{i \in \iota}$ be a finite family
with $m = |\iota| \ge 2$ (`hm`) of unit vectors, $\|f_j\| = 1$ (`h_unit`). The mutual coherence
is the real number $\mu = \max_{i \ne j} |\langle f_i, f_j \rangle|$: it is attained at a
distinct pair and dominates every distinct-pair inner-product norm. This formulation allows
an arbitrary inner product space, including $\mathbb{K}^d$ with its Euclidean inner product.
For $\iota = \mathrm{Fin}\,m$, conjugate symmetry makes the maximum over $i \ne j$ equal to
the maximum over $i < j$.

Sources: D. L. Donoho and M. Elad, *Optimally sparse representation in general (nonorthogonal)
dictionaries via $\ell^1$ minimization*, PNAS 100(5) (2003), 2197–2202, Section 2;
S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing* (2013),
Section 5.1, Definition 5.1. -/
public def_wanted mutualCoherence
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {ι : Type*} [Fintype ι]
    (f : ι → E) (h_unit : ∀ j, ‖f j‖ = 1)
    (hm : 2 ≤ Fintype.card ι) :
    { μ : ℝ // (∃ i j, i ≠ j ∧ μ = ‖⟪f i, f j⟫_𝕜‖) ∧
      (∀ i j, i ≠ j → ‖⟪f i, f j⟫_𝕜‖ ≤ μ) }

end WantedExt.ComputerScience.MutualCoherence
