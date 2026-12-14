/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.DirectSum.Module

/-!
# The dimension criterion for an eigenbasis

Let $T$ be an endomorphism of a finite-dimensional vector space $V$.
The map summing its eigenspaces is injective. Equality of dimensions is exactly what is needed
for this map to exhaust the ambient space.

## Main results

* `Module.End.exists_eigenbasis_iff_finrank_eq_sum_finrank_eigenspace`: an eigenbasis exists iff
  the dimensions of the distinct eigenspaces add up to the dimension of the ambient space.
-/

public section

open scoped DirectSum

namespace Module.End

/-- **Dimension criterion for an eigenbasis.** Let $T$ be an endomorphism of a finite-dimensional
vector space $V$ over a field $K$. There is a basis of $V$ consisting of eigenvectors of $T$ if
and only if $\dim_K V$ equals the sum of $\dim_K\ker(T-aI)$ over the distinct eigenvalues $a$
of $T$ in $K$. The sum is zero when there are no eigenvalues.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5D, 5.55(b) and (d), p. 165](https://linear.axler.net/LADR4e.pdf#page=179), for real or complex
vector spaces. The extension to arbitrary fields is derived here. -/
theorem exists_eigenbasis_iff_finrank_eq_sum_finrank_eigenspace {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V) :
    (∃ (b : Basis (Fin (finrank K V)) K V) (μ : Fin (finrank K V) → K),
      ∀ i, T.HasEigenvector (μ i) (b i)) ↔
    finrank K V = ∑ μ : T.Eigenvalues, finrank K (T.eigenspace μ) := by
  classical
  let E (μ : T.Eigenvalues) := T.eigenspace μ
  have hInd : iSupIndep E := T.eigenspaces_iSupIndep.comp Subtype.val_injective
  have hdim := finrank_directSum (R := K) (fun μ : T.Eigenvalues ↦ ↥(E μ))
  constructor
  · rintro ⟨b, μ, hb⟩
    have htop : iSup E = ⊤ := by
      apply (Submodule.eq_top_iff_forall_basis_mem b).mpr
      intro i
      exact Submodule.mem_iSup_of_mem ⟨μ i, hasEigenvalue_of_hasEigenvector (hb i)⟩ (hb i).1
    have hI := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hInd htop
    exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hI).finrank_eq.symm.trans hdim
  · intro h
    have hinj : Function.Injective (DirectSum.coeLinearMap E) := hInd.dfinsupp_lsum_injective
    have : FiniteDimensional K (⨁ μ, E μ) := .of_injective (DirectSum.coeLinearMap E) hinj
    have hI : DirectSum.IsInternal E := ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdim.trans h.symm)).mp hinj⟩
    let bs := fun μ : T.Eigenvalues ↦ Free.chooseBasis K (E μ)
    let b := hI.collectedBasis bs
    let e := b.indexEquiv (finBasis K V)
    refine ⟨b.reindex e, fun i ↦ (e.symm i).1.val, fun i ↦ ⟨?_, (b.reindex e).ne_zero i⟩⟩
    rw [Basis.reindex_apply]
    exact hI.collectedBasis_mem bs (e.symm i)

end Module.End
