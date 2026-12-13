/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Similarity of diagonalizable operators

For operators whose eigenspaces span, matching eigenspace dimensions suffices to match entire
eigenbases, including when an eigenvalue occurs more than once.

## Main results

* `Module.End.exists_conj_eq_iff_finrank_eigenspace`: geometric multiplicities classify
  diagonalizable endomorphisms on possibly different spaces.
-/

public section

namespace Module.End

/-- **Similarity of diagonalizable operators by eigenspace dimensions.** Let $S$ act on $V$ and
$T$ on $W$, finite-dimensional vector spaces over the same field. Suppose in each space the
eigenspaces span. A linear isomorphism $e:V\to W$ with $e S e^{-1}=T$ exists if and only if the
$\lambda$-eigenspaces of $S$ and $T$ have equal dimensions for every scalar $\lambda$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5D, Exercise 9, p. 172](https://linear.axler.net/LADR4e.pdf#page=186), for two operators on
the same real or complex space of dimension three with the three specified distinct eigenvalues.
The criterion for arbitrary finite dimensions, possibly different spaces, repeated eigenvalues,
and arbitrary fields is proved here.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[5.55(a)–(c), p. 165](https://linear.axler.net/LADR4e.pdf#page=179), for the equivalent
spanning formulation of diagonalizability (stated there for finite-dimensional real or complex
vector spaces). -/
theorem exists_conj_eq_iff_finrank_eigenspace {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (S : End K V) (T : End K W)
    (hS : ⨆ μ : K, S.eigenspace μ = ⊤) (hT : ⨆ μ : K, T.eigenspace μ = ⊤) :
    (∃ e : V ≃ₗ[K] W, e.conj S = T) ↔
      ∀ μ : K, finrank K (S.eigenspace μ) = finrank K (T.eigenspace μ) := by
  classical
  constructor
  · rintro ⟨e, rfl⟩ μ
    have he : (S.eigenspace μ).map e.toLinearMap = (e.conj S).eigenspace μ := by
      rw [Submodule.map_equiv_eq_comap_symm]
      ext w
      change e.symm w ∈ S.eigenspace μ ↔ w ∈ (e.conj S).eigenspace μ
      rw [mem_eigenspace_iff, mem_eigenspace_iff, LinearEquiv.conj_apply_apply]
      simpa only [map_smul, e.apply_symm_apply] using
        (e.injective.eq_iff (a := S (e.symm w)) (b := μ • e.symm w)).symm
    exact (e.ofSubmodules _ _ he).finrank_eq
  · intro h
    let bs (μ : K) := finBasis K (S.eigenspace μ)
    let bt (μ : K) := (bs μ).map (LinearEquiv.ofFinrankEq _ _ (h μ))
    have hs := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top S.eigenspaces_iSupIndep hS
    have ht := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top T.eigenspaces_iSupIndep hT
    let B := hs.collectedBasis bs
    let C := ht.collectedBasis bt
    let e := B.equiv C (Equiv.refl _)
    have he (i) : e (B i) = C i := B.equiv_apply i C (Equiv.refl _)
    refine ⟨e, C.ext fun i ↦ ?_⟩
    have hiS : S (B i) = i.1 • B i := mem_eigenspace_iff.mp (hs.collectedBasis_mem bs i)
    have hiT : T (C i) = i.1 • C i := mem_eigenspace_iff.mp (ht.collectedBasis_mem bt i)
    rw [LinearEquiv.conj_apply_apply, hiT, ← he i, e.symm_apply_apply, hiS, map_smul]

end Module.End
