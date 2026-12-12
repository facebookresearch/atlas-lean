/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import MathlibExt.LinearAlgebra.Diagonalization

/-!
# Eigenbases for invertible operators and their powers

An eigenbasis of a power gives an annihilating polynomial for the original operator. Invertibility
excludes zero eigenvalues, and the characteristic condition ensures that the factors obtained by
substituting $X^k$ have no repeated roots.

## Main results

* `Module.End.exists_eigenbasis_iff_pow_of_isUnit`: over an algebraically closed field, an
  invertible map has a finite eigenbasis exactly when its $k$th power does, provided $k$ is
  nonzero in the field.
-/

public section

open Polynomial
open MathlibExt.LinearAlgebra.DiagonalizationWanted

namespace Module.End

/-- **Eigenbases of an invertible operator and its power.** Let $T$ be an invertible endomorphism
over an algebraically closed field $K$ and let $k$ be a natural number whose image in $K$ is
nonzero. For any finite index set $I$, $T$ has an eigenbasis indexed by $I$ if and only if $T^k$
has an eigenbasis indexed by $I$. The two bases need not be the same.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5D, Exercise 14(b), p. 173](https://linear.axler.net/LADR4e.pdf#page=187), for a positive
exponent over the complex numbers, using the eigenbasis characterization in
[5.55(a)–(b), p. 165](https://linear.axler.net/LADR4e.pdf#page=179). The extension to other
algebraically closed fields when $k$ is nonzero in the field is derived here. -/
theorem exists_eigenbasis_iff_pow_of_isUnit {K V ι : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [Finite ι] (T : End K V) (hT : IsUnit T) {k : ℕ}
    (hk : (k : K) ≠ 0) :
    (∃ (b : Basis ι K V) (μ : ι → K), ∀ i, T.HasEigenvector (μ i) (b i)) ↔
    ∃ (b : Basis ι K V) (μ : ι → K), ∀ i, (T ^ k).HasEigenvector (μ i) (b i) := by
  classical
  constructor
  · rintro ⟨b, μ, hb⟩
    exact ⟨b, fun i ↦ μ i ^ k, fun i ↦ ⟨mem_eigenspace_iff.mpr ((hb i).pow_apply k), (hb i).2⟩⟩
  · rintro ⟨b, μ, hb⟩
    let : Fintype ι := Fintype.ofFinite ι
    have : FiniteDimensional K V := Module.Finite.of_basis b
    let s := Finset.univ.image μ
    have hμ (a : K) (ha : a ∈ s) : a ≠ 0 := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      intro hz
      have hx : b i ∈ LinearMap.ker (T ^ k) := by
        exact LinearMap.mem_ker.mpr (by simpa [hz] using (hb i).apply_eq_smul)
      rw [(LinearMap.isUnit_iff_ker_eq_bot _).mp (hT.pow k), Submodule.mem_bot] at hx
      exact (b.ne_zero i) hx
    let p : K[X] := ∏ a ∈ s, (X - C a)
    have hp : aeval (T ^ k) p = 0 := by
      apply b.ext
      intro i
      rw [aeval_apply_of_hasEigenvector (hb i), show p = _ from rfl, eval_prod]
      have hmem : μ i ∈ s := Finset.mem_image_of_mem μ (Finset.mem_univ i)
      rw [Finset.prod_eq_zero hmem (by simp), zero_smul, LinearMap.zero_apply]
    have hsq : Squarefree (p.comp (X ^ k)) := by
      rw [show p = _ from rfl, prod_comp]
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro a _ c _ hac
        exact ((pairwise_coprime_X_sub_C Function.injective_id hac).map
          (aeval (X ^ k : K[X])).toRingHom).isRelPrime
      · intro a ha
        simpa using (separable_X_pow_sub_C a hk (hμ a ha)).squarefree
    have hann : aeval T (p.comp (X ^ k)) = 0 := by rwa [aeval_comp, aeval_X_pow]
    exact exists_eigenbasis_of_isSemisimple_of_splits T
      (isSemisimple_of_squarefree_aeval_eq_zero hsq hann) (IsAlgClosed.splits _)
      (finrank_eq_card_basis b)

end Module.End
