/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # When every nonzero vector is a generalized eigenvector -/

open Module LinearMap

namespace Module.End

/-- **A scalar shift is nilpotent if every nonzero vector is a generalized eigenvector.**
Let $T$ be an endomorphism of a finite-dimensional vector space over a field. Suppose that for
all $v\ne 0$, some scalar $a$ and exponent $k$ satisfy $(T-aI)^k v=0$. Then there is a single
scalar $\lambda$ for which $T-\lambda I$ is nilpotent on the whole space.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§8A, exercise 12, p. 307](https://linear.axler.net/LADR4e.pdf#page=321), for nonzero real or
complex spaces (chapter assumptions, p. 297). The extension to arbitrary fields and the zero
space is derived here. -/
public theorem exists_isNilpotent_sub_smul_one_of_forall_hasGenEigenvector {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V)
    (h : ∀ v : V, v ≠ 0 → ∃ (a : K) (k : ℕ), T.HasGenEigenvector a k v) :
    ∃ a : K, IsNilpotent (T - a • 1) := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl _ => exact ⟨0, 1, Subsingleton.elim ..⟩
  | inr _ =>
    let G := T.maxGenEigenspace
    have cover (v : V) : ∃ a, v ∈ G a := by
      rcases eq_or_ne v 0 with rfl | hv
      · exact ⟨0, (G 0).zero_mem⟩
      · obtain ⟨a, k, hk⟩ := h v hv
        exact ⟨a, T.genEigenspace_le_maximal a k hk.1⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨a, hva⟩ := cover v
    -- Separate the summand containing v from the sum of all other generalized eigenspaces.
    let S := ⨆ (b : K) (_ : b ≠ a), G b
    have dis : Disjoint (G a) S := T.independent_maxGenEigenspace a
    have other {b : K} (hb : b ≠ a) : G b ≤ S := le_iSup_of_le b (le_iSup_of_le hb le_rfl)
    have all_mem (w : V) : w ∈ G a := by
      obtain ⟨b, hwb⟩ := cover w
      rcases eq_or_ne b a with rfl | hba
      · exact hwb
      · obtain ⟨c, hc⟩ := cover (v + w)
        rcases eq_or_ne c a with rfl | hca
        · simpa using (G c).sub_mem hc hva
        · have hvS : v ∈ S := by simpa using S.sub_mem (other hca hc) (other hba hwb)
          exact (hv (Submodule.disjoint_def.mp dis v hva hvS)).elim
    refine ⟨a, finrank K V, ?_⟩
    apply LinearMap.ext; intro w
    have hw := all_mem w
    change w ∈ T.maxGenEigenspace a at hw
    rw [T.maxGenEigenspace_eq_genEigenspace_finrank a] at hw
    exact mem_genEigenspace_nat.mp hw

end Module.End
