/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# Changing coordinates in the domain and codomain of a linear map

For maps between fixed spaces, the kernel determines the map up to postcomposition by an
isomorphism, the range up to precomposition, and the nullity up to both changes. The respective
finite-dimensional hypotheses are on the codomain, the domain, and both spaces.

## References

* Sheldon Axler, *Linear Algebra Done Right*, fourth edition, Springer, 2024, Exercises 3D.6–8,
  p. 94: https://linear.axler.net/LADR4e.pdf
-/

public section

namespace LinearMap

open Module

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- **Equal kernels and a change of codomain coordinates.** For linear maps $S,T:V\to W$ of
left vector spaces over a division ring, with $W$ finite-dimensional, $\ker S=\ker T$ if and
only if $S=B\circ T$ for some linear automorphism $B$ of $W$. The domain need not be
finite-dimensional, and either space can be zero.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
Exercise 3D.6, p. 94 (https://linear.axler.net/LADR4e.pdf), for real or complex spaces
(chapter assumptions, p. 51). The extension to other division rings is derived here. -/
theorem ker_eq_iff_exists_linearEquiv_comp [FiniteDimensional K W] (S T : V →ₗ[K] W) :
    ker S = ker T ↔ ∃ B : W ≃ₗ[K] W, S = B.toLinearMap ∘ₗ T := by
  constructor
  · intro h
    let e := T.quotKerEquivRange.symm ≪≫ₗ Submodule.quotEquivOfEq _ _ h.symm ≪≫ₗ
      S.quotKerEquivRange
    obtain ⟨B, hB⟩ := Submodule.exists_linearEquiv_restrict_eq e
    refine ⟨B, LinearMap.ext fun x ↦ ?_⟩
    simpa [e] using hB (⟨T x, mem_range_self T x⟩ : range T)
  · rintro ⟨B, rfl⟩
    exact ker_comp_of_ker_eq_bot T B.ker

/-- Split the domain into kernel and range, keeping the image as the second coordinate. -/
private theorem exists_equiv_ker_prod_range (f : V →ₗ[K] W) :
    ∃ e : V ≃ₗ[K] ker f × range f, ∀ x, (e x).2 = f.rangeRestrict x := by
  obtain ⟨p, hp⟩ := (ker f).exists_isCompl
  exact ⟨equivProdOfSurjectiveOfIsCompl ((ker f).projectionOnto p hp) f.rangeRestrict
    (Submodule.range_projectionOnto hp) f.range_rangeRestrict
    (by simpa only [Submodule.ker_projectionOnto, ker_rangeRestrict] using hp.symm), fun _ ↦ rfl⟩

/-- **Equal ranges and a change of domain coordinates.** For linear maps $S,T:V\to W$ of left
vector spaces over a division ring, with $V$ finite-dimensional, $S(V)=T(V)$ if and only if
$S=T\circ A$ for some linear automorphism $A$ of $V$. The codomain need not be finite-dimensional,
and either space can be zero.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
Exercise 3D.7, p. 94 (https://linear.axler.net/LADR4e.pdf), for real or complex spaces
(chapter assumptions, p. 51). The extension to other division rings is derived here. -/
theorem range_eq_iff_exists_comp_linearEquiv [FiniteDimensional K V] (S T : V →ₗ[K] W) :
    range S = range T ↔ ∃ A : V ≃ₗ[K] V, S = T ∘ₗ A.toLinearMap := by
  constructor
  · intro h
    have hk : finrank K (ker S) = finrank K (ker T) := by
      have hs := S.finrank_range_add_finrank_ker
      rw [h] at hs
      exact Nat.add_left_cancel (hs.trans T.finrank_range_add_finrank_ker.symm)
    obtain ⟨s, hs⟩ := exists_equiv_ker_prod_range S
    obtain ⟨t, ht⟩ := exists_equiv_ker_prod_range T
    let e := (LinearEquiv.ofFinrankEq _ _ hk).prodCongr (LinearEquiv.ofEq _ _ h)
    let A := s ≪≫ₗ e ≪≫ₗ t.symm
    refine ⟨A, LinearMap.ext fun x ↦ ?_⟩
    have htx := ht (A x)
    change (t (t.symm (e (s x)))).2 = _ at htx
    rw [t.apply_symm_apply] at htx
    change (LinearEquiv.ofEq _ _ h) (s x).2 = _ at htx
    rw [hs] at htx
    exact congrArg Subtype.val htx
  · rintro ⟨A, rfl⟩
    exact range_comp_of_range_eq_top T A.range

/-- **Nullity classifies linear maps up to changes of coordinates.** Let $S,T:V\to W$ be
linear maps of finite-dimensional left vector spaces over a division ring. There are linear
automorphisms $A$ of $V$ and $B$ of $W$ with $S=B\circ T\circ A$ if and only if
$\dim\ker S=\dim\ker T$. Either space can have dimension zero.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
Exercise 3D.8, p. 94 (https://linear.axler.net/LADR4e.pdf), for real or complex spaces
(chapter assumptions, p. 51). The extension to other division rings is derived here. -/
theorem exists_linearEquiv_comp_comp_iff_finrank_ker_eq [FiniteDimensional K V]
    [FiniteDimensional K W] (S T : V →ₗ[K] W) :
    (∃ (A : V ≃ₗ[K] V) (B : W ≃ₗ[K] W), S = B.toLinearMap ∘ₗ T ∘ₗ A.toLinearMap) ↔
      finrank K (ker S) = finrank K (ker T) := by
  constructor
  · rintro ⟨A, B, rfl⟩
    rw [ker_comp_of_ker_eq_bot _ B.ker, ker_comp]
    exact (A.ofSubmodule' (ker T)).finrank_eq
  · intro h
    let e := LinearEquiv.ofFinrankEq (ker S) (ker T) h
    obtain ⟨A, hA⟩ := Submodule.exists_linearEquiv_restrict_eq e
    have hk : ker S = ker (T ∘ₗ A.toLinearMap) := by
      ext x
      constructor
      · intro hx
        change A x ∈ ker T
        rw [← show (e ⟨x, hx⟩ : V) = A x from hA ⟨x, hx⟩]
        exact (e ⟨x, hx⟩).property
      · intro hx
        let y : ker T := ⟨A x, hx⟩
        have hy : (e.symm y : V) = x := A.injective <| by
          rw [← hA (e.symm y), e.apply_symm_apply]
        exact hy ▸ (e.symm y).property
    obtain ⟨B, hB⟩ := (ker_eq_iff_exists_linearEquiv_comp S _).mp hk
    exact ⟨A, B, hB⟩

end LinearMap
