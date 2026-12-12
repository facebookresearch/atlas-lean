/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Coordinates for complementary ranges

The first row of the inverse of a two-column block operator can be computed without inverting
that block: any surjection annihilating the second column yields the same row.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 S F E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup S] [NormedSpace 𝕜 S] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For injective continuous linear maps `D : S → E` and `P : F → E` over a nontrivially normed
field, with `S`, `F` and `E` Banach and the ranges complementary, the block `(D | P)` is invertible.

Sources: Feliu, Kruff and Walcher, *Tikhonov–Fenichel Reduction for Parameterized Critical
Manifolds*, Theorem 1(c), doi:10.1007/s00332-020-09610-3; Banach-space version derived here. -/
theorem isInvertible_coprod_of_isCompl [CompleteSpace S] [CompleteSpace F] [CompleteSpace E]
    {D : S →L[𝕜] E} {P : F →L[𝕜] E} (hD : Function.Injective D) (hP : Function.Injective P)
    (h : IsCompl D.range P.range) : (D.coprod P).IsInvertible := by
  have hk : (D.coprod P).ker = ⊥ := by
    rw [ker_coprod_of_disjoint_range h.disjoint, show D.ker = ⊥ from LinearMap.ker_eq_bot.mpr hD,
      show P.ker = ⊥ from LinearMap.ker_eq_bot.mpr hP, Submodule.prod_bot]
  have hr : (D.coprod P).range = ⊤ := (range_coprod D P).trans h.sup_eq_top
  exact ⟨.ofBijective _ hk hr, ContinuousLinearEquiv.coe_ofBijective _ hk hr⟩

/-- If `(D | P) : S × F → E` is invertible over a nontrivially normed field, a continuous linear
map `T : E → S` is the first row of its inverse exactly when `T D = I` and `T P = 0`.

Sources: Feliu, Kruff and Walcher, *Tikhonov–Fenichel Reduction for Parameterized Critical
Manifolds*, Theorem 1(c), doi:10.1007/s00332-020-09610-3; operator form derived here. -/
theorem eq_fst_comp_inverse_coprod_iff {D : S →L[𝕜] E} {P : F →L[𝕜] E}
    (h : (D.coprod P).IsInvertible) (T : E →L[𝕜] S) :
    T = fst 𝕜 S F ∘L (D.coprod P).inverse ↔ T ∘L D = ContinuousLinearMap.id 𝕜 S ∧ T ∘L P = 0 := by
  have coords (s : S) (f : F) : (fst 𝕜 S F ∘L (D.coprod P).inverse) (D s + P f) = s :=
    congrArg Prod.fst (h.inverse_apply_self (s, f))
  constructor
  · rintro rfl
    exact ⟨ContinuousLinearMap.ext fun s => by simpa using coords s 0,
      ContinuousLinearMap.ext fun f => by simpa using coords 0 f⟩
  · rintro ⟨ht, hp⟩
    ext x
    obtain ⟨⟨s, f⟩, rfl⟩ := h.surjective x
    change T (D s + P f) = (fst 𝕜 S F ∘L (D.coprod P).inverse) (D s + P f)
    rw [coords, map_add, show T (D s) = s from DFunLike.congr_fun ht s,
      show T (P f) = 0 from DFunLike.congr_fun hp f, add_zero]

/-- If `(D | P) : S × F → E` is invertible, `S` is a finite-dimensional Banach space over a
nontrivially normed field, and `L : E → S` is a surjective continuous linear map with `L P = 0`,
then `L D` is invertible and `(L D)⁻¹ L` is the first row of `(D | P)⁻¹`.

Sources: Feliu, Kruff and Walcher, *Tikhonov–Fenichel Reduction for Parameterized Critical
Manifolds*, Theorem 1(d), doi:10.1007/s00332-020-09610-3; operator form derived here. -/
theorem inverse_comp_annihilator_of_coprod [FiniteDimensional 𝕜 S] [CompleteSpace S]
    {D : S →L[𝕜] E} {P : F →L[𝕜] E} (h : (D.coprod P).IsInvertible) (L : E →L[𝕜] S)
    (hL : Function.Surjective L) (hLP : L ∘L P = 0) :
    (L ∘L D).IsInvertible ∧ (L ∘L D).inverse ∘L L = fst 𝕜 S F ∘L (D.coprod P).inverse := by
  have hs : Function.Surjective (L ∘L D) := by
    intro y
    obtain ⟨x, rfl⟩ := hL y
    obtain ⟨⟨s, f⟩, rfl⟩ := h.surjective x
    refine ⟨s, ?_⟩
    change L (D s) = L (D s + P f)
    rw [map_add, show L (P f) = 0 from DFunLike.congr_fun hLP f, add_zero]
  have hk := LinearMap.ker_eq_bot.mpr
    ((LinearMap.injective_iff_surjective (f := (L ∘L D).toLinearMap)).mpr hs)
  have hr : (L ∘L D).range = ⊤ := LinearMap.range_eq_top.mpr hs
  have hi : (L ∘L D).IsInvertible :=
    ⟨.ofBijective _ hk hr, ContinuousLinearEquiv.coe_ofBijective _ hk hr⟩
  refine ⟨hi, (eq_fst_comp_inverse_coprod_iff h _).mpr ⟨?_, ?_⟩⟩
  · exact hi.inverse_comp_self
  · ext f
    change (L ∘L D).inverse (L (P f)) = 0
    rw [show L (P f) = 0 from DFunLike.congr_fun hLP f, map_zero]

end ContinuousLinearMap
