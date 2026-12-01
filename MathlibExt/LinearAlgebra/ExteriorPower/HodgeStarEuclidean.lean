/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The Hodge star on a Euclidean space

Mathlib defines `exteriorPower.hodgeStar` for a perfect bilinear form and a choice of volume
element, and leaves two of its properties as TODOs: the sign of the double star, and the fact that
it is an isometry. This file proves both for a finite-dimensional real inner product space `V`,
with the inner product as the bilinear form and a volume trivialisation `vol` normalised by
`vol ω = 1` on the top wedge `ω` of an orthonormal basis — Mathlib's `Δ = 1`. Mathlib's TODO is
stated for a general ring and a general `Δ`, so this is the Euclidean case of it, not the whole
of it.

The computation goes through the basis formula: the star of the wedge of an increasing `k`-subset
`I` of an orthonormal basis is the wedge of the complementary subset, signed by the permutation
that lists `I` first. From it follow `⋆1 = ω`, `⋆ω = 1`, the pairing identity
`α ∧ ⋆β = ⟪α, β⟫ ω`, the isometry property and `⋆⋆ = (-1)^(k (n - k))`.

## Main definitions

* `MathlibExt.LinearAlgebra.HodgeStarEuclidean.volumeEquivOfBasis`: the volume trivialisation
  determined by an orthonormal basis.
* `MathlibExt.LinearAlgebra.HodgeStarEuclidean.hodgeStar`: Mathlib's star for the inner-product
  bilinear form and a volume trivialisation.

## Main results

* `MathlibExt.LinearAlgebra.HodgeStarEuclidean.hodgeStar_basis`: the star of a basis wedge is the
  signed complementary basis wedge.
* `MathlibExt.LinearAlgebra.HodgeStarEuclidean.hodgeStar_one_eq_topVector` and
  `hodgeStar_topVector`: `⋆1 = ω` and `⋆ω = 1`.
* `MathlibExt.LinearAlgebra.HodgeStarEuclidean.wedgePairing_hodgeStar`: the pairing identity
  `α ∧ ⋆β = ⟪α, β⟫ ω`.
* `MathlibExt.LinearAlgebra.HodgeStarEuclidean.hodgeStar_isometry` and
  `hodgeStar_hodgeStar_finrank`: the star is an isometry, and `⋆⋆ = (-1)^(k (n - k))`.

## References

* R. Sjamaar, *Manifolds and Differential Forms*, revised 2017, §2.4, Exercises 2.15 and
  2.17(i), (iii), (v).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace

namespace MathlibExt.LinearAlgebra.HodgeStarEuclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a finite-dimensional real inner product space the inner product, viewed as a bilinear form,
is bijective onto the dual. -/
theorem innerBilin_bijective : Function.Bijective (innerₗ V) := by
  let b := stdOrthonormalBasis ℝ V
  constructor
  · intro x y hxy
    have h : ∀ w, ⟪x, w⟫_ℝ = ⟪y, w⟫_ℝ := by
      intro w
      have hw := LinearMap.congr_fun hxy w
      simpa [innerₗ_apply_apply] using hw
    have hsub : ⟪x - y, x - y⟫_ℝ = 0 := by
      simp only [inner_sub_left, inner_sub_right]
      have hx : ⟪x, x⟫_ℝ = ⟪y, x⟫_ℝ := h x
      have hy : ⟪x, y⟫_ℝ = ⟪y, y⟫_ℝ := h y
      have hcomm : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := (real_inner_comm x y)
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)
  · intro φ
    let v : V := ∑ i, φ (b i) • b i
    refine ⟨v, ?_⟩
    apply b.toBasis.ext
    intro j
    change (innerₗ V) v (b j) = φ (b j)
    simp only [v, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      innerₗ_apply_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [orthonormal_iff_ite.mp b.orthonormal, hij]
    · intro hj; simp at hj

/-- `Fin n` has exactly one subset of cardinality `n`, namely the whole index set. -/
scoped instance topUnique {n : ℕ} : Unique (Set.powersetCard (Fin n) n) where
  default := ⟨Finset.univ, by simp⟩
  uniq := fun s => Subtype.ext (Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact s.prop))

/-- The isomorphism `⋀^n V ≃ₗ[ℝ] ℝ` taking the value `1` on the wedge of all the vectors of an
orthonormal basis `b`, in order. Choosing it fixes both an orientation and the scale, and makes
`Δ = 1` for Mathlib's `exteriorPower.hodgeStar`. Composed with `exteriorPower.ιMulti` it is
`b.toBasis.det`, which is `Orientation.volumeForm` for the orientation of `b`. -/
noncomputable def volumeEquivOfBasis
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :
    ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ :=
  (b.toBasis.exteriorPower (Module.finrank ℝ V)).repr.trans
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ _).trans
      (LinearEquiv.funUnique _ ℝ ℝ))

omit [FiniteDimensional ℝ V] in
/-- The volume trivialisation of an orthonormal basis sends the top wedge to `1`, the
normalisation `Δ = 1` assumed throughout. -/
theorem volumeEquivOfBasis_topVector
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :
    volumeEquivOfBasis b b.toBasis.topVector = 1 := by
  have htop : b.toBasis.topVector =
      (b.toBasis.exteriorPower (Module.finrank ℝ V))
        ⟨Finset.univ, by
          change (Finset.univ : Finset (Fin (Module.finrank ℝ V))).card =
            Module.finrank ℝ V
          rw [Finset.card_univ, Fintype.card_fin]⟩ :=
    (Module.Basis.topVector_eq_exteriorPower _ _).symm
  rw [htop]
  unfold volumeEquivOfBasis
  simp only [LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_apply,
    LinearEquiv.funUnique_apply, Module.Basis.repr_self]
  rw [Finsupp.single_apply]
  split_ifs with h
  · rfl
  · exact absurd (Unique.eq_default _) h

/-- Mathlib's `exteriorPower.hodgeStar`, read for the bilinear form `innerₗ V` of a Euclidean
space and a trivialisation `vol` of the top exterior power. In complementary degrees
`k + l = finrank ℝ V` it is a linear equivalence `⋀^k V ≃ₗ[ℝ] ⋀^l V`. -/
noncomputable def hodgeStar
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V) :
    ⋀[ℝ]^k V ≃ₗ[ℝ] ⋀[ℝ]^l V :=
  exteriorPower.hodgeStar (innerₗ V) innerBilin_bijective vol hkl

/-- The characterising property: pairing `⋆x` with `y` through the inner product of `⋀^l V` gives
the wedge pairing of `x` and `y`, that is `vol (x ∧ y)`. -/
theorem hodgeStar_spec
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (x : ⋀[ℝ]^k V) (y : ⋀[ℝ]^l V) :
    LinearMap.BilinForm.exteriorPower (innerₗ V) l (hodgeStar vol hkl x) y =
      exteriorPower.wedgePairing vol hkl x y := by
  have key : LinearMap.BilinForm.exteriorPower (innerₗ V) l
        (hodgeStar vol hkl x) =
      exteriorPower.wedgePairing vol hkl x := by
    unfold hodgeStar exteriorPower.hodgeStar
    simp
  exact LinearMap.congr_fun key y

omit [FiniteDimensional ℝ V] in
private theorem bilin_exteriorPower_basis
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) {k : ℕ}
    (I J : Set.powersetCard (Fin (Module.finrank ℝ V)) k) :
    LinearMap.BilinForm.exteriorPower (innerₗ V) k
        (b.toBasis.exteriorPower k I) (b.toBasis.exteriorPower k J) =
      if I = J then 1 else 0 := by
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply]
  simp only [exteriorPower.ιMulti_family]
  have hdet : LinearMap.BilinForm.exteriorPower (innerₗ V) k
        (exteriorPower.ιMulti ℝ k
          (⇑b.toBasis ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I)))
        (exteriorPower.ιMulti ℝ k
          (⇑b.toBasis ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm J))) =
      (Matrix.of fun i j =>
        ⟪(⇑b.toBasis ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I)) j,
          (⇑b.toBasis ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm J)) i⟫_ℝ).det := by
    simp only [LinearMap.BilinForm.bilinForm_ιMulti_ιMulti,
      innerₗ_apply_apply]
  rw [hdet]
  split_ifs with h
  · subst h
    rw [← Matrix.det_one (n := Fin k) (R := ℝ)]
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, Function.comp_apply]
    have hinj : Function.Injective (Set.powersetCard.ofFinEmbEquiv.symm I) :=
      (Set.powersetCard.ofFinEmbEquiv.symm I).injective
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij]
      change ⟪b ((Set.powersetCard.ofFinEmbEquiv.symm I) j),
        b ((Set.powersetCard.ofFinEmbEquiv.symm I) i)⟫_ℝ = 0
      exact b.orthonormal.inner_eq_zero (hinj.ne (fun hh => hij hh.symm))
  · obtain ⟨x, hxJ, hxI⟩ :=
      (Set.powersetCard.exists_mem_notMem_iff_ne J I).mp (Ne.symm h)
    obtain ⟨i, hi⟩ :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J x).mpr hxJ
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp only [Matrix.of_apply, Function.comp_apply]
    have hne : (Set.powersetCard.ofFinEmbEquiv.symm I) j ≠ x := by
      intro hmem
      apply hxI
      rw [← hmem]
      exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I _).mp
        ⟨j, rfl⟩
    rw [hi]
    simp [hne]

/-- The exterior power of the inner-product bilinear form is the inner product of the exterior
power. -/
theorem exteriorPower_innerₗ_apply {k : ℕ} (x y : ⋀[ℝ]^k V) :
    LinearMap.BilinForm.exteriorPower (innerₗ V) k x y = ⟪x, y⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ V
  have horth : ∀ I J, ⟪b.toBasis.exteriorPower k I,
        b.toBasis.exteriorPower k J⟫_ℝ = if I = J then 1 else 0 := by
    intro I J
    have h := (orthonormal_iff_ite.mp (b.exteriorPower k).orthonormal) I J
    rwa [← OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.toBasis_exteriorPower] at h
  have hFG : LinearMap.BilinForm.exteriorPower (innerₗ V) k =
      innerₗ (⋀[ℝ]^k V) := by
    apply (b.toBasis.exteriorPower k).ext
    intro I
    apply (b.toBasis.exteriorPower k).ext
    intro J
    rw [innerₗ_apply_apply, bilin_exteriorPower_basis b, horth I J]
  calc LinearMap.BilinForm.exteriorPower (innerₗ V) k x y
      = (innerₗ (⋀[ℝ]^k V)) x y :=
        LinearMap.congr_fun (LinearMap.congr_fun hFG x) y
    _ = ⟪x, y⟫_ℝ := innerₗ_apply_apply x y

omit [FiniteDimensional ℝ V] in
private theorem bilin_apply_eq_of_basis
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) {k : ℕ}
    (F G : LinearMap.BilinForm ℝ (⋀[ℝ]^k V))
    (h : ∀ I J, F (b.toBasis.exteriorPower k I) (b.toBasis.exteriorPower k J) =
      G (b.toBasis.exteriorPower k I) (b.toBasis.exteriorPower k J))
    (x y : ⋀[ℝ]^k V) : F x y = G x y := by
  have hFG : F = G := by
    apply (b.toBasis.exteriorPower k).ext
    intro I
    apply (b.toBasis.exteriorPower k).ext
    intro J
    exact h I J
  rw [hFG]

set_option linter.flexible false in
omit [FiniteDimensional ℝ V] in
private theorem wedgePairing_basis
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Fintype.card (Fin (Module.finrank ℝ V)))
    (I : Set.powersetCard (Fin (Module.finrank ℝ V)) k)
    (J : Set.powersetCard (Fin (Module.finrank ℝ V)) l) :
    exteriorPower.wedgePairing vol hkl (b.toBasis.exteriorPower k I)
        (b.toBasis.exteriorPower l J) =
      if J = Set.powersetCard.compl hlk I
        then ((Set.powersetCard.sign I : ℤ) : ℝ) else 0 := by
  rw [exteriorPower.wedgePairing_eq_apply_topVector_smul vol hkl b.toBasis, hvol]
  simp [-OrthonormalBasis.coe_toBasis, Module.Basis.groupSMul_apply, exteriorPower.basis_repr]
  have hcompl : ∀ h1 : k + l = Fintype.card (Fin (Module.finrank ℝ V)),
      (Set.powersetCard.compl h1).symm I = Set.powersetCard.compl hlk I := by
    intro h1
    rw [Set.powersetCard.compl_symm]
  have hcompl2 : ∀ h2 : l + k = Fintype.card (Fin (Module.finrank ℝ V)),
      Set.powersetCard.compl h2 I = Set.powersetCard.compl hlk I := by
    intro h2
    apply Subtype.ext
    simp
  rw [hcompl, hcompl2, Finsupp.single_apply]
  by_cases hJ : J = Set.powersetCard.compl hlk I
  · simp only [hJ, ite_true]
    rcases Int.units_eq_one_or (Set.powersetCard.sign I) with hs | hs <;>
      simp [hs]
  · simp [hJ]

omit [FiniteDimensional ℝ V] in
private theorem bilin_exteriorPower_eq_dualBasis
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) {l : ℕ}
    (J : Set.powersetCard (Fin (Module.finrank ℝ V)) l) :
    LinearMap.BilinForm.exteriorPower (innerₗ V) l
        (b.toBasis.exteriorPower l J) =
      (b.toBasis.exteriorPower l).dualBasis J := by
  apply (b.toBasis.exteriorPower l).ext
  intro J'
  rw [bilin_exteriorPower_basis, Module.Basis.dualBasis_apply_self]
  by_cases h : J = J' <;> simp [h, eq_comm]

/-- `hodgeStar_basis` with the complementary-degree equation as an explicit argument. -/
private theorem hodgeStar_basis_aux
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Fintype.card (Fin (Module.finrank ℝ V)))
    (I : Set.powersetCard (Fin (Module.finrank ℝ V)) k) :
    hodgeStar vol hkl (b.toBasis.exteriorPower k I) =
      ((Set.powersetCard.sign I : ℤ) : ℝ) •
        (b.toBasis.exteriorPower l (Set.powersetCard.compl hlk I)) := by
  have hinj : Function.Injective
      (LinearMap.BilinForm.exteriorPower (innerₗ V) l) :=
    (LinearMap.BilinForm.bijective_exteriorPower (innerₗ V) l
      innerBilin_bijective).injective
  apply hinj
  apply (b.toBasis.exteriorPower l).ext
  intro J
  rw [hodgeStar_spec, wedgePairing_basis b vol hvol hkl hlk I J]
  by_cases hJ : J = Set.powersetCard.compl hlk I
  · subst hJ
    simp [-exteriorPower.coe_basis, map_smul, bilin_exteriorPower_basis]
  · have hCJ : Set.powersetCard.compl hlk I ≠ J := fun hh => hJ hh.symm
    simp [-exteriorPower.coe_basis, map_smul, bilin_exteriorPower_basis, hJ, hCJ]

/-- **The star of a basis wedge.** For an orthonormal basis `b` normalised by `vol ω = 1`, the star
of the basis wedge indexed by an increasing `k`-subset `I` is the signed basis wedge indexed by the
complement of `I`, the sign being that of the permutation listing `I` before its complement. The
complement is formed with the degree equation `l + k = Fintype.card (Fin (finrank ℝ V))`, derived
from `hkl`. -/
theorem hodgeStar_basis
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (I : Set.powersetCard (Fin (Module.finrank ℝ V)) k) :
    hodgeStar vol hkl (b.toBasis.exteriorPower k I) =
      ((Set.powersetCard.sign I : ℤ) : ℝ) •
        (b.toBasis.exteriorPower l (Set.powersetCard.compl
          (show l + k = Fintype.card (Fin (Module.finrank ℝ V)) by rw [Fintype.card_fin]; omega)
          I)) :=
  hodgeStar_basis_aux b vol hvol hkl _ I

omit [FiniteDimensional ℝ V] in
private theorem units_smul_eq_real_smul (u : ℤˣ) (x : ExteriorAlgebra ℝ V) :
    u • x = ((u : ℤ) : ℝ) • x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

omit [FiniteDimensional ℝ V] in
private theorem compl_compl {k l : ℕ}
    (hkl : k + l = Fintype.card (Fin (Module.finrank ℝ V)))
    (hlk : l + k = Fintype.card (Fin (Module.finrank ℝ V)))
    (I : Set.powersetCard (Fin (Module.finrank ℝ V)) k) :
    Set.powersetCard.compl hkl (Set.powersetCard.compl hlk I) = I := by
  apply Subtype.ext
  simp

omit [FiniteDimensional ℝ V] in
private theorem sign_empty
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (s0 : Set.powersetCard (Fin (Module.finrank ℝ V)) 0) :
    ((Set.powersetCard.sign s0 : ℤ) : ℝ) = 1 := by
  let stop : Set.powersetCard (Fin (Module.finrank ℝ V))
      (Module.finrank ℝ V) := ⟨Finset.univ, by
      change (Finset.univ : Finset (Fin (Module.finrank ℝ V))).card =
        Module.finrank ℝ V
      rw [Finset.card_univ, Fintype.card_fin]⟩
  have hdisj : Disjoint s0.val stop.val := by
    have hs0 : s0.val = ∅ := Finset.card_eq_zero.mp s0.prop
    simp [hs0]
  have hmul := ExteriorAlgebra.basis_mul_of_disjoint b.toBasis s0 stop hdisj
  have hs0 : b.toBasis.ExteriorAlgebra s0 = 1 := by
    rw [ExteriorAlgebra.basis_apply_powersetCard]
    simp [ExteriorAlgebra.ιMulti_family]
  have htop : b.toBasis.ExteriorAlgebra stop =
      b.toBasis.ExteriorAlgebra Finset.univ := rfl
  have hunion : b.toBasis.ExteriorAlgebra (Set.powersetCard.disjUnion hdisj) =
      b.toBasis.ExteriorAlgebra Finset.univ := by
    congr 1
    have hs0val : s0.val = ∅ := Finset.card_eq_zero.mp s0.prop
    have hstopval : stop.val = Finset.univ := rfl
    simp [Set.powersetCard.coe_disjUnion, hs0val, hstopval]
  have hsign : Set.powersetCard.sign s0 =
      (Set.powersetCard.permOfDisjoint hdisj).sign :=
    Set.powersetCard.sign_eq_permOfDisjoint_sign
      (by rw [Fintype.card_fin, Nat.zero_add] :
        0 + Module.finrank ℝ V = Fintype.card (Fin (Module.finrank ℝ V)))
      s0 stop hdisj
  have key : (Set.powersetCard.sign s0) •
        (b.toBasis.ExteriorAlgebra Finset.univ) =
      b.toBasis.ExteriorAlgebra Finset.univ := by
    rw [hsign, ← hunion, ← hmul, hs0, htop, one_mul, hunion]
  have hcoord := congrArg
    ((b.toBasis.ExteriorAlgebra).coord Finset.univ) key
  simpa [units_smul_eq_real_smul, Module.Basis.coord_apply] using hcoord

omit [FiniteDimensional ℝ V] in
private theorem sign_mul_sign_compl
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    {k l : ℕ}
    (hkl : k + l = Fintype.card (Fin (Module.finrank ℝ V)))
    (hlk : l + k = Fintype.card (Fin (Module.finrank ℝ V)))
    (I : Set.powersetCard (Fin (Module.finrank ℝ V)) k) :
    ((Set.powersetCard.sign I : ℤ) : ℝ) *
        ((Set.powersetCard.sign (Set.powersetCard.compl hlk I) : ℤ) : ℝ) =
      (-1 : ℝ) ^ (k * l) := by
  set C := Set.powersetCard.compl hlk I with hC
  have hdisjIC : Disjoint I.val C.val := by
    have hCval : C.val = I.valᶜ := rfl
    rw [hCval]
    exact Finset.subset_compl_iff_disjoint_right.mp (by simp)
  have hdisjCI : Disjoint C.val I.val := hdisjIC.symm
  have hunionIC : b.toBasis.ExteriorAlgebra (Set.powersetCard.disjUnion hdisjIC) =
      b.toBasis.ExteriorAlgebra Finset.univ := by
    congr 1
    simp [Set.powersetCard.coe_disjUnion, hC, Set.powersetCard.coe_compl]
  have hunionCI : b.toBasis.ExteriorAlgebra (Set.powersetCard.disjUnion hdisjCI) =
      b.toBasis.ExteriorAlgebra Finset.univ := by
    congr 1
    simp [Set.powersetCard.coe_disjUnion, hC, Set.powersetCard.coe_compl]
  have hmulIC := ExteriorAlgebra.basis_mul_of_disjoint b.toBasis I C hdisjIC
  have hmulCI := ExteriorAlgebra.basis_mul_of_disjoint b.toBasis C I hdisjCI
  have hsignI : Set.powersetCard.sign I =
      (Set.powersetCard.permOfDisjoint hdisjIC).sign :=
    Set.powersetCard.sign_eq_permOfDisjoint_sign hkl I C hdisjIC
  have hsignC : Set.powersetCard.sign C =
      (Set.powersetCard.permOfDisjoint hdisjCI).sign :=
    Set.powersetCard.sign_eq_permOfDisjoint_sign hlk C I hdisjCI
  have keyIC : (Set.powersetCard.sign I) •
        (b.toBasis.ExteriorAlgebra Finset.univ) =
      b.toBasis.ExteriorAlgebra I * b.toBasis.ExteriorAlgebra C := by
    rw [hsignI, ← hunionIC, ← hmulIC]
  have keyCI : (Set.powersetCard.sign C) •
        (b.toBasis.ExteriorAlgebra Finset.univ) =
      b.toBasis.ExteriorAlgebra C * b.toBasis.ExteriorAlgebra I := by
    rw [hsignC, ← hunionCI, ← hmulCI]
  have hanti : b.toBasis.ExteriorAlgebra I * b.toBasis.ExteriorAlgebra C =
      ((-1 : ℤˣ) ^ (l * k)) •
        (b.toBasis.ExteriorAlgebra C * b.toBasis.ExteriorAlgebra I) := by
    have eI : b.toBasis.ExteriorAlgebra I =
        ExteriorAlgebra.ιMulti_family ℝ k b.toBasis I :=
      ExteriorAlgebra.basis_apply_powersetCard b.toBasis I
    have eC : b.toBasis.ExteriorAlgebra C =
        ExteriorAlgebra.ιMulti_family ℝ l b.toBasis C :=
      ExteriorAlgebra.basis_apply_powersetCard b.toBasis C
    rw [eI, eC]
    exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm ℝ
      (⇑b.toBasis ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I))
      (⇑b.toBasis ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm C))
  have key : (Set.powersetCard.sign I) •
        (b.toBasis.ExteriorAlgebra Finset.univ) =
      (((-1 : ℤˣ) ^ (l * k)) * Set.powersetCard.sign C) •
        (b.toBasis.ExteriorAlgebra Finset.univ) := by
    rw [keyIC, hanti, ← keyCI, smul_smul]
  have hcoord := congrArg
    ((b.toBasis.ExteriorAlgebra).coord Finset.univ) key
  have heq : ((Set.powersetCard.sign I : ℤ) : ℝ) =
      (-1 : ℝ) ^ (l * k) *
        ((Set.powersetCard.sign C : ℤ) : ℝ) := by
    have hcast : ((((-1 : ℤˣ) ^ (l * k)) * Set.powersetCard.sign C : ℤˣ) : ℤ) =
        (-1 : ℤ) ^ (l * k) * (Set.powersetCard.sign C : ℤ) := by
      simp [Units.val_mul, Units.val_pow_eq_pow_val]
    simpa [units_smul_eq_real_smul, Module.Basis.coord_apply, hcast] using hcoord
  have hsC : ((Set.powersetCard.sign C : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Set.powersetCard.sign C) with hs | hs <;>
      simp [hs]
  calc ((Set.powersetCard.sign I : ℤ) : ℝ) *
        ((Set.powersetCard.sign C : ℤ) : ℝ)
      = (-1 : ℝ) ^ (l * k) *
          (((Set.powersetCard.sign C : ℤ) : ℝ) ^ 2) := by rw [heq]; ring
    _ = (-1 : ℝ) ^ (k * l) := by rw [hsC, mul_one, mul_comm l k]

omit [FiniteDimensional ℝ V] in
private theorem sign_cast_mul_self {k : ℕ}
    (I : Set.powersetCard (Fin (Module.finrank ℝ V)) k) :
    ((Set.powersetCard.sign I : ℤ) : ℝ) *
      ((Set.powersetCard.sign I : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Set.powersetCard.sign I) with hs | hs <;>
    simp [hs]

/-- With `b` orthonormal and `vol` normalised by `vol ω = 1` on the top wedge `ω` of `b`, the
star of `1 : ⋀^0 V` is the volume element `vol.symm 1`. -/
theorem hodgeStar_one
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) :
    hodgeStar vol (Nat.zero_add _) (1 : ⋀[ℝ]^0 V) = vol.symm 1 := by
  let s0 : Set.powersetCard (Fin (Module.finrank ℝ V)) 0 := ⟨∅, by simp⟩
  have hlk0 : Module.finrank ℝ V + 0 =
      Fintype.card (Fin (Module.finrank ℝ V)) := by
    rw [Fintype.card_fin, Nat.add_zero]
  have h1 : b.toBasis.exteriorPower 0 s0 = 1 := by
    rw [exteriorPower.basis_apply]
    apply Subtype.ext
    simp [exteriorPower.ιMulti_family, ExteriorAlgebra.ιMulti]
  have htop : b.toBasis.exteriorPower (Module.finrank ℝ V)
      (Set.powersetCard.compl hlk0 s0) = b.toBasis.topVector :=
    Module.Basis.topVector_eq_exteriorPower _ _
  have hvolsymm : vol.symm 1 = b.toBasis.topVector := by
    apply vol.injective
    rw [LinearEquiv.apply_symm_apply, hvol]
  calc hodgeStar vol (Nat.zero_add _) (1 : ⋀[ℝ]^0 V)
      = hodgeStar vol (Nat.zero_add _) (b.toBasis.exteriorPower 0 s0) := by
        rw [h1]
    _ = ((Set.powersetCard.sign s0 : ℤ) : ℝ) •
          b.toBasis.exteriorPower (Module.finrank ℝ V)
            (Set.powersetCard.compl hlk0 s0) :=
        hodgeStar_basis_aux b vol hvol _ hlk0 s0
    _ = b.toBasis.topVector := by
        rw [htop, sign_empty b s0, one_smul]
    _ = vol.symm 1 := hvolsymm.symm

/-- **The star is an isometry.** For `x, y` of degree `k`, `⟪⋆x, ⋆y⟫ = ⟪x, y⟫`. This is one of the
two properties left as a TODO in Mathlib's `exteriorPower.hodgeStar`, here in the Euclidean case
with `Δ = 1`. -/
theorem hodgeStar_isometry
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (x y : ⋀[ℝ]^k V) :
    ⟪hodgeStar vol hkl x, hodgeStar vol hkl y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hlk : l + k = Fintype.card (Fin (Module.finrank ℝ V)) := by rw [Fintype.card_fin]; omega
  rw [← exteriorPower_innerₗ_apply, ← exteriorPower_innerₗ_apply]
  have key : ∀ x y : ⋀[ℝ]^k V,
      LinearMap.BilinForm.exteriorPower (innerₗ V) l
          (hodgeStar vol hkl x) (hodgeStar vol hkl y) =
        LinearMap.BilinForm.exteriorPower (innerₗ V) k x y := by
    intro x y
    have h := bilin_apply_eq_of_basis b
      (F := LinearMap.BilinForm.comp
        (LinearMap.BilinForm.exteriorPower (innerₗ V) l)
        (hodgeStar vol hkl).toLinearMap (hodgeStar vol hkl).toLinearMap)
      (G := LinearMap.BilinForm.exteriorPower (innerₗ V) k) (x := x) (y := y)
      (by
        intro I J
        simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap]
        by_cases hIJ : I = J
        · subst hIJ
          simp [-exteriorPower.coe_basis, hodgeStar_basis_aux b vol hvol hkl hlk,
            map_smul, bilin_exteriorPower_basis, sign_cast_mul_self]
        · have hCIJ : Set.powersetCard.compl hlk I ≠
              Set.powersetCard.compl hlk J :=
            (Set.powersetCard.compl hlk).injective.ne hIJ
          simp [-exteriorPower.coe_basis, hodgeStar_basis_aux b vol hvol hkl hlk,
            map_smul, bilin_exteriorPower_basis, hIJ, hCIJ])
    simpa [LinearMap.BilinForm.comp_apply] using h
  exact key x y

/-- **The double star.** Starring twice on `⋀^k V` multiplies by `(-1)^(k l)` for the
complementary degree `l`. Mathlib lists this sign among the TODOs of `exteriorPower.hodgeStar`;
what is proved here is the Euclidean case at `Δ = 1`. -/
theorem hodgeStar_hodgeStar
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Module.finrank ℝ V)
    (x : ⋀[ℝ]^k V) :
    hodgeStar vol hlk (hodgeStar vol hkl x) = (-1 : ℝ) ^ (k * l) • x := by
  have hklC : k + l = Fintype.card (Fin (Module.finrank ℝ V)) := by rw [Fintype.card_fin]; omega
  have hlkC : l + k = Fintype.card (Fin (Module.finrank ℝ V)) := by rw [Fintype.card_fin]; omega
  have hFG : (hodgeStar vol hlk).toLinearMap.comp
        (hodgeStar vol hkl).toLinearMap =
      ((-1 : ℝ) ^ (k * l)) • LinearMap.id := by
    apply (b.toBasis.exteriorPower k).ext
    intro I
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [hodgeStar_basis_aux b vol hvol hkl hlkC I, map_smul,
      hodgeStar_basis_aux b vol hvol hlk hklC (Set.powersetCard.compl hlkC I),
      compl_compl hklC hlkC I, smul_smul,
      sign_mul_sign_compl b hklC hlkC I]
  have hx := LinearMap.congr_fun hFG x
  simpa [LinearMap.comp_apply] using hx

/-- **The double star in degree `n - k`.** For an orthonormal basis `b` with `vol ω = 1` on its
top wedge `ω`, starring twice on `⋀^k V` multiplies by `(-1)^(k (n - k))`, where
`n = finrank ℝ V`. This is the form in which the sign is usually quoted. -/
theorem hodgeStar_hodgeStar_finrank
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Module.finrank ℝ V)
    (x : ⋀[ℝ]^k V) :
    hodgeStar vol hlk (hodgeStar vol hkl x) =
      (-1 : ℝ) ^ (k * (Module.finrank ℝ V - k)) • x := by
  have hl : Module.finrank ℝ V - k = l := by omega
  rw [hl]
  exact hodgeStar_hodgeStar b vol hvol hkl hlk x

/-- **The star of `1` is the volume form.** With the normalisation `vol ω = 1` for the top wedge
`ω` of the orthonormal basis `b`, the star of `1 : ⋀^0 V` is `ω`. -/
theorem hodgeStar_one_eq_topVector
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) :
    hodgeStar vol (Nat.zero_add _) (1 : ⋀[ℝ]^0 V) = b.toBasis.topVector := by
  rw [hodgeStar_one b vol hvol, LinearEquiv.symm_apply_eq, hvol]

/-- **The star of the volume form is `1`.** For an orthonormal basis `b` with `vol ω = 1` on its
top wedge `ω`, the star of `ω` is `1 : ⋀^0 V`; it follows by starring `1` twice. -/
theorem hodgeStar_topVector
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    (hkl : Module.finrank ℝ V + 0 = Module.finrank ℝ V) :
    hodgeStar vol hkl b.toBasis.topVector = (1 : ⋀[ℝ]^0 V) := by
  have hdouble := hodgeStar_hodgeStar b vol hvol (k := 0) (l := Module.finrank ℝ V)
    (Nat.zero_add _) hkl (1 : ⋀[ℝ]^0 V)
  rw [hodgeStar_one_eq_topVector b vol hvol] at hdouble
  simpa using hdouble

/-- **The defining identity of the Euclidean star.** For `α, β` of degree `k`, the wedge
`α ∧ ⋆β`, read through the volume trivialisation, is the inner product `⟪α, β⟫`: this is the
pairing identity `α ∧ ⋆β = ⟪α, β⟫ ω`. -/
theorem wedgePairing_hodgeStar
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (α β : ⋀[ℝ]^k V) :
    exteriorPower.wedgePairing vol hkl α (hodgeStar vol hkl β) = ⟪α, β⟫_ℝ := by
  rw [← hodgeStar_spec vol hkl α (hodgeStar vol hkl β), exteriorPower_innerₗ_apply]
  exact hodgeStar_isometry b vol hvol hkl α β

end MathlibExt.LinearAlgebra.HodgeStarEuclidean
