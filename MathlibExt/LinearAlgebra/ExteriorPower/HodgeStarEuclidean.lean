/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar

/-!
# The Hodge star on a Euclidean space

Mathlib defines `exteriorPower.hodgeStar` for a perfect bilinear form and a choice of volume
element, and leaves two of its properties as TODOs: the sign of the double star, and the fact that
it is an isometry. This file proves both for Mathlib's star itself on a finite-dimensional real
inner product space `V`: `exteriorPower.hodgeStar (innerₗ V) h vol hkl`, with the inner product as
the bilinear form (`bijective_innerₗ` gives its bijectivity, and any proof of it may be used) and a
volume trivialisation `vol` normalised by `vol ω = 1` on the top wedge `ω` of an orthonormal basis.
This normalisation implies Mathlib's `Δ = 1` (`Δ = ⟪vol.symm 1, vol.symm 1⟫`) but is stronger:
`Δ = 1` also allows `vol ω = -1`. Mathlib's TODO is stated for a general ring and a general `Δ`, so
this is a Euclidean case of it, not the whole of it.

The computation goes through the basis formula: the star of the wedge of an increasing `k`-subset
`I` of an orthonormal basis is the wedge of the complementary subset, signed by the permutation
that lists `I` first. From it follow `⋆1 = ω`, `⋆ω = 1`, the pairing identity
`α ∧ ⋆β = ⟪α, β⟫ ω`, the isometry property and `⋆⋆ = (-1)^(k (n - k))`.

## Main definitions

* `MathlibExt.LinearAlgebra.HodgeStarEuclidean.volumeEquivOfBasis`: the volume trivialisation
  determined by an orthonormal basis.

## Main results

* `MathlibExt.LinearAlgebra.HodgeStarEuclidean.bijective_innerₗ`: the inner product, as a bilinear
  form, is bijective, which Mathlib's star needs.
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
  {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- On a finite-dimensional real inner product space the inner product, viewed as a bilinear form,
is bijective onto the dual. -/
theorem bijective_innerₗ : Function.Bijective (innerₗ V) := by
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

/-- The isomorphism `⋀^n V ≃ₗ[ℝ] ℝ` taking the value `1` on the wedge of all the vectors of an
orthonormal basis `b`, in order; `b` may be indexed by any finite linearly ordered type. Choosing it
fixes both an orientation and the scale, and gives Mathlib's `Δ = 1` for `exteriorPower.hodgeStar`.
When `ι = Fin (finrank ℝ V)`, composing it with `exteriorPower.ιMulti` gives `b.toBasis.det`, which
is `Orientation.volumeForm` for the orientation of `b`. -/
noncomputable def volumeEquivOfBasis
    (b : OrthonormalBasis ι ℝ V) :
    ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ :=
  letI : Unique (Set.powersetCard ι (Module.finrank ℝ V)) :=
    { default := ⟨Finset.univ, by simp [Module.finrank_eq_card_basis b.toBasis]⟩
      uniq s := Subtype.ext <| Finset.eq_univ_of_card _ <| by
        simp [Module.finrank_eq_card_basis b.toBasis] }
  (b.toBasis.exteriorPower (Module.finrank ℝ V)).repr.trans
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ _).trans
      (LinearEquiv.funUnique _ ℝ ℝ))

omit [FiniteDimensional ℝ V] in
/-- The volume trivialisation of an orthonormal basis sends the top wedge to `1`, the normalisation
assumed by the results below. -/
theorem volumeEquivOfBasis_topVector
    (b : OrthonormalBasis ι ℝ V) :
    volumeEquivOfBasis b b.toBasis.topVector = 1 := by
  rw [← b.toBasis.topVector_eq_exteriorPower
    ⟨Finset.univ, by simp [Module.finrank_eq_card_basis b.toBasis]⟩]
  unfold volumeEquivOfBasis
  simp only [LinearEquiv.trans_apply, Module.Basis.repr_self, Finsupp.linearEquivFunOnFinite_apply,
    LinearEquiv.funUnique_apply]
  exact Finsupp.single_eq_same

/-- Mathlib's `exteriorPower.hodgeStar` for the bilinear form `innerₗ V` of a Euclidean space and
a trivialisation `vol` of the top exterior power, in complementary degrees `hkl`. -/
local notation "⋆[" vol ", " hkl "]" => exteriorPower.hodgeStar (innerₗ _) bijective_innerₗ vol hkl

/-- The characterising property of Mathlib's Hodge star
`⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of bijectivity): pairing `⋆x`
with `y` through the inner product of `⋀^l V` gives the wedge pairing of `x` and `y`, that is
`vol (x ∧ y)`. -/
theorem hodgeStar_spec
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (x : ⋀[ℝ]^k V) (y : ⋀[ℝ]^l V) :
    LinearMap.BilinForm.exteriorPower (innerₗ V) l (⋆[vol, hkl] x) y =
      exteriorPower.wedgePairing vol hkl x y := by
  have key : LinearMap.BilinForm.exteriorPower (innerₗ V) l
        (⋆[vol, hkl] x) =
      exteriorPower.wedgePairing vol hkl x := by
    unfold exteriorPower.hodgeStar
    simp
  exact LinearMap.congr_fun key y

omit [FiniteDimensional ℝ V] in
private theorem bilin_exteriorPower_basis
    (b : OrthonormalBasis ι ℝ V) {k : ℕ}
    (I J : Set.powersetCard ι k) :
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
    (b : OrthonormalBasis ι ℝ V) {k : ℕ}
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

omit [FiniteDimensional ℝ V] in
private theorem wedgePairing_basis
    (b : OrthonormalBasis ι ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Fintype.card ι)
    (I : Set.powersetCard ι k)
    (J : Set.powersetCard ι l) :
    exteriorPower.wedgePairing vol hkl (b.toBasis.exteriorPower k I)
        (b.toBasis.exteriorPower l J) =
      if J = Set.powersetCard.compl hlk I
        then ((Set.powersetCard.sign I : ℤ) : ℝ) else 0 := by
  rw [exteriorPower.wedgePairing_eq_apply_topVector_smul vol hkl b.toBasis, hvol]
  simp only [one_smul, exteriorPower.coe_basis, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    exteriorPower.basis_repr, Module.Basis.repr_symm_apply, Finsupp.linearCombination_single,
    Module.Basis.groupSMul_apply, Module.Basis.coe_reindex, Module.Basis.coe_dualBasis,
    Pi.smul_apply', Function.comp_apply, LinearMap.smul_apply, Module.Basis.coord_apply]
  have hcompl : ∀ h1 : k + l = Fintype.card ι,
      (Set.powersetCard.compl h1).symm I = Set.powersetCard.compl hlk I := by
    intro h1
    rw [Set.powersetCard.compl_symm]
  have hcompl2 : ∀ h2 : l + k = Fintype.card ι,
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

/-- `hodgeStar_basis` with the complementary-degree equation as an explicit argument. -/
private theorem hodgeStar_basis_aux
    (b : OrthonormalBasis ι ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Fintype.card ι)
    (I : Set.powersetCard ι k) :
    ⋆[vol, hkl] (b.toBasis.exteriorPower k I) =
      ((Set.powersetCard.sign I : ℤ) : ℝ) •
        (b.toBasis.exteriorPower l (Set.powersetCard.compl hlk I)) := by
  have hinj : Function.Injective
      (LinearMap.BilinForm.exteriorPower (innerₗ V) l) :=
    (LinearMap.BilinForm.bijective_exteriorPower (innerₗ V) l
      bijective_innerₗ).injective
  apply hinj
  apply (b.toBasis.exteriorPower l).ext
  intro J
  rw [hodgeStar_spec, wedgePairing_basis b vol hvol hkl hlk I J]
  by_cases hJ : J = Set.powersetCard.compl hlk I
  · subst hJ
    simp [-exteriorPower.coe_basis, map_smul, bilin_exteriorPower_basis]
  · have hCJ : Set.powersetCard.compl hlk I ≠ J := fun hh => hJ hh.symm
    simp [-exteriorPower.coe_basis, map_smul, bilin_exteriorPower_basis, hJ, hCJ]

/-- **The star of a basis wedge.** For `vol` normalised by `vol ω = 1` on the top wedge `ω` of an
orthonormal basis `b` (indexed by any finite linearly ordered type), Mathlib's Hodge star
`⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of bijectivity) sends the
basis wedge indexed by an increasing `k`-subset `I` to the signed basis wedge indexed by the
complement of `I`, the sign being that of the permutation listing `I` before its complement. The
complement is formed with the degree equation `l + k = Fintype.card ι`, derived from `hkl`. -/
theorem hodgeStar_basis
    (b : OrthonormalBasis ι ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (I : Set.powersetCard ι k) :
    ⋆[vol, hkl] (b.toBasis.exteriorPower k I) =
      ((Set.powersetCard.sign I : ℤ) : ℝ) •
        (b.toBasis.exteriorPower l (Set.powersetCard.compl
          (show l + k = Fintype.card ι by rw [← Module.finrank_eq_card_basis b.toBasis]; omega)
          I)) :=
  hodgeStar_basis_aux b vol hvol hkl _ I

omit [FiniteDimensional ℝ V] in
private theorem units_smul_eq_real_smul (u : ℤˣ) (x : ExteriorAlgebra ℝ V) :
    u • x = ((u : ℤ) : ℝ) • x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

omit [FiniteDimensional ℝ V] in
private theorem compl_compl {k l : ℕ}
    (hkl : k + l = Fintype.card ι)
    (hlk : l + k = Fintype.card ι)
    (I : Set.powersetCard ι k) :
    Set.powersetCard.compl hkl (Set.powersetCard.compl hlk I) = I := by
  apply Subtype.ext
  simp

omit [FiniteDimensional ℝ V] in
private theorem sign_empty
    (b : OrthonormalBasis ι ℝ V)
    (s0 : Set.powersetCard ι 0) :
    ((Set.powersetCard.sign s0 : ℤ) : ℝ) = 1 := by
  let stop : Set.powersetCard ι
      (Module.finrank ℝ V) := ⟨Finset.univ, by
      simp [Module.finrank_eq_card_basis b.toBasis]⟩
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
      (by rw [Nat.zero_add, Module.finrank_eq_card_basis b.toBasis] :
        0 + Module.finrank ℝ V = Fintype.card ι)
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
    (b : OrthonormalBasis ι ℝ V)
    {k l : ℕ}
    (hkl : k + l = Fintype.card ι)
    (hlk : l + k = Fintype.card ι)
    (I : Set.powersetCard ι k) :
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
    (I : Set.powersetCard ι k) :
    ((Set.powersetCard.sign I : ℤ) : ℝ) *
      ((Set.powersetCard.sign I : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Set.powersetCard.sign I) with hs | hs <;>
    simp [hs]

/-- For `vol` normalised by `vol ω = 1` on the top wedge `ω` of an orthonormal basis `b` (indexed by
any finite linearly ordered type), Mathlib's Hodge star
`⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of bijectivity) sends
`1 : ⋀^0 V` to the volume element `vol.symm 1`. -/
theorem hodgeStar_one
    (b : OrthonormalBasis ι ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) :
    ⋆[vol, Nat.zero_add _] (1 : ⋀[ℝ]^0 V) = vol.symm 1 := by
  let s0 : Set.powersetCard ι 0 := ⟨∅, by simp⟩
  have hlk0 : Module.finrank ℝ V + 0 =
      Fintype.card ι := by
    rw [Nat.add_zero, Module.finrank_eq_card_basis b.toBasis]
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
  calc ⋆[vol, Nat.zero_add _] (1 : ⋀[ℝ]^0 V)
      = ⋆[vol, Nat.zero_add _] (b.toBasis.exteriorPower 0 s0) := by
        rw [h1]
    _ = ((Set.powersetCard.sign s0 : ℤ) : ℝ) •
          b.toBasis.exteriorPower (Module.finrank ℝ V)
            (Set.powersetCard.compl hlk0 s0) :=
        hodgeStar_basis_aux b vol hvol _ hlk0 s0
    _ = b.toBasis.topVector := by
        rw [htop, sign_empty b s0, one_smul]
    _ = vol.symm 1 := hvolsymm.symm

/-- **The star is an isometry.** For `vol` normalised by `vol ω = 1` on the top wedge `ω` of an
orthonormal basis `b` (indexed by any finite linearly ordered type) and Mathlib's Hodge star
`⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of bijectivity),
`⟪⋆x, ⋆y⟫ = ⟪x, y⟫` for `x, y` of degree `k`. This is one of the two properties left as a TODO in
Mathlib's `exteriorPower.hodgeStar`, here in this Euclidean case (whose normalisation implies
`Δ = 1`). -/
theorem hodgeStar_isometry
    (b : OrthonormalBasis ι ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (x y : ⋀[ℝ]^k V) :
    ⟪⋆[vol, hkl] x, ⋆[vol, hkl] y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hlk : l + k = Fintype.card ι := by rw [← Module.finrank_eq_card_basis b.toBasis]; omega
  rw [← exteriorPower_innerₗ_apply, ← exteriorPower_innerₗ_apply]
  have key : ∀ x y : ⋀[ℝ]^k V,
      LinearMap.BilinForm.exteriorPower (innerₗ V) l
          (⋆[vol, hkl] x) (⋆[vol, hkl] y) =
        LinearMap.BilinForm.exteriorPower (innerₗ V) k x y := by
    intro x y
    have h := bilin_apply_eq_of_basis b
      (F := LinearMap.BilinForm.comp
        (LinearMap.BilinForm.exteriorPower (innerₗ V) l)
        (⋆[vol, hkl]).toLinearMap (⋆[vol, hkl]).toLinearMap)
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

/-- **The double star.** For `vol` normalised by `vol ω = 1` on the top wedge `ω` of an orthonormal
basis `b` (indexed by any finite linearly ordered type), starring twice on `⋀^k V` with Mathlib's
Hodge star `⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of bijectivity)
multiplies by `(-1)^(k l)` for the complementary degree `l`. Mathlib lists this sign among the TODOs
of `exteriorPower.hodgeStar`; what is proved here is this Euclidean case (whose normalisation
implies `Δ = 1`). -/
theorem hodgeStar_hodgeStar
    (b : OrthonormalBasis ι ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Module.finrank ℝ V)
    (x : ⋀[ℝ]^k V) :
    ⋆[vol, hlk] (⋆[vol, hkl] x) = (-1 : ℝ) ^ (k * l) • x := by
  have hklC : k + l = Fintype.card ι := by rw [← Module.finrank_eq_card_basis b.toBasis]; omega
  have hlkC : l + k = Fintype.card ι := by rw [← Module.finrank_eq_card_basis b.toBasis]; omega
  have hFG : (⋆[vol, hlk]).toLinearMap.comp
        (⋆[vol, hkl]).toLinearMap =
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

/-- **The double star in degree `n - k`.** For `vol` normalised by `vol ω = 1` on the top wedge `ω`
of an orthonormal basis `b` (indexed by any finite linearly ordered type), starring twice on `⋀^k V`
with Mathlib's Hodge star `⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of
bijectivity) multiplies by `(-1)^(k (n - k))`, where `n = finrank ℝ V`. This is the form in which
the sign is usually quoted. -/
theorem hodgeStar_hodgeStar_finrank
    (b : OrthonormalBasis ι ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Module.finrank ℝ V)
    (x : ⋀[ℝ]^k V) :
    ⋆[vol, hlk] (⋆[vol, hkl] x) =
      (-1 : ℝ) ^ (k * (Module.finrank ℝ V - k)) • x := by
  have hl : Module.finrank ℝ V - k = l := by omega
  rw [hl]
  exact hodgeStar_hodgeStar b vol hvol hkl hlk x

/-- **The star of `1` is the volume form.** For `vol` normalised by `vol ω = 1` on the top wedge `ω`
of an orthonormal basis `b` (indexed by any finite linearly ordered type), Mathlib's Hodge star
`⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of bijectivity) sends
`1 : ⋀^0 V` to `ω`. -/
theorem hodgeStar_one_eq_topVector
    (b : OrthonormalBasis ι ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) :
    ⋆[vol, Nat.zero_add _] (1 : ⋀[ℝ]^0 V) = b.toBasis.topVector := by
  rw [hodgeStar_one b vol hvol, LinearEquiv.symm_apply_eq, hvol]

/-- **The star of the volume form is `1`.** For `vol` normalised by `vol ω = 1` on the top wedge `ω`
of an orthonormal basis `b` (indexed by any finite linearly ordered type), Mathlib's Hodge star
`⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of bijectivity) sends `ω` to
`1 : ⋀^0 V`; it follows by starring `1` twice. -/
theorem hodgeStar_topVector
    (b : OrthonormalBasis ι ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    (hkl : Module.finrank ℝ V + 0 = Module.finrank ℝ V) :
    ⋆[vol, hkl] b.toBasis.topVector = (1 : ⋀[ℝ]^0 V) := by
  have hdouble := hodgeStar_hodgeStar b vol hvol (k := 0) (l := Module.finrank ℝ V)
    (Nat.zero_add _) hkl (1 : ⋀[ℝ]^0 V)
  rw [hodgeStar_one_eq_topVector b vol hvol] at hdouble
  simpa using hdouble

/-- **The defining identity of the Euclidean star.** For `vol` normalised by `vol ω = 1` on the top
wedge `ω` of an orthonormal basis `b` (indexed by any finite linearly ordered type) and Mathlib's
Hodge star `⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of bijectivity),
the wedge `α ∧ ⋆β` of `α, β` of degree `k`, read through `vol`, is the inner product `⟪α, β⟫`: this
is the pairing identity `α ∧ ⋆β = ⟪α, β⟫ ω`. -/
theorem wedgePairing_hodgeStar
    (b : OrthonormalBasis ι ℝ V)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (α β : ⋀[ℝ]^k V) :
    exteriorPower.wedgePairing vol hkl α (⋆[vol, hkl] β) = ⟪α, β⟫_ℝ := by
  rw [← hodgeStar_spec vol hkl α (⋆[vol, hkl] β), exteriorPower_innerₗ_apply]
  exact hodgeStar_isometry b vol hvol hkl α β

end MathlibExt.LinearAlgebra.HodgeStarEuclidean
