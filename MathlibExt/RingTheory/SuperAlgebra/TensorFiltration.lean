/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.WeilTensor
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The total augmentation filtration of a Koszul tensor product

Let `R` be a commutative ring, and let `p` and `q` be algebra endomorphisms of `R`-algebras `A`
and `B` whose parity eigenspaces carry supplied gradings. For augmentations `ε : A →ₐ[R] R` and
`δ : B →ₐ[R] R` invariant under `p` and `q`, the `n`th step of the total filtration of the
Koszul tensor product `p.parityPiece ᵍ⊗[R] q.parityPiece` is the supremum over `i + j = n` of
the images of `(ker ε)^i ⊗ (ker δ)^j`.

* Multiplication adds total degrees. The algebras need not be commutative, and neither an inverse
  of two nor finiteness is assumed.
* Step one is the kernel of every linear map sending `a ⊗ b` to `ε a * δ b`.
* If `(ker ε)^(m+1)` and `(ker δ)^(n+1)` vanish, so does step `m + n + 1`, and therefore the
  `(m + n + 1)`st power of the kernel of a tensor augmentation.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w

namespace GradedTensorProduct

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable (p : A →ₐ[R] A) (q : B →ₐ[R] B)
variable [GradedAlgebra p.parityPiece] [GradedAlgebra q.parityPiece]

local notation "T" => p.parityPiece ᵍ⊗[R] q.parityPiece

/-- The transported tensor image `tensorSubmodule p q U V` is monotone in both factor
submodules. -/
theorem tensorSubmodule_mono {U U' : Submodule R A} {V V' : Submodule R B}
    (hU : U ≤ U') (hV : V ≤ V') :
    tensorSubmodule p q U V ≤ tensorSubmodule p q U' V' :=
  Submodule.map_mono (TensorProduct.range_mapIncl_mono hU hV)

/-- The transported tensor image of the zero submodule and any `V` is zero. -/
@[simp]
theorem tensorSubmodule_bot_left (V : Submodule R B) :
    tensorSubmodule p q (⊥ : Submodule R A) V = ⊥ := by
  rw [tensorSubmodule, TensorProduct.range_mapIncl, Submodule.map₂_bot_left,
    Submodule.map_bot]

/-- The transported tensor image of any `U` and the zero submodule is zero. -/
@[simp]
theorem tensorSubmodule_bot_right (U : Submodule R A) :
    tensorSubmodule p q U (⊥ : Submodule R B) = ⊥ := by
  rw [tensorSubmodule, TensorProduct.range_mapIncl, Submodule.map₂_bot_right,
    Submodule.map_bot]

/-- The `n`th total augmentation filtration step of the Koszul tensor
`p.parityPiece ᵍ⊗[R] q.parityPiece` over a commutative ring `R`, for `ε : A →ₐ[R] R` and
`δ : B →ₐ[R] R`: the supremum over `(i, j)` with `i + j = n` of
`tensorSubmodule p q (ε.augmentationIdealFiltration i) (δ.augmentationIdealFiltration j)`,
the image of `(ker ε)^i ⊗ (ker δ)^j`, where a zeroth power is the whole algebra. -/
def tensorFiltration (ε : A →ₐ[R] R) (δ : B →ₐ[R] R) (n : ℕ) : Submodule R T :=
  ⨆ ij ∈ Finset.antidiagonal n,
    tensorSubmodule p q (ε.augmentationIdealFiltration ij.1) (δ.augmentationIdealFiltration ij.2)

/-- The bidegree-`(i, j)` tensor image lies in the total filtration step `n` when `i + j = n`. -/
theorem tensorSubmodule_le_tensorFiltration (ε : A →ₐ[R] R) (δ : B →ₐ[R] R)
    {i j n : ℕ} (h : i + j = n) :
    tensorSubmodule p q (ε.augmentationIdealFiltration i) (δ.augmentationIdealFiltration j) ≤
      tensorFiltration p q ε δ n :=
  le_iSup₂_of_le (i, j) (Finset.mem_antidiagonal.mpr h) le_rfl

/-- If `ε (p x) = ε x` and `δ (q y) = δ y` for all `x` and `y`, multiplication on the Koszul
tensor adds total filtration degrees: step `m` times step `n` lies in step `m + n`. Neither
factor need be commutative, and neither an inverse of two nor finiteness is assumed. -/
theorem tensorFiltration_mul_le (ε : A →ₐ[R] R) (δ : B →ₐ[R] R)
    (hε : ∀ x, ε (p x) = ε x) (hδ : ∀ x, δ (q x) = δ x) (m n : ℕ) :
    tensorFiltration p q ε δ m * tensorFiltration p q ε δ n ≤ tensorFiltration p q ε δ (m + n) := by
  simp only [tensorFiltration, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro kl hkl ij hij
  rw [Finset.mem_antidiagonal] at hij hkl
  calc
    _ ≤ tensorSubmodule p q
          (ε.augmentationIdealFiltration ij.1 * ε.augmentationIdealFiltration kl.1)
          (δ.augmentationIdealFiltration ij.2 * δ.augmentationIdealFiltration kl.2) :=
      tensorSubmodule_mul_le p q _ _ _ _
        (fun _ hx ↦ AlgHom.augmentationIdealFiltration_parity_mem p ε hε kl.1 hx)
        (δ.augmentationIdealFiltration_isHomogeneous q hδ ij.2)
    _ ≤ tensorSubmodule p q (ε.augmentationIdealFiltration (ij.1 + kl.1))
          (δ.augmentationIdealFiltration (ij.2 + kl.2)) :=
      tensorSubmodule_mono p q (ε.augmentationIdealFiltration_mul_le _ _)
        (δ.augmentationIdealFiltration_mul_le _ _)
    _ ≤ tensorFiltration p q ε δ (m + n) :=
      tensorSubmodule_le_tensorFiltration p q ε δ (by omega)

/-- If `(ker ε)^(m+1) = ⊥` and `(ker δ)^(n+1) = ⊥`, as two-sided ideals, then the total
filtration step `m + n + 1` of the Koszul tensor is zero. -/
theorem tensorFiltration_eq_bot (ε : A →ₐ[R] R) (δ : B →ₐ[R] R) {m n : ℕ}
    (hA : RingHom.ker ε.toRingHom ^ (m + 1) = ⊥) (hB : RingHom.ker δ.toRingHom ^ (n + 1) = ⊥) :
    tensorFiltration p q ε δ (m + n + 1) = ⊥ := by
  refine le_bot_iff.mp ?_
  simp only [tensorFiltration, iSup_le_iff]
  intro ij hij
  rw [Finset.mem_antidiagonal] at hij
  rcases (show m + 1 ≤ ij.1 ∨ n + 1 ≤ ij.2 by omega) with h | h
  · rw [ε.augmentationIdealFiltration_eq_bot_of_pow hA h, tensorSubmodule_bot_left]
  · rw [δ.augmentationIdealFiltration_eq_bot_of_pow hB h, tensorSubmodule_bot_right]

/-- Over a commutative ring `R`, for `ε : A →ₐ[R] R` and `δ : B →ₐ[R] R`, the total filtration
step one of the Koszul tensor is the kernel of every `R`-linear map `τ` with
`τ (a ⊗ b) = ε a * δ b`: the sum of the images of `ker ε ⊗ B` and `A ⊗ ker δ` is `ker τ`. No
parity invariance is needed. -/
theorem tensorFiltration_one (ε : A →ₐ[R] R) (δ : B →ₐ[R] R) (τ : T →ₗ[R] R)
    (hτ : ∀ a b, τ (a ᵍ⊗ₜ[R] b) = ε a * δ b) :
    tensorFiltration p q ε δ 1 = LinearMap.ker τ := by
  have hKA : ε.augmentationIdealFiltration 1 = LinearMap.ker ε.toLinearMap := by
    rw [ε.augmentationIdealFiltration_eq_kernel_pow one_ne_zero, pow_one]
  have hKB : δ.augmentationIdealFiltration 1 = LinearMap.ker δ.toLinearMap := by
    rw [δ.augmentationIdealFiltration_eq_kernel_pow one_ne_zero, pow_one]
  let e := of R p.parityPiece q.parityPiece
  have hτe : τ ∘ₗ e.toLinearMap =
      (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map ε.toLinearMap δ.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    simpa using hτ a b
  apply le_antisymm
  · simp only [tensorFiltration, iSup_le_iff]
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [LinearMap.mem_ker]
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
        obtain ⟨a, ha⟩ := a
        obtain ⟨b, hb⟩ := b
        change τ (a ᵍ⊗ₜ[R] b) = 0
        rw [hτ]
        rcases (show (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h : a ∈ ε.augmentationIdealFiltration 1 := ha
          rw [hKA, LinearMap.mem_ker] at h
          rw [show ε a = 0 from h, zero_mul]
        · have h : b ∈ δ.augmentationIdealFiltration 1 := hb
          rw [hKB, LinearMap.mem_ker] at h
          rw [show δ b = 0 from h, mul_zero]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  · intro x hx
    have hmap : e.symm x ∈ LinearMap.ker (TensorProduct.map ε.toLinearMap δ.toLinearMap) := by
      rw [LinearMap.mem_ker]
      apply (TensorProduct.lid R R).injective
      have h := LinearMap.congr_fun hτe (e.symm x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
      rw [map_zero, ← LinearMap.mem_ker.mp hx, h]
    have hsA : Function.Surjective ε.toLinearMap := fun r ↦ ⟨algebraMap R A r, ε.commutes r⟩
    have hsB : Function.Surjective δ.toLinearMap := fun r ↦ ⟨algebraMap R B r, δ.commutes r⟩
    rw [TensorProduct.map_ker (LinearMap.exact_subtype_ker_map ε.toLinearMap) hsA
      (LinearMap.exact_subtype_ker_map δ.toLinearMap) hsB] at hmap
    obtain ⟨_, ⟨zl, rfl⟩, _, ⟨zr, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hmap
    rw [← e.apply_symm_apply x, ← hsum, map_add]
    have hA0 (a : A) : a ∈ ε.augmentationIdealFiltration 0 := by
      rw [AlgHom.augmentationIdealFiltration_zero]
      exact Submodule.mem_top
    have hB0 (b : B) : b ∈ δ.augmentationIdealFiltration 0 := by
      rw [AlgHom.augmentationIdealFiltration_zero]
      exact Submodule.mem_top
    refine Submodule.add_mem _ ?_ ?_
    · refine tensorSubmodule_le_tensorFiltration p q ε δ (i := 0) (j := 1) rfl ?_
      refine ⟨_, ⟨TensorProduct.map (LinearMap.id.codRestrict _ hA0)
        (Submodule.inclusion hKB.ge) zl, ?_⟩, rfl⟩
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      rfl
    · refine tensorSubmodule_le_tensorFiltration p q ε δ (i := 1) (j := 0) rfl ?_
      refine ⟨_, ⟨TensorProduct.map (Submodule.inclusion hKA.ge)
        (LinearMap.id.codRestrict _ hB0) zr, ?_⟩, rfl⟩
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      rfl

/-- If `ε (p x) = ε x` and `δ (q y) = δ y` for all `x` and `y`, the `n`th power of the total
filtration step one lies in step `n`. -/
theorem tensorFiltration_one_pow_le (ε : A →ₐ[R] R) (δ : B →ₐ[R] R)
    (hε : ∀ x, ε (p x) = ε x) (hδ : ∀ x, δ (q x) = δ x) (n : ℕ) :
    tensorFiltration p q ε δ 1 ^ n ≤ tensorFiltration p q ε δ n := by
  induction n with
  | zero =>
      rw [pow_zero, Submodule.one_eq_range]
      rintro _ ⟨r, rfl⟩
      refine tensorSubmodule_le_tensorFiltration p q ε δ (i := 0) (j := 0) rfl ?_
      rw [Algebra.linearMap_apply, algebraMap_def]
      refine tmul_mem_tensorSubmodule p q _ _ ?_ ?_ <;>
        rw [AlgHom.augmentationIdealFiltration_zero] <;> exact Submodule.mem_top
  | succ n ih =>
      rw [pow_succ]
      exact (Submodule.mul_le.mpr fun a ha b hb ↦ Submodule.mul_mem_mul (ih ha) hb).trans
        (tensorFiltration_mul_le p q ε δ hε hδ n 1)

/-- Nilpotence orders add along Koszul tensor products. Let `R` be a commutative ring, and let
`ε : A →ₐ[R] R` and `δ : B →ₐ[R] R` satisfy `ε (p x) = ε x` and `δ (q y) = δ y` for all `x` and
`y`, where `p` and `q` have supplied parity eigenspace gradings. If the two-sided ideals satisfy
`(ker ε)^(m+1) = ⊥` and `(ker δ)^(n+1) = ⊥`, then `(ker τ)^(m+n+1) = ⊥` for every `R`-algebra
map `τ` on the Koszul tensor with `τ (a ⊗ b) = ε a * δ b`. The algebras need not be
commutative. -/
theorem ker_pow_eq_bot (ε : A →ₐ[R] R) (δ : B →ₐ[R] R)
    (hε : ∀ x, ε (p x) = ε x) (hδ : ∀ x, δ (q x) = δ x) (τ : T →ₐ[R] R)
    (hτ : ∀ a b, τ (a ᵍ⊗ₜ[R] b) = ε a * δ b) {m n : ℕ}
    (hA : RingHom.ker ε.toRingHom ^ (m + 1) = ⊥) (hB : RingHom.ker δ.toRingHom ^ (n + 1) = ⊥) :
    RingHom.ker τ.toRingHom ^ (m + n + 1) = ⊥ := by
  have hk : LinearMap.ker τ.toLinearMap ^ (m + n + 1) = ⊥ := by
    rw [← tensorFiltration_one p q ε δ τ.toLinearMap hτ]
    exact le_bot_iff.mp ((tensorFiltration_one_pow_le p q ε δ hε hδ _).trans
      (tensorFiltration_eq_bot p q ε δ hA hB).le)
  exact τ.augmentationIdeal_pow_eq_bot (m + n) fun x hx ↦
    (Submodule.pow_eq_bot_iff_ordered_products _ _).mp hk x fun i ↦ LinearMap.mem_ker.mpr (hx i)

end GradedTensorProduct
