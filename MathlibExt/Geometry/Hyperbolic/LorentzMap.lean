/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.Lorentzian
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.RootSystem.OfBilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lorentz transformations

Lorentzian space is `Minkowski n = ℝ × ℝⁿ` with the time coordinate first and the Lorentz form
`lorentzForm x y = ⟪x.2, y.2⟫ - x.1 * y.1` of signature `(−, +, …, +)`. A *Lorentz map* is any
function `f` preserving the Lorentz form, `lorentzForm (f x) (f y) = lorentzForm x y`; no linearity
is assumed. We prove that Lorentz maps are automatically linear and bijective, and characterise
them by their values on the standard basis. In coordinates (time coordinate first), the Lorentz
form is `xᵀ J y` for the diagonal matrix `J = diag (-1, 1, …, 1)`, and a matrix `A` acts as a
Lorentz map iff `Aᵀ J A = J`, iff `A J Aᵀ = J`, iff its columns (or rows) are Lorentz orthonormal;
then `det A = ±1`.

A Lorentz map is *positive* if it maps future-pointing time-like vectors to future-pointing ones,
and *negative* if it maps them to past-pointing ones; every Lorentz map is one or the other,
according to the image of the time axis `(1, 0)`. Lorentz maps that are linear equivalences form
the Lorentz group `lorentzGroup n`, and the positive ones the positive Lorentz group
`positiveLorentzGroup n`. Reflections `v ↦ v - (2 ⟪v, u⟫_L / ⟪u, u⟫_L) u` in non-null vectors `u`
are Lorentz maps.

## Main declarations

* `MathlibExt.Hyperbolic.IsLorentzMap`, `IsPositiveLorentzMap`, `IsNegativeLorentzMap`.
* `forall_lorentzForm_eq_zero_iff`: the Lorentz form is nondegenerate.
* `IsLorentzMap.exists_linearMap`, `IsLorentzMap.bijective`, `IsLorentzMap.toLinearEquiv`:
  Lorentz maps are linear bijections.
* `standardBasis`, `lorentzSignature`, `lorentzForm_standardBasis`, `isLorentzMap_iff`.
* `matrixToLin`, `isLorentzMap_matrixToLin_iff`, `isLorentzMap_matrixToLin_iff'`,
  `isLorentzMap_matrixToLin_iff_columns`, `isLorentzMap_matrixToLin_iff_rows`,
  `det_eq_one_or_neg_one_of_isLorentzMap`.
* `IsLorentzMap.isPositive_or_isNegative`, `isPositiveLorentzMap_iff`.
* `lorentzGroup`, `positiveLorentzGroup`.
* `nondegenerate_lorentzForm`, `toMatrix_lorentzForm`.
* `lorentzReflection` (Mathlib's `Module.reflection` for the Lorentz form),
  `isLorentzMap_lorentzReflection`, `lorentzReflection_mem_lorentzGroup`,
  `lorentzReflection_involutive`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Section 3.1.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

noncomputable section

open Module
open scoped Matrix

namespace MathlibExt.Hyperbolic

variable {n : ℕ}

/-! ### Nondegeneracy -/

/-- The Lorentz form is nondegenerate: only the zero vector is Lorentz-orthogonal to every
vector. -/
theorem forall_lorentzForm_eq_zero_iff {x : Minkowski n} :
    (∀ y, lorentzForm x y = 0) ↔ x = 0 := by
  refine ⟨fun hx => ?_, fun hx y => by simp [hx]⟩
  have ht : x.1 = 0 := by simpa [lorentzForm_apply] using hx (1, 0)
  have hs : x.2 = 0 := by simpa [lorentzForm_apply] using hx (0, x.2)
  exact Prod.ext ht hs

/-- The Lorentz form is nondegenerate in the sense of `LinearMap.Nondegenerate`. -/
theorem nondegenerate_lorentzForm :
    (lorentzForm : LinearMap.BilinForm ℝ (Minkowski n)).Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft fun x y h => by
    rwa [lorentzForm_comm]).mpr fun _ hx => forall_lorentzForm_eq_zero_iff.mp hx

/-- A vector of Lorentzian space is determined by its Lorentz products with all vectors. -/
theorem eq_of_forall_lorentzForm_eq {x y : Minkowski n}
    (h : ∀ z, lorentzForm x z = lorentzForm y z) : x = y := by
  rw [← sub_eq_zero]
  exact forall_lorentzForm_eq_zero_iff.mp fun z => by rw [map_sub, LinearMap.sub_apply, h, sub_self]

/-! ### Lorentz maps -/

/-- A **Lorentz map** is a function of Lorentzian space `ℝ × ℝⁿ` (time coordinate first) preserving
the Lorentz form of signature `(−, +, …, +)`: `lorentzForm (f x) (f y) = lorentzForm x y`. This is
Mathlib's `LinearMap.IsOrthogonal lorentzForm f`. No linearity is assumed; it is a consequence
(`IsLorentzMap.exists_linearMap`). -/
abbrev IsLorentzMap (f : Minkowski n → Minkowski n) : Prop :=
  lorentzForm.IsOrthogonal f

/-- A **positive Lorentz map** is a Lorentz map sending future-pointing time-like vectors (positive
time coordinate) to future-pointing time-like vectors. -/
def IsPositiveLorentzMap (f : Minkowski n → Minkowski n) : Prop :=
  IsLorentzMap f ∧ ∀ x, IsFutureTimelike x → IsFutureTimelike (f x)

/-- A **negative Lorentz map** is a Lorentz map sending future-pointing time-like vectors to
past-pointing time-like vectors. -/
def IsNegativeLorentzMap (f : Minkowski n → Minkowski n) : Prop :=
  IsLorentzMap f ∧ ∀ x, IsFutureTimelike x → IsPastTimelike (f x)

theorem isLorentzMap_id : IsLorentzMap (id : Minkowski n → Minkowski n) := fun _ _ => rfl

theorem IsLorentzMap.comp {f g : Minkowski n → Minkowski n} (hf : IsLorentzMap f)
    (hg : IsLorentzMap g) : IsLorentzMap (f ∘ g) := fun x y => by
  simp only [Function.comp, hf (g x), hg x y]

/-- A linear map preserving the Lorentz form is injective. -/
theorem IsLorentzMap.injective_of_linearMap {L : Minkowski n →ₗ[ℝ] Minkowski n}
    (hL : IsLorentzMap L) : Function.Injective L := fun x y hxy =>
  eq_of_forall_lorentzForm_eq fun z => by rw [← hL x z, ← hL y z, hxy]

/-- A linear map preserves the Lorentz form iff it preserves the Lorentz products of the vectors
of some basis. -/
theorem isLorentzMap_linearMap_iff {ι : Type*} (b : Basis ι ℝ (Minkowski n))
    (L : Minkowski n →ₗ[ℝ] Minkowski n) :
    IsLorentzMap L ↔ ∀ i j, lorentzForm (L (b i)) (L (b j)) = lorentzForm (b i) (b j) := by
  refine ⟨fun h i j => h _ _, fun h => ?_⟩
  have he : lorentzForm.compl₁₂ L L = (lorentzForm : LinearMap.BilinForm ℝ (Minkowski n)) :=
    b.ext fun i => b.ext fun j => h i j
  exact fun x y => LinearMap.congr_fun₂ he x y

/-- **Lorentz maps are linear.** Every function of Lorentzian space preserving the Lorentz form is
(the underlying function of) a real linear map. -/
theorem IsLorentzMap.exists_linearMap {f : Minkowski n → Minkowski n} (hf : IsLorentzMap f) :
    ∃ L : Minkowski n →ₗ[ℝ] Minkowski n, ⇑L = f := by
  let b := Module.finBasis ℝ (Minkowski n)
  let L := b.constr ℝ (fun i => f (b i))
  have hL : IsLorentzMap L := (isLorentzMap_linearMap_iff b L).mpr fun i j => by
    simpa only [L, Basis.constr_basis] using hf (b i) (b j)
  have hsurj : Function.Surjective L := LinearMap.surjective_of_injective hL.injective_of_linearMap
  refine ⟨L, funext fun x => eq_of_forall_lorentzForm_eq fun y => ?_⟩
  obtain ⟨z, rfl⟩ := hsurj y
  have he : (lorentzForm (f x)).comp L = lorentzForm x :=
    b.ext fun i => by simpa only [L, LinearMap.comp_apply, Basis.constr_basis] using hf x (b i)
  exact (hL x z).trans (LinearMap.congr_fun he z).symm

/-- **Lorentz maps are bijective.** -/
theorem IsLorentzMap.bijective {f : Minkowski n → Minkowski n} (hf : IsLorentzMap f) :
    Function.Bijective f := by
  obtain ⟨L, rfl⟩ := hf.exists_linearMap
  exact ⟨hf.injective_of_linearMap, LinearMap.surjective_of_injective hf.injective_of_linearMap⟩

/-- A Lorentz map as a linear equivalence of Lorentzian space. -/
def IsLorentzMap.toLinearEquiv {f : Minkowski n → Minkowski n} (hf : IsLorentzMap f) :
    Minkowski n ≃ₗ[ℝ] Minkowski n :=
  LinearEquiv.ofBijective hf.exists_linearMap.choose
    (by rw [hf.exists_linearMap.choose_spec]; exact hf.bijective)

@[simp]
theorem IsLorentzMap.coe_toLinearEquiv {f : Minkowski n → Minkowski n} (hf : IsLorentzMap f) :
    ⇑hf.toLinearEquiv = f :=
  hf.exists_linearMap.choose_spec

/-- The inverse of a Lorentz linear equivalence is a Lorentz map. -/
theorem IsLorentzMap.symm {e : Minkowski n ≃ₗ[ℝ] Minkowski n} (he : IsLorentzMap e) :
    IsLorentzMap e.symm := fun x y => by
  have h := he (e.symm x) (e.symm y)
  simp only [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-! ### Coordinates and the signature matrix -/

/-- The coordinates of a vector of Lorentzian space, time coordinate first:
`x ↦ (x.1, x.2 0, …, x.2 (n - 1))`. -/
def coordEquiv (n : ℕ) : Minkowski n ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x := Fin.cons x.1 (fun i => x.2 i)
  invFun x := (x 0, WithLp.toLp 2 (fun i => x i.succ))
  left_inv _ := Prod.ext rfl (PiLp.ext fun _ => rfl)
  right_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  map_add' _ _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  map_smul' _ _ := funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- The standard basis of Lorentzian space: the time axis followed by the `n` space axes. -/
def standardBasis (n : ℕ) : Basis (Fin (n + 1)) ℝ (Minkowski n) :=
  (Pi.basisFun ℝ (Fin (n + 1))).map (coordEquiv n).symm

/-- The signature matrix `J = diag (-1, 1, …, 1)` of the Lorentz form (time coordinate first). -/
def lorentzSignature (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (Fin.cons (-1) fun _ => 1)

/-- In coordinates, the Lorentz form is `xᵀ J y`. -/
theorem lorentzForm_eq_dotProduct (x y : Minkowski n) :
    lorentzForm x y = coordEquiv n x ⬝ᵥ (lorentzSignature n *ᵥ coordEquiv n y) := by
  rw [lorentzForm_eq_sum]
  simp [lorentzSignature, coordEquiv, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_succ]

private theorem coordEquiv_standardBasis (i : Fin (n + 1)) :
    coordEquiv n (standardBasis n i) = Pi.single i 1 := by
  simp [standardBasis, Basis.map_apply, Pi.basisFun_apply]

/-- The Lorentz products of the standard basis vectors are the entries of `J`. -/
theorem lorentzForm_standardBasis (i j : Fin (n + 1)) :
    lorentzForm (standardBasis n i) (standardBasis n j) = lorentzSignature n i j := by
  rw [lorentzForm_eq_dotProduct, coordEquiv_standardBasis, coordEquiv_standardBasis]
  simp [dotProduct, Pi.single_apply]

/-- The matrix of the Lorentz form in the standard basis is `J`. -/
theorem toMatrix_lorentzForm :
    LinearMap.BilinForm.toMatrix (standardBasis n) lorentzForm = lorentzSignature n := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, lorentzForm_standardBasis]

/-- **Characterisation of Lorentz maps.** A function of Lorentzian space preserves the Lorentz form
iff it is linear and the images of the standard basis vectors have the Lorentz products of the
standard basis, i.e. form a Lorentz orthonormal family. -/
theorem isLorentzMap_iff (f : Minkowski n → Minkowski n) :
    IsLorentzMap f ↔ (∃ L : Minkowski n →ₗ[ℝ] Minkowski n, ⇑L = f) ∧
      ∀ i j, lorentzForm (f (standardBasis n i)) (f (standardBasis n j)) = lorentzSignature n i j :=
  ⟨fun hf => ⟨hf.exists_linearMap, fun i j => by rw [hf, lorentzForm_standardBasis]⟩,
    fun ⟨⟨L, hL⟩, h⟩ => hL ▸ (isLorentzMap_linearMap_iff (standardBasis n) L).mpr fun i j => by
      rw [hL, h, lorentzForm_standardBasis]⟩

/-! ### Lorentzian matrices -/

/-- The linear map of Lorentzian space acting as the matrix `A` on time-first coordinates. -/
def matrixToLin (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Minkowski n →ₗ[ℝ] Minkowski n :=
  (coordEquiv n).symm.toLinearMap ∘ₗ A.mulVecLin ∘ₗ (coordEquiv n).toLinearMap

theorem coordEquiv_matrixToLin (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Minkowski n) :
    coordEquiv n (matrixToLin A x) = A *ᵥ coordEquiv n x := by
  simp [matrixToLin]

private theorem lorentzSignature_mul_self : lorentzSignature n * lorentzSignature n = 1 := by
  rw [lorentzSignature, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact Fin.cases (by simp) (fun _ => by simp) i

private theorem lorentzSignature_transpose : (lorentzSignature n)ᵀ = lorentzSignature n := by
  simp [lorentzSignature]

/-- **Lorentzian matrices.** The matrix `A` acts as a Lorentz map of Lorentzian space iff
`Aᵀ J A = J`, where `J = diag (-1, 1, …, 1)`. -/
theorem isLorentzMap_matrixToLin_iff (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsLorentzMap (matrixToLin A) ↔ Aᵀ * lorentzSignature n * A = lorentzSignature n := by
  have key : ∀ x y : Fin (n + 1) → ℝ, (A *ᵥ x) ⬝ᵥ (lorentzSignature n *ᵥ (A *ᵥ y)) =
      x ⬝ᵥ ((Aᵀ * lorentzSignature n * A) *ᵥ y) := fun x y => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
      dotProduct_comm]
  have hform : ∀ x y, lorentzForm (matrixToLin A x) (matrixToLin A y) =
      coordEquiv n x ⬝ᵥ ((Aᵀ * lorentzSignature n * A) *ᵥ coordEquiv n y) := fun x y => by
    rw [lorentzForm_eq_dotProduct, coordEquiv_matrixToLin, coordEquiv_matrixToLin, key]
  constructor
  · intro h
    ext i j
    have hij := h (standardBasis n i) (standardBasis n j)
    rw [hform, lorentzForm_standardBasis, coordEquiv_standardBasis, coordEquiv_standardBasis]
      at hij
    simpa [dotProduct, Pi.single_apply] using hij
  · intro h x y
    rw [hform, h, ← lorentzForm_eq_dotProduct]

/-- **Lorentzian matrices**, row form: `Aᵀ J A = J` iff `A J Aᵀ = J`. -/
theorem transpose_mul_lorentzSignature_mul_eq_iff (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Aᵀ * lorentzSignature n * A = lorentzSignature n ↔
      A * lorentzSignature n * Aᵀ = lorentzSignature n := by
  have aux : ∀ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Bᵀ * lorentzSignature n * B = lorentzSignature n →
        B * lorentzSignature n * Bᵀ = lorentzSignature n := fun B hB => by
    have hleft : (lorentzSignature n * Bᵀ * lorentzSignature n) * B = 1 := by
      calc _ = lorentzSignature n * (Bᵀ * lorentzSignature n * B) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB, lorentzSignature_mul_self]
    have hright := mul_eq_one_comm.mp hleft
    calc B * lorentzSignature n * Bᵀ =
          (B * (lorentzSignature n * Bᵀ * lorentzSignature n)) * lorentzSignature n := by
          simp only [Matrix.mul_assoc, lorentzSignature_mul_self, Matrix.mul_one]
      _ = lorentzSignature n := by rw [hright, Matrix.one_mul]
  refine ⟨aux A, fun h => ?_⟩
  simpa using aux Aᵀ (by simpa using h)

theorem isLorentzMap_matrixToLin_iff' (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsLorentzMap (matrixToLin A) ↔ A * lorentzSignature n * Aᵀ = lorentzSignature n :=
  (isLorentzMap_matrixToLin_iff A).trans (transpose_mul_lorentzSignature_mul_eq_iff A)

/-- The vector of Lorentzian space whose time-first coordinates form the `j`-th column of `A`. -/
def matrixColumn (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin (n + 1)) : Minkowski n :=
  (coordEquiv n).symm fun i => A i j

private theorem matrixToLin_standardBasis (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (j : Fin (n + 1)) : matrixToLin A (standardBasis n j) = matrixColumn A j := by
  apply (coordEquiv n).injective
  rw [coordEquiv_matrixToLin, coordEquiv_standardBasis, Matrix.mulVec_single_one, matrixColumn,
    LinearEquiv.apply_symm_apply]
  rfl

/-- **Lorentzian matrices**, column form: `A` acts as a Lorentz map iff its columns are Lorentz
orthonormal: `lorentzForm (column i) (column j) = J i j`. -/
theorem isLorentzMap_matrixToLin_iff_columns (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsLorentzMap (matrixToLin A) ↔
      ∀ i j, lorentzForm (matrixColumn A i) (matrixColumn A j) = lorentzSignature n i j := by
  rw [isLorentzMap_iff]
  simp only [matrixToLin_standardBasis]
  exact ⟨fun h => h.2, fun h => ⟨⟨_, rfl⟩, h⟩⟩

/-- **Lorentzian matrices**, row form: `A` acts as a Lorentz map iff its rows (the columns of `Aᵀ`)
are Lorentz orthonormal. -/
theorem isLorentzMap_matrixToLin_iff_rows (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsLorentzMap (matrixToLin A) ↔
      ∀ i j, lorentzForm (matrixColumn Aᵀ i) (matrixColumn Aᵀ j) = lorentzSignature n i j := by
  rw [← isLorentzMap_matrixToLin_iff_columns, isLorentzMap_matrixToLin_iff',
    isLorentzMap_matrixToLin_iff, Matrix.transpose_transpose]

/-- The determinant of a Lorentzian matrix is `1` or `-1`. -/
theorem det_eq_one_or_neg_one_of_isLorentzMap {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsLorentzMap (matrixToLin A)) : A.det = 1 ∨ A.det = -1 := by
  have h := congrArg Matrix.det ((isLorentzMap_matrixToLin_iff A).mp hA)
  have hJ : (lorentzSignature n).det = -1 := by
    simp [lorentzSignature, Matrix.det_diagonal, Fin.prod_univ_succ]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hJ] at h
  have hp : (A.det - 1) * (A.det + 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp hp with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-! ### Positive and negative Lorentz maps -/

private theorem isFutureTimelike_one_zero : IsFutureTimelike ((1, 0) : Minkowski n) := by
  rw [isFutureTimelike_iff]
  simp

/-- A Lorentz map sending the time axis vector `(1, 0)` to a future-pointing vector is positive. -/
theorem IsLorentzMap.isPositive_of_isFutureTimelike {f : Minkowski n → Minkowski n}
    (hf : IsLorentzMap f) (h : IsFutureTimelike (f (1, 0))) : IsPositiveLorentzMap f := by
  refine ⟨hf, fun v hv => h.isFutureTimelike_of_lorentzForm_neg ?_ ?_⟩
  · rw [IsTimelike, hf]; exact hv.1
  · rw [hf]; exact isFutureTimelike_one_zero.lorentzForm_neg hv

/-- A Lorentz map sending the time axis vector `(1, 0)` to a past-pointing vector is negative. -/
theorem IsLorentzMap.isNegative_of_isPastTimelike {f : Minkowski n → Minkowski n}
    (hf : IsLorentzMap f) (h : IsPastTimelike (f (1, 0))) : IsNegativeLorentzMap f := by
  have hg : IsLorentzMap (fun x => -f x) := fun x y => by
    change lorentzForm (-f x) (-f y) = _
    rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg, hf]
  have hp := hg.isPositive_of_isFutureTimelike ((isFutureTimelike_neg_iff _).mpr h)
  exact ⟨hf, fun v hv => (isFutureTimelike_neg_iff _).mp (hp.2 v hv)⟩

/-- **Every Lorentz map is positive or negative** (and not both, by
`IsPositiveLorentzMap.not_isNegative`). -/
theorem IsLorentzMap.isPositive_or_isNegative {f : Minkowski n → Minkowski n}
    (hf : IsLorentzMap f) : IsPositiveLorentzMap f ∨ IsNegativeLorentzMap f := by
  have ht : IsTimelike (f (1, 0)) := by
    rw [IsTimelike, hf]; exact isFutureTimelike_one_zero.1
  rcases ht.isFutureTimelike_or_isPastTimelike with h | h
  · exact Or.inl (hf.isPositive_of_isFutureTimelike h)
  · exact Or.inr (hf.isNegative_of_isPastTimelike h)

theorem IsPositiveLorentzMap.not_isNegative {f : Minkowski n → Minkowski n}
    (hf : IsPositiveLorentzMap f) : ¬ IsNegativeLorentzMap f := fun hn => by
  have h1 := (hf.2 _ isFutureTimelike_one_zero).2
  have h2 := (hn.2 _ isFutureTimelike_one_zero).2
  linarith

/-- A Lorentz map is positive iff the image of the time axis vector `(1, 0)` has positive time
coordinate. -/
theorem isPositiveLorentzMap_iff {f : Minkowski n → Minkowski n} (hf : IsLorentzMap f) :
    IsPositiveLorentzMap f ↔ 0 < (f (1, 0)).1 := by
  refine ⟨fun h => (h.2 _ isFutureTimelike_one_zero).2, fun h => ?_⟩
  refine hf.isPositive_of_isFutureTimelike ⟨?_, h⟩
  rw [IsTimelike, hf]; exact isFutureTimelike_one_zero.1

/-- The inverse of a positive Lorentz linear equivalence is positive. -/
theorem IsPositiveLorentzMap.symm {e : Minkowski n ≃ₗ[ℝ] Minkowski n}
    (he : IsPositiveLorentzMap e) : IsPositiveLorentzMap e.symm := by
  refine ⟨he.1.symm, fun v hv => ?_⟩
  rcases he.1.symm.isPositive_or_isNegative with h | h
  · exact h.2 v hv
  · have := he.2 _ (h.2 v hv |> (isFutureTimelike_neg_iff _).mpr)
    rw [map_neg, LinearEquiv.apply_symm_apply] at this
    have h1 := ((isFutureTimelike_neg_iff v).mp this).2
    linarith [hv.2]

/-! ### Lorentz groups -/

/-- **The Lorentz group** `O(1, n)`: the linear automorphisms of Lorentzian space preserving the
Lorentz form. -/
def lorentzGroup (n : ℕ) : Subgroup (Minkowski n ≃ₗ[ℝ] Minkowski n) where
  carrier := {e | IsLorentzMap e}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b hf hg x y
    exact (IsLorentzMap.comp hf hg) x y
  inv_mem' := fun hf => IsLorentzMap.symm hf

/-- **The positive Lorentz group** `PO(1, n)`: the linear automorphisms of Lorentzian space
preserving the Lorentz form and the future time-like cone. -/
def positiveLorentzGroup (n : ℕ) : Subgroup (Minkowski n ≃ₗ[ℝ] Minkowski n) where
  carrier := {e | IsPositiveLorentzMap e}
  one_mem' := ⟨fun _ _ => rfl, fun _ hx => hx⟩
  mul_mem' := by
    intro a b hf hg
    exact ⟨fun x y => (IsLorentzMap.comp hf.1 hg.1) x y, fun x hx => hf.2 _ (hg.2 x hx)⟩
  inv_mem' := fun hf => IsPositiveLorentzMap.symm hf

theorem mem_lorentzGroup {e : Minkowski n ≃ₗ[ℝ] Minkowski n} :
    e ∈ lorentzGroup n ↔ IsLorentzMap e := Iff.rfl

theorem mem_positiveLorentzGroup {e : Minkowski n ≃ₗ[ℝ] Minkowski n} :
    e ∈ positiveLorentzGroup n ↔ IsPositiveLorentzMap e := Iff.rfl

theorem positiveLorentzGroup_le_lorentzGroup : positiveLorentzGroup n ≤ lorentzGroup n :=
  fun _ h => h.1

/-! ### Reflections -/

/-- The **Lorentz reflection** in a non-null vector `u`: Mathlib's `Module.reflection` for the
Lorentz form, `v ↦ v - (2 ⟪v, u⟫_L / ⟪u, u⟫_L) • u` (`lorentzReflection_apply`). It fixes the
Lorentz-orthogonal complement of `u` and sends `u` to `-u`. -/
def lorentzReflection {u : Minkowski n} (hu : lorentzForm u u ≠ 0) :
    Minkowski n ≃ₗ[ℝ] Minkowski n :=
  Module.reflection (LinearMap.IsReflective.coroot_apply_self lorentzForm
    (LinearMap.IsReflective.of_dvd_two lorentzForm (isUnit_iff_ne_zero.mpr hu).dvd))

theorem lorentzReflection_apply {u : Minkowski n} (hu : lorentzForm u u ≠ 0) (v : Minkowski n) :
    lorentzReflection hu v = v - (2 * lorentzForm v u / lorentzForm u u) • u := by
  rw [lorentzReflection, Module.reflection_apply]
  congr 2
  have h := LinearMap.IsReflective.apply_self_mul_coroot_apply lorentzForm
    (LinearMap.IsReflective.of_dvd_two lorentzForm (isUnit_iff_ne_zero.mpr hu).dvd) (y := v)
  rw [eq_div_iff hu, lorentzForm_comm v u, ← h]
  ring

theorem lorentzReflection_self {u : Minkowski n} (hu : lorentzForm u u ≠ 0) :
    lorentzReflection hu u = -u :=
  Module.reflection_apply_self _

theorem lorentzReflection_of_orthogonal {u v : Minkowski n} (hu : lorentzForm u u ≠ 0)
    (hv : lorentzForm v u = 0) : lorentzReflection hu v = v := by
  rw [lorentzReflection_apply, hv, mul_zero, zero_div, zero_smul, sub_zero]

/-- The Lorentz reflection in a non-null vector is a Lorentz map. -/
theorem isLorentzMap_lorentzReflection {u : Minkowski n} (hu : lorentzForm u u ≠ 0) :
    IsLorentzMap (lorentzReflection hu) :=
  LinearMap.IsReflective.isOrthogonal_reflection lorentzForm _ ⟨fun x y => lorentzForm_comm x y⟩

theorem lorentzReflection_mem_lorentzGroup {u : Minkowski n} (hu : lorentzForm u u ≠ 0) :
    lorentzReflection hu ∈ lorentzGroup n :=
  isLorentzMap_lorentzReflection hu

/-- The Lorentz reflection in a non-null vector is an involution. -/
theorem lorentzReflection_involutive {u : Minkowski n} (hu : lorentzForm u u ≠ 0) :
    Function.Involutive (lorentzReflection hu) :=
  Module.involutive_reflection _

end MathlibExt.Hyperbolic
