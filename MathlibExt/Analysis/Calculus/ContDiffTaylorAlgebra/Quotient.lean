/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra.Remainder

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The smooth Taylor quotient

The finite Taylor polynomial defines a unital real algebra homomorphism to the polynomial
quotient by the next power of the variable ideal. Its kernel is exactly the corresponding
power of the ideal of smooth coordinate increments. The inverse quotient comparison evaluates
polynomial representatives at the coordinate increments.
-/

public section

open scoped ContDiff
open MvPolynomial

noncomputable section

namespace ContDiffTaylor

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S" => smoothFunctions E
local notation "J(" x ")" => Ideal.span (Set.range (increment x))

/-- The real polynomial algebra in `n` variables modulo the `(k+1)`st power of the variable
ideal, so monomials of total degree greater than `k` vanish. -/
abbrev TaylorQuotient (n k : ℕ) := MvPolynomial (Fin n) ℝ ⧸ idealOfVars (Fin n) ℝ ^ (k + 1)

private theorem contDiff_smooth (f : S) : ContDiff ℝ ∞ (f : E → ℝ) := by
  have h := f.property
  change ContDiff ℝ ∞ (f : E → ℝ) at h
  exact h

private theorem polynomial_add (k : ℕ) (f g : S) (x : E) :
    polynomial k (↑(f + g) : E → ℝ) x = polynomial k f x + polynomial k g x := by
  apply MvPolynomial.funext
  intro w
  let v : E := WithLp.toLp 2 w
  change eval (fun i ↦ v i) (polynomial k (↑(f + g) : E → ℝ) x) =
    eval (fun i ↦ v i) (polynomial k f x + polynomial k g x)
  rw [map_add]
  simp only [eval_polynomial, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have hf : ContDiffAt ℝ m (f : E → ℝ) x := ((contDiff_smooth f).of_le (by simp)).contDiffAt
  have hg : ContDiffAt ℝ m (g : E → ℝ) x := ((contDiff_smooth g).of_le (by simp)).contDiffAt
  change (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m ((f : E → ℝ) + (g : E → ℝ)) x (fun _ ↦ v) = _
  rw [iteratedFDeriv_add_apply hf hg, add_apply, mul_add]

/-- The unital real algebra map taking a smooth scalar function to its Taylor polynomial
through degree `k` at `x`, modulo the `(k+1)`st power of the polynomial variable ideal. -/
def taylorAlgHom (x : E) (k : ℕ) : S →ₐ[ℝ] TaylorQuotient n k where
  toFun f := Ideal.Quotient.mk _ (polynomial k f x)
  map_one' := by
    change Ideal.Quotient.mk _ (polynomial k (fun _ : E ↦ (1 : ℝ)) x) = 1
    simp
  map_mul' f g := mk_polynomial_mul ((contDiff_smooth f).of_le (by simp))
    ((contDiff_smooth g).of_le (by simp)) x
  map_zero' := by
    change Ideal.Quotient.mk _ (polynomial k (fun _ : E ↦ (0 : ℝ)) x) = 0
    simp
  map_add' f g := by
    change Ideal.Quotient.mk _ (polynomial k (↑(f + g) : E → ℝ) x) = _
    rw [polynomial_add k f g x, map_add]
  commutes' c := by
    change Ideal.Quotient.mk _ (polynomial k (fun _ : E ↦ c) x) = _
    rw [polynomial_const]
    rfl

/-- The Taylor algebra map on a smooth function is the class of its finite Taylor polynomial. -/
theorem taylorAlgHom_apply (x : E) (k : ℕ) (f : S) :
    taylorAlgHom x k f = Ideal.Quotient.mk _ (polynomial k f x) := by rfl

private theorem fderiv_increment (x : E) (i : Fin n) :
    fderiv ℝ (increment x i : E → ℝ) = fun _ ↦ (EuclideanSpace.proj i : E →L[ℝ] ℝ) := by
  let p : E →L[ℝ] ℝ := EuclideanSpace.proj i
  funext y
  change fderiv ℝ (fun z : E ↦ p z - p x) y = p
  rw [fderiv_sub_const, p.fderiv]

private theorem iteratedFDeriv_increment (x v : E) (i : Fin n) (m : ℕ) :
    iteratedFDeriv ℝ m (increment x i : E → ℝ) x (fun _ ↦ v) =
      if m = 1 then v i else 0 := by
  rcases m with _ | _ | m
  · simp [increment]
  · rw [iteratedFDeriv_one_apply, fderiv_increment]
    rfl
  · rw [iteratedFDeriv_succ_apply_right, fderiv_increment,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
    simp

private theorem polynomial_increment (x : E) (i : Fin n) (k : ℕ) :
    polynomial k (increment x i) x = if k = 0 then 0 else X i := by
  apply MvPolynomial.funext
  intro w
  let v : E := WithLp.toLp 2 w
  change eval (fun j ↦ v j) (polynomial k (increment x i) x) =
    eval (fun j ↦ v j) (if k = 0 then 0 else X i)
  rw [eval_polynomial]
  simp_rw [iteratedFDeriv_increment]
  by_cases hk : k = 0
  · subst k
    simp
  · have h : 1 ∈ Finset.range (k + 1) := by simp; omega
    rw [Finset.sum_eq_single_of_mem 1 h]
    · simp [hk]
    · intro m _ hm
      simp [hm]

/-- The Taylor algebra map sends each smooth coordinate increment to the class of the
corresponding polynomial variable, including at order zero when that class vanishes. -/
@[simp] theorem taylorAlgHom_increment (x : E) (k : ℕ) (i : Fin n) :
    taylorAlgHom x k (increment x i) = Ideal.Quotient.mk _ (X i) := by
  cases k with
  | zero =>
    have hmem : X i ∈ idealOfVars (Fin n) ℝ ^ (0 + 1) := by
      rw [zero_add, pow_one]
      exact Ideal.mem_span_range_self
    rw [taylorAlgHom_apply, polynomial_increment, ite_eq_left rfl, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr hmem).symm
  | succ k => rw [taylorAlgHom_apply, polynomial_increment, ite_eq_right (Nat.succ_ne_zero k)]

/-- Evaluating a polynomial on the smooth coordinate increments and then taking its Taylor
class gives precisely the class of the original polynomial. -/
theorem taylorAlgHom_comp_aeval (x : E) (k : ℕ) :
    (taylorAlgHom x k).comp (aeval (increment x)) =
      Ideal.Quotient.mkₐ ℝ (idealOfVars (Fin n) ℝ ^ (k + 1)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp

private theorem map_idealOfVars_pow (x : E) (k : ℕ) :
    (idealOfVars (Fin n) ℝ ^ (k + 1)).map (aeval (increment x)).toRingHom = J(x) ^ (k + 1) := by
  have heq : (aeval (increment x)).toRingHom '' Set.range (X (R := ℝ)) =
      Set.range (increment x) := by
    ext a
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (aeval_X _ _).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨X i, ⟨i, rfl⟩, aeval_X _ _⟩
  rw [Ideal.map_pow, idealOfVars, Ideal.map_span, heq]

private theorem remainder_mem_span_pow (k : ℕ) (f : S) (x : E) :
    f - aeval (increment x) (polynomial k f x) ∈ J(x) ^ (k + 1) := by
  have hf := contDiff_smooth f
  have hq : ContDiff ℝ ((↑(⊤ : ℕ∞) : WithTop ℕ∞) + (↑(k + 1 : ℕ) : WithTop ℕ∞))
      (f : E → ℝ) := by
    simpa only [← WithTop.coe_natCast, ← WithTop.coe_add, top_add] using hf
  let g (u : Fin (k + 1) → Fin n) : S := ⟨remainderCoeff k f x u, by
    change ContDiff ℝ ∞ (remainderCoeff k f x u)
    exact contDiff_remainderCoeff hq x u⟩
  have h : f - aeval (increment x) (polynomial k f x) =
      ∑ u : Fin (k + 1) → Fin n, g u * ∏ j, increment x (u j) := by
    apply Subtype.ext
    funext y
    let ev := (Pi.evalAlgHom ℝ (fun _ : E ↦ ℝ) y).comp (smoothFunctions E).val
    change ev (f - aeval (increment x) (polynomial k f x)) =
      ev (∑ u : Fin (k + 1) → Fin n, g u * ∏ j, increment x (u j))
    simp only [map_sub, comp_aeval_apply, map_sum, map_mul, map_prod, aeval_eq_eval]
    change (f : E → ℝ) y - eval (fun i ↦ (y - x) i) (polynomial k f x) =
      ∑ u : Fin (k + 1) → Fin n, remainderCoeff k f x u y * ∏ j, (y - x) (u j)
    exact sub_eval_polynomial_eq_sum (k := k) (hf.of_le (by simp)) x y
  rw [h]
  apply Ideal.sum_mem
  intro u _
  apply Ideal.mul_mem_left
  have hp := Ideal.prod_mem_prod (s := (Finset.univ : Finset (Fin (k + 1))))
    (I := fun _ ↦ J(x)) (x := fun j ↦ increment x (u j))
    (by intro j _; exact Ideal.mem_span_range_self)
  simpa using hp

private theorem span_pow_le_ker_of_comp (x : E) (k : ℕ)
    (f : S →ₐ[ℝ] TaylorQuotient n k)
    (h : f.comp (aeval (increment x)) = Ideal.Quotient.mkₐ ℝ (idealOfVars (Fin n) ℝ ^ (k + 1))) :
    J(x) ^ (k + 1) ≤ RingHom.ker f.toRingHom := by
  have hmap : (idealOfVars (Fin n) ℝ ^ (k + 1)).map (f.comp (aeval (increment x))).toRingHom =
      ⊥ := by
    rw [h]
    exact (Ideal.map_eq_bot_iff_le_ker _).mpr (by simp)
  apply (Ideal.map_eq_bot_iff_le_ker f.toRingHom).mp
  rw [← map_idealOfVars_pow, Ideal.map_map]
  exact hmap

/-- The kernel of the order-`k` Taylor algebra map at `x` is exactly the `(k+1)`st power
of the ideal generated by the smooth coordinate increments at `x`. -/
theorem ker_taylorAlgHom (x : E) (k : ℕ) :
    RingHom.ker (taylorAlgHom x k) = J(x) ^ (k + 1) := by
  apply le_antisymm
  · intro f hf
    have hzero : Ideal.Quotient.mk (idealOfVars (Fin n) ℝ ^ (k + 1)) (polynomial k f x) = 0 := by
      rw [← taylorAlgHom_apply]
      exact hf
    have hpoly : aeval (increment x) (polynomial k f x) ∈ J(x) ^ (k + 1) := by
      rw [← map_idealOfVars_pow]
      exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
    simpa only [sub_add_cancel] using Ideal.add_mem _ (remainder_mem_span_pow k f x) hpoly
  · exact span_pow_le_ker_of_comp x k _ (taylorAlgHom_comp_aeval x k)

/-- Every class of a polynomial modulo the next power of the variable ideal is the Taylor
class of a globally smooth function, namely the polynomial in the smooth increments. -/
theorem taylorAlgHom_surjective (x : E) (k : ℕ) : Function.Surjective (taylorAlgHom x k) := by
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨aeval (increment x) p, AlgHom.congr_fun (taylorAlgHom_comp_aeval x k) p⟩

/-- Quotienting smooth real functions by the `(k+1)`st power of the coordinate ideal at `x`
gives the truncated polynomial quotient via the degree-`k` Taylor map. -/
def smoothQuotientAlgEquiv (x : E) (k : ℕ) : (S ⧸ J(x) ^ (k + 1)) ≃ₐ[ℝ] TaylorQuotient n k :=
  (Ideal.quotientEquivAlgOfEq ℝ (ker_taylorAlgHom x k).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (taylorAlgHom_surjective x k))

/-- The smooth quotient isomorphism on the class of `f` gives its Taylor class. -/
@[simp] theorem smoothQuotientAlgEquiv_mk (x : E) (k : ℕ) (f : S) :
    smoothQuotientAlgEquiv x k (Ideal.Quotient.mk _ f) = taylorAlgHom x k f := by
  rw [smoothQuotientAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- The inverse quotient isomorphism evaluates a polynomial representative at the smooth
coordinate increments at `x` and takes the resulting smooth quotient class. -/
@[simp] theorem smoothQuotientAlgEquiv_symm_mk (x : E) (k : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    (smoothQuotientAlgEquiv x k).symm (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (aeval (increment x) p) := by
  apply (smoothQuotientAlgEquiv x k).injective
  rw [AlgEquiv.apply_symm_apply, smoothQuotientAlgEquiv_mk]
  exact (AlgHom.congr_fun (taylorAlgHom_comp_aeval x k) p).symm

section Target

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- A real algebra homomorphism killing the `(k+1)`st power of the smooth coordinate ideal
computes the image of every smooth function by its order-`k` Taylor polynomial evaluated on
the images of the coordinate increments. -/
theorem apply_eq_aeval_polynomial (x : E) (k : ℕ) (φ : S →ₐ[ℝ] A)
    (hφ : J(x) ^ (k + 1) ≤ RingHom.ker φ.toRingHom) (f : S) :
    φ f = aeval (fun i ↦ φ (increment x i)) (polynomial k f x) := by
  have h : φ (f - aeval (increment x) (polynomial k f x)) = 0 :=
    hφ (remainder_mem_span_pow k f x)
  rwa [map_sub, sub_eq_zero, comp_aeval_apply] at h

/-- Two real algebra homomorphisms killing the same `(k+1)`st power of the smooth coordinate
ideal agree if they agree on each coordinate increment at the base point. -/
theorem algHom_ext_of_le_ker (x : E) (k : ℕ) {φ ψ : S →ₐ[ℝ] A}
    (hφ : J(x) ^ (k + 1) ≤ RingHom.ker φ.toRingHom)
    (hψ : J(x) ^ (k + 1) ≤ RingHom.ker ψ.toRingHom)
    (h : ∀ i, φ (increment x i) = ψ (increment x i)) : φ = ψ := by
  apply AlgHom.ext
  intro f
  rw [apply_eq_aeval_polynomial x k φ hφ, apply_eq_aeval_polynomial x k ψ hψ, funext h]

end Target

/-- The order-`k` Taylor map agrees with the order-`l` Taylor map followed by the canonical
polynomial quotient factor whenever `k ≤ l`. -/
theorem factor_comp_taylorAlgHom (x : E) {k l : ℕ} (h : k ≤ l) :
    (Ideal.Quotient.factorₐ ℝ (Ideal.pow_le_pow_right (Nat.succ_le_succ h))).comp
      (taylorAlgHom x l) = taylorAlgHom x k := by
  let φ : S →ₐ[ℝ] TaylorQuotient n k :=
    (Ideal.Quotient.factorₐ ℝ (Ideal.pow_le_pow_right (Nat.succ_le_succ h))).comp (taylorAlgHom x l)
  have hφ : φ.comp (aeval (increment x)) =
      Ideal.Quotient.mkₐ ℝ (idealOfVars (Fin n) ℝ ^ (k + 1)) := by
    dsimp only [φ]
    rw [AlgHom.comp_assoc, taylorAlgHom_comp_aeval, Ideal.Quotient.factorₐ_comp_mk]
  apply algHom_ext_of_le_ker x k (span_pow_le_ker_of_comp x k φ hφ)
    (le_of_eq (ker_taylorAlgHom x k).symm)
  intro i
  rw [taylorAlgHom_increment]
  simpa only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk] using
    AlgHom.congr_fun hφ (X i)

end ContDiffTaylor
