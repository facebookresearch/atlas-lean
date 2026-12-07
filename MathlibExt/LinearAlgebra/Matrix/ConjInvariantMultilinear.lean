/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Conjugation-invariant multilinear maps on matrices

Let `P` be a `ℂ`-multilinear map of `k` complex `n × n` matrices, with values in a complex normed
space `F`. We prove that `P` is invariant under simultaneous conjugation by `GL(n, ℂ)`,
`P (C A₁ C⁻¹, …, C Aₖ C⁻¹) = P (A₁, …, Aₖ)`, if and only if it is infinitesimally invariant:
`∑ⱼ P (A₁, …, [A, Aⱼ], …, Aₖ) = 0` for every matrix `A`, with `[A, B] = A B - B A`
(`MultilinearMap.conj_invariant_iff_sum_update_commutator_eq_zero`). In other words,
invariance under the group `GL(n, ℂ)` is equivalent to invariance under its Lie algebra
`𝔤𝔩(n, ℂ)`, acting by derivations. This is the criterion used for invariant polynomials in
Chern–Weil theory, applied to the polarisation of an invariant polynomial.

* `MultilinearMap.sum_update_commutator_eq_zero_of_conj_invariant`: group invariance implies
  infinitesimal invariance, by differentiating along conjugations by `1 + s E` (`E` an
  off-diagonal matrix unit) and by `exp (s E)` (`E` a diagonal matrix unit), which span all
  matrices.
* `MultilinearMap.conj_invariant_of_sum_update_commutator_eq_zero`: conversely, infinitesimal
  invariance gives invariance under conjugation by every matrix of nonzero determinant. The
  derivative of `s ↦ P (g s A g s⁻¹)` vanishes along the same two kinds of curves, so `P` is
  invariant under transvections and invertible diagonal matrices (using `Complex.exp_log`), and
  these generate (Mathlib's `Matrix.diagonal_transvection_induction_of_det_ne_zero`).

Symmetry of `P` is not needed for either direction.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005),
  Exercise 4.4.8.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Function Finset

noncomputable section

namespace MultilinearMap

variable {k : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

namespace ConjInvariant

omit [DecidableEq n] in
/-- A multilinear map on matrices is bounded, through the expansion in matrix units. -/
private theorem exists_bound (P : (Fin k → Matrix n n ℂ) →ₘₗ[ℂ] F) :
    ∃ C, ∀ v : Fin k → Matrix n n ℂ, ‖P v‖ ≤ C * ∏ i, ‖v i‖ := by
  classical
  refine ⟨∑ r : Fin k → n × n, ‖P fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ)‖, fun v => ?_⟩
  have hv : v = fun i => ∑ pq : n × n, v i pq.1 pq.2 • Matrix.single pq.1 pq.2 (1 : ℂ) := by
    funext i
    conv_lhs => rw [Matrix.matrix_eq_sum_single (v i)]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  calc ‖P v‖ = ‖∑ r : Fin k → n × n,
        (∏ i, v i (r i).1 (r i).2) • P fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ)‖ := by
        conv_lhs => rw [hv, P.map_sum]
        simp only [P.map_smul_univ, RingHom.id_apply]
    _ ≤ ∑ r : Fin k → n × n, (∏ i, ‖v i‖) * ‖P fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ)‖ :=
        (norm_sum_le _ _).trans <| sum_le_sum fun r _ => by
          rw [norm_smul, norm_prod]
          gcongr with i
          exact Matrix.norm_apply_le_norm _
    _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype n] [DecidableEq n] in
/-- The derivative of `s ↦ P (w s)` along a differentiable curve of tuples. -/
private theorem hasDerivAt_comp [Finite n] (P : (Fin k → Matrix n n ℂ) →ₘₗ[ℂ] F)
    {w : ℂ → Fin k → Matrix n n ℂ} {w' : Fin k → Matrix n n ℂ} {t : ℂ}
    (hw : ∀ i, HasDerivAt (fun s => w s i) (w' i) t) :
    HasDerivAt (fun s => P (w s)) (∑ j, P (update (w t) j (w' j))) t := by
  have := Fintype.ofFinite n
  set Pc := P.mkContinuous (exists_bound P).choose (exists_bound P).choose_spec
  have h := (Pc.hasFDerivAt (w t)).comp_hasDerivAt t (hasDerivAt_pi.2 hw)
  refine h.congr_deriv ?_
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  rfl

/-- Conjugation by `1 + s E` for `E * E = 0` is differentiable, with derivative `[E, ·]` of the
conjugated matrix. -/
private theorem hasDerivAt_conj_one_add {E : Matrix n n ℂ} (hE : E * E = 0) (X : Matrix n n ℂ)
    (t : ℂ) :
    HasDerivAt (fun s : ℂ => (1 + s • E) * X * (1 - s • E))
      (E * ((1 + t • E) * X * (1 - t • E)) - (1 + t • E) * X * (1 - t • E) * E) t := by
  have hexp : ∀ s : ℂ, (1 + s • E) * X * (1 - s • E) =
      X + s • (E * X - X * E) - (s ^ 2) • (E * X * E) := by
    intro s
    simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    module
  rw [show (fun s : ℂ => (1 + s • E) * X * (1 - s • E)) = fun s : ℂ =>
      X + s • (E * X - X * E) - (s ^ 2) • (E * X * E) from funext hexp]
  have h := ((hasDerivAt_id t).smul_const (E * X - X * E)).const_add X |>.sub
    ((hasDerivAt_pow 2 t).smul_const (E * X * E))
  have hE' : ∀ Y : Matrix n n ℂ, Y * E * E = 0 := fun Y => by
    rw [Matrix.mul_assoc, hE, Matrix.mul_zero]
  refine h.congr_deriv ?_
  rw [hexp t]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← Matrix.mul_assoc, hE, hE', Matrix.zero_mul, smul_zero, sub_zero]
  norm_num
  module

/-- Conjugation by `diagonal (exp (s a))` is differentiable, with derivative `[diagonal a, ·]` of
the conjugated matrix. -/
private theorem hasDerivAt_conj_diagonal_exp (a : n → ℂ) (X : Matrix n n ℂ) (t : ℂ) :
    HasDerivAt (fun s : ℂ => Matrix.diagonal (fun p => Complex.exp (s * a p)) * X *
        Matrix.diagonal (fun p => Complex.exp (-(s * a p))))
      (Matrix.diagonal a * (Matrix.diagonal (fun p => Complex.exp (t * a p)) * X *
          Matrix.diagonal (fun p => Complex.exp (-(t * a p)))) -
        Matrix.diagonal (fun p => Complex.exp (t * a p)) * X *
          Matrix.diagonal (fun p => Complex.exp (-(t * a p))) * Matrix.diagonal a) t := by
  refine hasDerivAt_pi.2 fun p => hasDerivAt_pi.2 fun q => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply]
  have h1 : HasDerivAt (fun s : ℂ => Complex.exp (s * a p)) (Complex.exp (t * a p) * a p) t := by
    simpa using ((hasDerivAt_id t).mul_const (a p)).cexp
  have h2 : HasDerivAt (fun s : ℂ => Complex.exp (-(s * a q)))
      (Complex.exp (-(t * a q)) * -a q) t := by
    simpa using ((hasDerivAt_id t).mul_const (a q)).neg.cexp
  convert (h1.mul_const (X p q)).mul h2 using 1
  ring

omit [DecidableEq n] in
/-- If `P` is infinitesimally invariant in the direction `A` and the curve `w` moves by `[A, ·]`,
then `P ∘ w` is constant. -/
private theorem apply_eq_of_hasDerivAt
    (P : (Fin k → Matrix n n ℂ) →ₘₗ[ℂ] F) {A : Matrix n n ℂ}
    (hA : ∀ v : Fin k → Matrix n n ℂ, ∑ j, P (update v j (A * v j - v j * A)) = 0)
    {w : ℂ → Fin k → Matrix n n ℂ}
    (hw : ∀ t i, HasDerivAt (fun s => w s i) (A * w t i - w t i * A) t) (s t : ℂ) :
    P (w s) = P (w t) := by
  have hd : ∀ t, HasDerivAt (fun s => P (w s)) 0 t := fun t => by
    simpa only [hA] using hasDerivAt_comp P (hw t)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

omit [DecidableEq n] in
/-- If `P ∘ w` is constant and `w` moves by `[A, ·]` at `0`, then `P` is infinitesimally
invariant in the direction `A` at `w 0`. -/
private theorem sum_eq_zero_of_apply_eq
    (P : (Fin k → Matrix n n ℂ) →ₘₗ[ℂ] F) {A : Matrix n n ℂ}
    {w : ℂ → Fin k → Matrix n n ℂ}
    (hw : ∀ i, HasDerivAt (fun s => w s i) (A * w 0 i - w 0 i * A) 0)
    (hc : ∀ s, P (w s) = P (w 0)) :
    ∑ j, P (update (w 0) j (A * w 0 j - w 0 j * A)) = 0 := by
  have h := hasDerivAt_comp P hw
  rw [show (fun s => P (w s)) = fun _ => P (w 0) from funext hc] at h
  exact h.unique (hasDerivAt_const 0 _)

/-- The infinitesimal action `A ↦ ∑ⱼ P (v₁, …, [A, vⱼ], …, vₖ)` is linear in `A`. -/
private def infinitesimal (P : (Fin k → Matrix n n ℂ) →ₘₗ[ℂ] F)
    (v : Fin k → Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] F where
  toFun A := ∑ j, P (update v j (A * v j - v j * A))
  map_add' A B := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show (A + B) * v j - v j * (A + B) = (A * v j - v j * A) + (B * v j - v j * B) by
      rw [Matrix.add_mul, Matrix.mul_add]; abel, P.map_update_add]
  map_smul' c A := by
    rw [smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show (c • A) * v j - v j * (c • A) = c • (A * v j - v j * A) by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub], P.map_update_smul, RingHom.id_apply]

end ConjInvariant

open ConjInvariant

/-- **Group invariance implies infinitesimal invariance.** If a multilinear map `P` of `k`
complex matrices is invariant under simultaneous conjugation by `GL(n, ℂ)`, then
`∑ⱼ P (v₁, …, [A, vⱼ], …, vₖ) = 0` for every matrix `A`, where `[A, B] = A * B - B * A`. -/
theorem sum_update_commutator_eq_zero_of_conj_invariant
    (P : (Fin k → Matrix n n ℂ) →ₘₗ[ℂ] F)
    (hP : ∀ (C : Matrix.GeneralLinearGroup n ℂ) (v : Fin k → Matrix n n ℂ),
      P (fun i => (C : Matrix n n ℂ) * v i * ((C⁻¹ : Matrix.GeneralLinearGroup n ℂ) :
        Matrix n n ℂ)) = P v)
    (A : Matrix n n ℂ) (v : Fin k → Matrix n n ℂ) :
    ∑ j, P (update v j (A * v j - v j * A)) = 0 := by
  classical
  -- It suffices to treat the matrix units, which span all matrices.
  have hunit : ∀ p q, infinitesimal P v (Matrix.single p q 1) = 0 := by
    intro p q
    by_cases hpq : p = q
    · -- Diagonal unit: conjugate by `diagonal (exp (s a))` with `a = Pi.single p 1`.
      subst hpq
      set a : n → ℂ := Pi.single p 1
      have ha : Matrix.diagonal a = Matrix.single p p 1 := by
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.single_apply, a, Pi.single_apply]
        by_cases h1 : i = j <;> by_cases h2 : p = i <;> simp_all [eq_comm]
      let D : ℂ → Matrix.GeneralLinearGroup n ℂ := fun s =>
        ⟨Matrix.diagonal (fun p => Complex.exp (s * a p)),
          Matrix.diagonal (fun p => Complex.exp (-(s * a p))),
          by simp [Matrix.diagonal_mul_diagonal, ← Complex.exp_add],
          by simp [Matrix.diagonal_mul_diagonal, ← Complex.exp_add]⟩
      set w : ℂ → Fin k → Matrix n n ℂ := fun s i =>
        Matrix.diagonal (fun p => Complex.exp (s * a p)) * v i *
          Matrix.diagonal (fun p => Complex.exp (-(s * a p)))
      have hw0 : w 0 = v := by
        funext i
        simp [w]
      have hc : ∀ s, P (w s) = P (w 0) := fun s => by
        rw [hw0]
        exact hP (D s) v
      have h := sum_eq_zero_of_apply_eq P (A := Matrix.diagonal a) (w := w)
        (fun i => hasDerivAt_conj_diagonal_exp a (v i) 0) hc
      rw [hw0, ha] at h
      exact h
    · -- Off-diagonal unit: conjugate by `1 + s E` with `E = single p q 1`, `E * E = 0`.
      set E : Matrix n n ℂ := Matrix.single p q 1
      have hE : E * E = 0 := Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hpq) _
      have hinv : ∀ s : ℂ, (1 + s • E) * (1 - s • E) = 1 := fun s => by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hE, smul_zero]
        abel
      have hinv' : ∀ s : ℂ, (1 - s • E) * (1 + s • E) = 1 := fun s => by
        rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hE, smul_zero]
        abel
      let T : ℂ → Matrix.GeneralLinearGroup n ℂ := fun s =>
        ⟨1 + s • E, 1 - s • E, hinv s, hinv' s⟩
      set w : ℂ → Fin k → Matrix n n ℂ := fun s i => (1 + s • E) * v i * (1 - s • E)
      have hw0 : w 0 = v := by
        funext i
        simp [w]
      have hc : ∀ s, P (w s) = P (w 0) := fun s => by
        rw [hw0]
        exact hP (T s) v
      have h := sum_eq_zero_of_apply_eq P (A := E) (w := w)
        (fun i => hasDerivAt_conj_one_add hE (v i) 0) hc
      rw [hw0] at h
      exact h
  change infinitesimal P v A = 0
  rw [Matrix.matrix_eq_sum_single A, _root_.map_sum]
  refine sum_eq_zero fun p _ => ?_
  rw [_root_.map_sum]
  refine sum_eq_zero fun q _ => ?_
  rw [show Matrix.single p q (A p q) = A p q • Matrix.single p q (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, hunit, smul_zero]

/-- **Infinitesimal invariance implies group invariance.** If a multilinear map `P` of `k`
complex matrices satisfies `∑ⱼ P (v₁, …, [A, vⱼ], …, vₖ) = 0` for every matrix `A`, then it is
invariant under simultaneous conjugation by every matrix `M` with `det M ≠ 0`. -/
theorem conj_invariant_of_sum_update_commutator_eq_zero
    (P : (Fin k → Matrix n n ℂ) →ₘₗ[ℂ] F)
    (hP : ∀ (A : Matrix n n ℂ) (v : Fin k → Matrix n n ℂ),
      ∑ j, P (update v j (A * v j - v j * A)) = 0)
    {M : Matrix n n ℂ} (hM : M.det ≠ 0) (v : Fin k → Matrix n n ℂ) :
    P (fun i => M * v i * M⁻¹) = P v := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∀ v : Fin k → Matrix n n ℂ, P (fun i => M * v i * M⁻¹) = P v) M hM ?_ ?_ ?_ v
  · -- Invertible diagonal matrices: `diagonal d = diagonal (exp (log d))`.
    intro d hd v
    rw [Matrix.det_diagonal, prod_ne_zero_iff] at hd
    set a : n → ℂ := fun p => Complex.log (d p)
    have hda : ∀ p, Complex.exp (1 * a p) = d p := fun p => by
      rw [one_mul, Complex.exp_log (hd p (mem_univ p))]
    have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun p => Complex.exp (-(1 * a p))) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with p
      rw [← hda p, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    set w : ℂ → Fin k → Matrix n n ℂ := fun s i =>
      Matrix.diagonal (fun p => Complex.exp (s * a p)) * v i *
        Matrix.diagonal (fun p => Complex.exp (-(s * a p)))
    have h := apply_eq_of_hasDerivAt P (hP (Matrix.diagonal a))
      (w := w) (fun t i => hasDerivAt_conj_diagonal_exp a (v i) t) 1 0
    have hw1 : w 1 = fun i => Matrix.diagonal d * v i * (Matrix.diagonal d)⁻¹ := by
      funext i
      simp only [w, hinv]
      congr 3
      exact funext hda
    have hw0 : w 0 = v := by
      funext i
      simp [w]
    rw [← hw1, h, hw0]
  · -- Transvections `1 + E` with `E * E = 0`.
    intro t v
    set E : Matrix n n ℂ := Matrix.single t.i t.j t.c
    have hE : E * E = 0 := Matrix.single_mul_single_of_ne _ _ _ _ t.hij.symm _
    have htE : t.toMatrix = 1 + (1 : ℂ) • E := by
      rw [one_smul]
      rfl
    have hinv : t.toMatrix⁻¹ = 1 - (1 : ℂ) • E := by
      refine Matrix.inv_eq_right_inv ?_
      rw [htE, one_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, Matrix.one_mul, hE]
      abel
    set w : ℂ → Fin k → Matrix n n ℂ := fun s i => (1 + s • E) * v i * (1 - s • E)
    have h := apply_eq_of_hasDerivAt P (hP E) (w := w)
      (fun s i => hasDerivAt_conj_one_add hE (v i) s) 1 0
    have hw0 : w 0 = v := by
      funext i
      simp [w]
    have hw1 : w 1 = fun i => t.toMatrix * v i * t.toMatrix⁻¹ := by
      funext i
      simp only [w]
      rw [hinv, htE]
    rw [← hw1, h, hw0]
  · -- Products.
    intro A B _ _ hA hB v
    rw [Matrix.mul_inv_rev]
    have := hA fun i => B * v i * B⁻¹
    simp only [← Matrix.mul_assoc] at this
    rw [← hB v, ← this]
    simp only [Matrix.mul_assoc]

/-- **Group invariance and Lie algebra invariance.** A multilinear map `P` of `k` complex
`n × n` matrices is invariant under simultaneous conjugation by `GL(n, ℂ)` if and only if
`∑ⱼ P (v₁, …, [A, vⱼ], …, vₖ) = 0` for every matrix `A` and every `v`, where
`[A, B] = A * B - B * A`. -/
theorem conj_invariant_iff_sum_update_commutator_eq_zero
    (P : (Fin k → Matrix n n ℂ) →ₘₗ[ℂ] F) :
    (∀ (C : Matrix.GeneralLinearGroup n ℂ) (v : Fin k → Matrix n n ℂ),
      P (fun i => (C : Matrix n n ℂ) * v i * ((C⁻¹ : Matrix.GeneralLinearGroup n ℂ) :
        Matrix n n ℂ)) = P v) ↔
      ∀ (A : Matrix n n ℂ) (v : Fin k → Matrix n n ℂ),
        ∑ j, P (update v j (A * v j - v j * A)) = 0 := by
  refine ⟨sum_update_commutator_eq_zero_of_conj_invariant P, fun hP C v => ?_⟩
  rw [Matrix.coe_units_inv]
  exact conj_invariant_of_sum_update_commutator_eq_zero P hP
    ((Matrix.isUnit_iff_isUnit_det _).mp C.isUnit).ne_zero v

end MultilinearMap
