/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Cotangent

/-!
# A plane curve singular at a point lies in the square of its ideal

Let `R` be a commutative ring, `f ∈ R[x, y]` (as `MvPolynomial (Fin 2) R`) and `p = (a, b) ∈ R²`.
If `f`, `∂f/∂x` and `∂f/∂y` all vanish at `p`, then `f` lies in `𝔪_p²`, where
`𝔪_p = (x - a, y - b)` (`MvPolynomial.mem_span_X_sub_C_sq_of_eval_eq_zero_of_eval_pderiv_eq_zero`).

The proof compares two derivations `R[x, y] → 𝔪_p / 𝔪_p²`: `h ↦ [h - h(p)]` and
`h ↦ ∂h/∂x · [x - a] + ∂h/∂y · [y - b]`. They agree on `x` and `y`, hence everywhere.
-/

@[expose] public section

namespace MvPolynomial

variable {R : Type*} [CommRing R]

-- `h - h(p)` lies in the ideal `(X i - p i)ᵢ` of the point `p`.
theorem sub_C_eval_mem_span_X_sub_C {σ : Type*} (p : σ → R) (h : MvPolynomial σ R) :
    h - C (eval p h) ∈ Ideal.span (Set.range fun i => X i - C (p i)) := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add g h hg hh => rw [map_add, map_add, add_sub_add_comm]; exact add_mem hg hh
  | mul_X g i hg =>
    have : g * X i - C (eval p (g * X i)) =
        (g - C (eval p g)) * X i + C (eval p g) * (X i - C (p i)) := by
      simp only [eval_X, map_mul]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hg)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

/-- **A plane curve singular at a point lies in the square of the ideal of the point.** Let `R`
be a commutative ring, `f ∈ R[x, y]` with `x = X 0` and `y = X 1`, and `p = (a, b) ∈ R²`. If
`f(p) = 0`, `∂f/∂x (p) = 0` and `∂f/∂y (p) = 0`, then `f ∈ (x - a, y - b)²`.

This is the case of the first-order Taylor expansion of `f` at `p` in which `f(p)` and both first
partial derivatives vanish. It is used for the Jacobian criterion for a plane curve at a rational
point. -/
theorem mem_span_X_sub_C_sq_of_eval_eq_zero_of_eval_pderiv_eq_zero (f : MvPolynomial (Fin 2) R)
    (p : Fin 2 → R) (h0 : eval p f = 0) (h1 : ∀ i, eval p (pderiv i f) = 0) :
    f ∈ Ideal.span (Set.range fun i => X i - C (p i)) ^ 2 := by
  set I := Ideal.span (Set.range fun i : Fin 2 => X i - C (p i))
  have hmem := sub_C_eval_mem_span_X_sub_C p
  -- the derivation `h ↦ [h - h(p)]`
  let L : MvPolynomial (Fin 2) R →ₗ[R] I.Cotangent :=
    (I.toCotangent.restrictScalars R).comp
      { toFun := fun h => ⟨h - C (eval p h), hmem h⟩
        map_add' := fun g h => Subtype.ext (by simp only [map_add, Submodule.coe_add]; ring)
        map_smul' := fun r h => Subtype.ext (by
          rw [RingHom.id_apply, Submodule.coe_smul_of_tower]
          simp only [smul_eq_C_mul, eval_C, map_mul]
          ring) }
  have hL : ∀ h, L h = I.toCotangent ⟨h - C (eval p h), hmem h⟩ := fun h => rfl
  let D₁ : Derivation R (MvPolynomial (Fin 2) R) I.Cotangent := Derivation.mk' L fun g h => by
    rw [hL, hL, hL, ← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq]
    have : g * h - C (eval p (g * h)) - (g • (h - C (eval p h)) + h • (g - C (eval p g))) =
        -((g - C (eval p g)) * (h - C (eval p h))) := by
      simp only [map_mul, smul_eq_mul]; ring
    simp only [Submodule.coe_add, SetLike.val_smul]
    rw [this, neg_mem_iff, pow_two]
    exact Ideal.mul_mem_mul (hmem g) (hmem h)
  -- the derivation `h ↦ ∂h/∂x · [x - a] + ∂h/∂y · [y - b]`
  have ht : ∀ i, X i - C (p i) ∈ I := fun i => Ideal.subset_span ⟨i, rfl⟩
  let t : Fin 2 → I.Cotangent := fun i => I.toCotangent ⟨X i - C (p i), ht i⟩
  let D₂ : Derivation R (MvPolynomial (Fin 2) R) I.Cotangent :=
    (LinearMap.toSpanSingleton (MvPolynomial (Fin 2) R) _ (t 0)).compDer
        (pderiv (R := R) (0 : Fin 2)) +
      (LinearMap.toSpanSingleton (MvPolynomial (Fin 2) R) _ (t 1)).compDer
        (pderiv (R := R) (1 : Fin 2))
  have hD : D₁ = D₂ := by
    refine derivation_ext fun j => ?_
    change L (X j) = pderiv (R := R) 0 (X j) • t 0 + pderiv (R := R) 1 (X j) • t 1
    rw [hL]
    fin_cases j <;> simp [t, pderiv_X]
  -- evaluate both at `f`
  have hz : ∀ i, pderiv i f • t i = 0 := fun i => by
    have hi : pderiv i f ∈ I := by simpa [h1 i] using hmem (pderiv i f)
    rw [← map_smul, Ideal.toCotangent_eq_zero]
    simp only [SetLike.val_smul, smul_eq_mul, pow_two]
    exact Ideal.mul_mem_mul hi (ht i)
  have h2 : D₁ f = 0 := by
    rw [hD]
    change pderiv 0 f • t 0 + pderiv 1 f • t 1 = 0
    rw [hz, hz, add_zero]
  change L f = 0 at h2
  rw [hL, Ideal.toCotangent_eq_zero] at h2
  simpa [h0] using h2

end MvPolynomial
