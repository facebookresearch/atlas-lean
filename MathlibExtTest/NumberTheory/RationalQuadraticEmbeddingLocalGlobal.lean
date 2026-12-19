/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalQuadraticEmbeddingLocalGlobal
import Mathlib.NumberTheory.Real.Irrational

#print axioms MathlibExt.NumberTheory.rational_quadratic_embedding_local_global

open MathlibExt.NumberTheory

/-- A proper embedding: the coordinate inclusion of `⟨1, 1⟩` into `⟨1, 1, 1⟩` preserves all
pairings, including off-diagonal ones, so the criterion yields local embeddings everywhere. -/
example : ∀ (p : ℕ) [Fact p.Prime], ∃ f : (Fin 2 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 3 → ℚ_[p]),
    Function.Injective f ∧ ∀ x y, ∑ i, ((![1, 1, 1] : Fin 3 → ℚ) i : ℚ_[p]) * f x i * f y i =
      ∑ j, ((![1, 1] : Fin 2 → ℚ) j : ℚ_[p]) * x j * y j := by
  have h := rational_quadratic_embedding_local_global (![1, 1] : Fin 2 → ℚ) ![1, 1, 1]
    (by decide) (by decide)
  refine (h.mp ?_).2
  let f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun x => ![x 0, x 1, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  refine ⟨f, fun x y hxy => ?_, fun x y => ?_⟩
  · have h0 := congrFun hxy 0; have h1 := congrFun hxy 1
    ext i; fin_cases i <;> simpa [f] using ‹_›
  · simp [f, Fin.sum_univ_succ]

/-- An empty source: the zero-dimensional form embeds everywhere locally, hence over `ℚ`. -/
example : ∃ f : (Fin 0 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ),
    Function.Injective f ∧ ∀ x y, ∑ i, ((![3] : Fin 1 → ℚ) i : ℚ) * f x i * f y i =
      ∑ j, ((![] : Fin 0 → ℚ) j : ℚ) * x j * y j := by
  have h := rational_quadratic_embedding_local_global (![] : Fin 0 → ℚ) ![3]
    (fun i => i.elim0) (by decide)
  have triv (F : Type) [Field F] [CharZero F] : ∃ f : (Fin 0 → F) →ₗ[F] (Fin 1 → F),
      Function.Injective f ∧ ∀ x y, ∑ i, ((![3] : Fin 1 → ℚ) i : F) * f x i * f y i =
        ∑ j, ((![] : Fin 0 → ℚ) j : F) * x j * y j :=
    ⟨0, fun x y _ => Subsingleton.elim x y, fun x y => by
      simp [Subsingleton.elim x 0]⟩
  simpa using h.mpr ⟨triv ℝ, fun p _ => triv ℚ_[p]⟩

/-- The real condition alone is not sufficient: `⟨1⟩` embeds in `⟨2⟩` over `ℝ` but not over
`ℚ`, so the criterion shows that some `p`-adic condition fails. -/
example : ¬ ∀ (p : ℕ) [Fact p.Prime], ∃ f : (Fin 1 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 1 → ℚ_[p]),
    Function.Injective f ∧ ∀ x y, ∑ i, ((![2] : Fin 1 → ℚ) i : ℚ_[p]) * f x i * f y i =
      ∑ j, ((![1] : Fin 1 → ℚ) j : ℚ_[p]) * x j * y j := by
  intro hp
  have h := rational_quadratic_embedding_local_global (![1] : Fin 1 → ℚ) ![2]
    (by decide) (by decide)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hr : ∃ f : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ),
      Function.Injective f ∧ ∀ x y, ∑ i, ((![2] : Fin 1 → ℚ) i : ℝ) * f x i * f y i =
        ∑ j, ((![1] : Fin 1 → ℚ) j : ℝ) * x j * y j := by
    refine ⟨(Real.sqrt 2)⁻¹ • LinearMap.id, smul_right_injective _ (inv_ne_zero hs),
      fun x y => ?_⟩
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [Fin.sum_univ_one, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp; simp [h2]
  obtain ⟨f, -, hf⟩ := h.mpr ⟨hr, hp⟩
  have e := hf (Pi.single 0 1) (Pi.single 0 1)
  simp only [Fin.sum_univ_one] at e
  set a := f (Pi.single 0 1) 0
  have ha : (2 * a) ^ 2 = 2 := by norm_num at e; linear_combination 2 * e
  apply irrational_sqrt_two
  refine ⟨|2 * a|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]; congr 1; exact_mod_cast ha
