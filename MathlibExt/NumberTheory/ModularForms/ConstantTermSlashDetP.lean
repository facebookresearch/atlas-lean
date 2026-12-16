/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerTransport
public import MathlibExt.NumberTheory.ModularForms.HeckeTpGamma0
public import MathlibExt.NumberTheory.ModularForms.TwoCuspReductionSpan
public import MathlibExt.NumberTheory.ModularForms.OldForms

import Mathlib.Algebra.Field.ZMod
/-!
# Coset factorizations of `diag(p, 1) σ` and `!![1, j; 0, p] σ`

For a prime `p` and `σ ∈ SL₂(ℤ)`, each of the matrices `!![1, j; 0, p] σ` (`j < p`) and
`!![p, 0; 0, 1] σ` of the Hecke operator `T_p` factors as `γ β` with `γ ∈ SL₂(ℤ)` and `β` upper
triangular of determinant `p`, which is `!![1, B; 0, p]` or `!![p, 0; 0, 1]` according to whether
`p` divides `σ₀₀ + j σ₁₀`, respectively `σ₁₀`. The bottom row of `γ` is given in each case, modulo
`N` when `p ∤ N`:

| matrix | case | `β` | bottom row of `γ` |
| --- | --- | --- | --- |
| `!![1, j; 0, p] σ` | `p ∤ σ₀₀ + j σ₁₀` | `!![1, B; 0, p]` | `(p σ₁₀, σ₁₁)` mod `N` |
| `!![1, j; 0, p] σ` | `p ∣ σ₀₀ + j σ₁₀` | `!![p, 0; 0, 1]` | `(σ₁₀, p σ₁₁)` |
| `!![p, 0; 0, 1] σ` | `p ∤ σ₁₀` | `!![1, B; 0, p]` | `(σ₁₀, p⁻¹ σ₁₁)` mod `N` |
| `!![p, 0; 0, 1] σ` | `p ∣ σ₁₀` | `!![p, 0; 0, 1]` | `(σ₁₀ / p, σ₁₁)` |

The last case is `ModularForm.exists_heckeDiagMatrix_mul_mapGL` for `σ ∈ Γ₀(p)`, with the bottom
row read off. `card_not_dvd_add_mul` counts the `j < p` of the first case: `p` of them when
`p ∣ σ₁₀`, and `p - 1` otherwise.

These are the factorizations behind the action of `T_p` on the constant terms of a modular form
at the cusps, used in the Eisenstein case of the Deligne–Serre theorem on modular forms of weight
one (Théorème 4.1).
-/

@[expose] public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace ModularForm

private theorem coe_mapGL_eq_map' (γ : SL(2, ℤ)) :
    ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) := by
  rw [mapGL_coe_matrix]
  rfl

private theorem mul_mapGL_eq_of_int {X β : GL (Fin 2) ℝ} {M B : Matrix (Fin 2) (Fin 2) ℤ}
    {σ γ : SL(2, ℤ)} (hX : (X : Matrix (Fin 2) (Fin 2) ℝ) = M.map (Int.cast : ℤ → ℝ))
    (hβ : (β : Matrix (Fin 2) (Fin 2) ℝ) = B.map (Int.cast : ℤ → ℝ))
    (h : M * (σ : Matrix (Fin 2) (Fin 2) ℤ) = (γ : Matrix (Fin 2) (Fin 2) ℤ) * B) :
    X * mapGL ℝ σ = mapGL ℝ γ * β := by
  have hmap : ∀ A C : Matrix (Fin 2) (Fin 2) ℤ,
      (A * C).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * C.map (Int.cast : ℤ → ℝ) :=
    fun A C => Matrix.map_mul (f := Int.castRingHom ℝ)
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, hX, hβ, coe_mapGL_eq_map', coe_mapGL_eq_map', ← hmap,
    ← hmap, h]

private theorem val_upperTriangularGL_eq_map (A B D : ℤ) (h : (A : ℝ) * D ≠ 0) :
    ((upperTriangularGL A B D h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![A, B; 0, D]).map (Int.cast : ℤ → ℝ) := by
  rw [val_upperTriangularGL]
  ext i k
  fin_cases i <;> fin_cases k <;> simp

private theorem det_coe_SL (σ : SL(2, ℤ)) : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact σ.2

-- Given `x` and `N` prime to `p`, some multiple `N * t` of `N` has `x * (N * t) ≡ y` modulo `p`.
private theorem exists_mul_dvd_sub {p N : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {x : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) (y : ℤ) : ∃ t r : ℤ, y - x * (N * t) = p * r := by
  have := Fact.mk hp
  have hx' : ((x : ℤ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN' : ((N : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hpN
  refine ⟨((y : ZMod p) / ((x : ZMod p) * (N : ZMod p))).val, ?_⟩
  rw [← dvd_def, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, ← mul_assoc,
    mul_div_cancel₀ _ (mul_ne_zero hx' (by exact_mod_cast hN')), sub_self]

/-- **Coset factorization, upper matrix, generic case.** Let `p` be a prime not dividing `N`,
`σ ∈ SL₂(ℤ)` and `j` with `p ∤ σ₀₀ + j σ₁₀`. Then `!![1, j; 0, p] σ = γ β` with `γ ∈ SL₂(ℤ)` and
`β = !![1, B; 0, p]`, where `γ₁₀ = p σ₁₀` and `γ₁₁ ≡ σ₁₁` modulo `N`. -/
theorem heckeUpperMatrix_mul_mapGL_eq_of_not_dvd {p N : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N)
    (σ : SL(2, ℤ)) {j : ℕ} (hj : ¬ (p : ℤ) ∣ σ 0 0 + j * σ 1 0) :
    ∃ (γ : SL(2, ℤ)) (β : GL (Fin 2) ℝ) (B : ℤ),
      (β : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (B : ℝ); 0, (p : ℝ)] ∧
      heckeUpperMatrix p j * mapGL ℝ σ = mapGL ℝ γ * β ∧
      γ 1 0 = p * σ 1 0 ∧ ((γ 1 1 : ℤ) : ZMod N) = σ 1 1 := by
  obtain ⟨t, r, hr⟩ := exists_mul_dvd_sub hp hpN hj (σ 0 1 + j * σ 1 1)
  have hσ := det_coe_SL σ
  let γ : SL(2, ℤ) := ⟨!![σ 0 0 + j * σ 1 0, r; p * σ 1 0, σ 1 1 - σ 1 0 * (N * t)], by
    rw [det_fin_two_of]
    linear_combination hσ + σ 1 0 * hr⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨γ, upperTriangularGL 1 (N * t : ℤ) p (by rwa [one_mul]), N * t, by simp, ?_, rfl, ?_⟩
  · refine mul_mapGL_eq_of_int (CuspForm.val_heckeUpperMatrix_eq_map hp.ne_zero j)
      (by simpa using val_upperTriangularGL_eq_map 1 (N * t) p (by simpa using hp0)) ?_
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [γ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  · simp [γ]

/-- **Coset factorization, upper matrix, special case.** Let `p` be a prime, `σ ∈ SL₂(ℤ)` and
`j` with `p ∣ σ₀₀ + j σ₁₀`. Then `!![1, j; 0, p] σ = γ β` with `γ ∈ SL₂(ℤ)` of bottom row
`(σ₁₀, p σ₁₁)` and `β = !![p, 0; 0, 1]`. -/
theorem heckeUpperMatrix_mul_mapGL_eq_of_dvd {p : ℕ} (hp : p.Prime) (σ : SL(2, ℤ)) {j : ℕ}
    (hj : (p : ℤ) ∣ σ 0 0 + j * σ 1 0) :
    ∃ (γ : SL(2, ℤ)) (β : GL (Fin 2) ℝ),
      (β : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] ∧
      heckeUpperMatrix p j * mapGL ℝ σ = mapGL ℝ γ * β ∧
      γ 1 0 = σ 1 0 ∧ γ 1 1 = p * σ 1 1 := by
  obtain ⟨q, hq⟩ := hj
  have hσ := det_coe_SL σ
  let γ : SL(2, ℤ) := ⟨!![q, σ 0 1 + j * σ 1 1; σ 1 0, p * σ 1 1], by
    rw [det_fin_two_of]
    linear_combination hσ - σ 1 1 * hq⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨γ, upperTriangularGL p 0 1 (by rwa [mul_one]), by simp, ?_, rfl, rfl⟩
  refine mul_mapGL_eq_of_int (CuspForm.val_heckeUpperMatrix_eq_map hp.ne_zero j)
    (by simpa using val_upperTriangularGL_eq_map p 0 1 (by simpa using hp0)) ?_
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [γ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith

/-- **Coset factorization, diagonal matrix, generic case.** Let `p` be a prime not dividing `N`
and `σ ∈ SL₂(ℤ)` with `p ∤ σ₁₀`. Then `!![p, 0; 0, 1] σ = γ β` with `γ ∈ SL₂(ℤ)` and
`β = !![1, B; 0, p]`, where `γ₁₀ = σ₁₀` and `p γ₁₁ ≡ σ₁₁` modulo `N`. -/
theorem heckeDiagMatrix_mul_mapGL_eq_of_not_dvd {p N : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N)
    (σ : SL(2, ℤ)) (hc : ¬ (p : ℤ) ∣ σ 1 0) :
    ∃ (γ : SL(2, ℤ)) (β : GL (Fin 2) ℝ) (B : ℤ),
      (β : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (B : ℝ); 0, (p : ℝ)] ∧
      heckeDiagMatrix p * mapGL ℝ σ = mapGL ℝ γ * β ∧
      γ 1 0 = σ 1 0 ∧ (p : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) = σ 1 1 := by
  obtain ⟨t, r, hr⟩ := exists_mul_dvd_sub hp hpN hc (σ 1 1)
  have hσ := det_coe_SL σ
  let γ : SL(2, ℤ) := ⟨!![p * σ 0 0, σ 0 1 - σ 0 0 * (N * t); σ 1 0, r], by
    rw [det_fin_two_of]
    linear_combination hσ - σ 0 0 * hr⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨γ, upperTriangularGL 1 (N * t : ℤ) p (by rwa [one_mul]), N * t, by simp, ?_, rfl, ?_⟩
  · refine mul_mapGL_eq_of_int (CuspForm.val_heckeDiagMatrix_eq_map hp.ne_zero)
      (by simpa using val_upperTriangularGL_eq_map 1 (N * t) p (by simpa using hp0)) ?_
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [γ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  · have h := congrArg (Int.cast : ℤ → ZMod N) hr
    push_cast at h
    simp only [ZMod.natCast_self, zero_mul, mul_zero, sub_zero] at h
    simp only [γ]
    simpa using h.symm

/-- **Coset factorization, diagonal matrix, special case.** Let `p` be a prime and
`σ ∈ SL₂(ℤ)` with `p ∣ σ₁₀`. Then `!![p, 0; 0, 1] σ = γ β` with `γ ∈ SL₂(ℤ)` of bottom row
`(σ₁₀ / p, σ₁₁)` and `β = !![p, 0; 0, 1]`; this is `exists_heckeDiagMatrix_mul_mapGL` for
`σ ∈ Γ₀(p)`, with the bottom row of `γ` read off. -/
theorem heckeDiagMatrix_mul_mapGL_eq_of_dvd {p : ℕ} (hp : p.Prime) (σ : SL(2, ℤ))
    (hc : (p : ℤ) ∣ σ 1 0) :
    ∃ (γ : SL(2, ℤ)) (β : GL (Fin 2) ℝ),
      (β : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] ∧
      heckeDiagMatrix p * mapGL ℝ σ = mapGL ℝ γ * β ∧
      p * γ 1 0 = σ 1 0 ∧ γ 1 1 = σ 1 1 := by
  have hσ : σ ∈ CongruenceSubgroup.Gamma0 p := by
    rw [CongruenceSubgroup.Gamma0_mem]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hc
  obtain ⟨γ, -, hγ⟩ := exists_heckeDiagMatrix_mul_mapGL hp.ne_zero hσ
  have hm := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ)) hγ
  simp only [Units.val_mul, val_heckeDiagMatrix hp.ne_zero, coe_mapGL_eq_map'] at hm
  have h10 : ((σ 1 0 : ℤ) : ℝ) = ((γ 1 0 : ℤ) : ℝ) * p := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hm 1) 0
  have h11 : σ 1 1 = γ 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hm 1) 1
  refine ⟨γ, heckeDiagMatrix p, val_heckeDiagMatrix hp.ne_zero, hγ, ?_, h11.symm⟩
  have h : ((p * γ 1 0 : ℤ) : ℝ) = (σ 1 0 : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h

/-- **Counting the generic upper cosets.** For a prime `p` and `σ ∈ SL₂(ℤ)`, the number of
`j < p` with `p ∤ σ₀₀ + j σ₁₀` is `p` when `p ∣ σ₁₀`, and `p - 1` otherwise. -/
theorem card_not_dvd_add_mul {p : ℕ} (hp : p.Prime) (σ : SL(2, ℤ)) :
    ((Finset.range p).filter fun j : ℕ => ¬ (p : ℤ) ∣ σ 0 0 + j * σ 1 0).card =
      if (p : ℤ) ∣ σ 1 0 then p else p - 1 := by
  have := Fact.mk hp
  have hσ := det_coe_SL σ
  split_ifs with hc
  · rw [Finset.filter_true_of_mem, Finset.card_range]
    intro j _ hdvd
    have ha : (p : ℤ) ∣ σ 0 0 := by
      have := dvd_sub hdvd (dvd_mul_of_dvd_right hc (j : ℤ))
      simpa using this
    have h1 : (p : ℤ) ∣ 1 := by
      rw [← hσ]
      exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hc _)
    have := Int.eq_one_of_dvd_one (by positivity) h1
    exact hp.one_lt.ne' (by exact_mod_cast this)
  · -- Exactly one `j < p` has `p ∣ σ₀₀ + j σ₁₀`: `j ≡ -σ₀₀ / σ₁₀` modulo `p`.
    have hc' : ((σ 1 0 : ℤ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hone : ((Finset.range p).filter fun j : ℕ => (p : ℤ) ∣ σ 0 0 + j * σ 1 0).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨(-((σ 0 0 : ℤ) : ZMod p) / ((σ 1 0 : ℤ) : ZMod p)).val, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      constructor
      · rintro ⟨hj, h⟩
        rw [← ZMod.val_natCast_of_lt hj]
        congr 1
        rw [eq_div_iff hc']
        linear_combination h
      · rintro rfl
        refine ⟨ZMod.val_lt _, ?_⟩
        rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hc']
        ring
    have := Finset.card_filter_add_card_filter_not (s := Finset.range p)
      (fun j : ℕ => (p : ℤ) ∣ σ 0 0 + j * σ 1 0)
    rw [hone, Finset.card_range] at this
    omega

end ModularForm
