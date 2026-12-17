/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSlash

/-!
# The square of an Atkin–Lehner matrix

For an Atkin–Lehner datum `W : ModularForm.AtkinLehnerDatum N q` at an exact divisor `q`, matrix
`!![q a, b; N, q]`, `N = q R`, `q a - R b = 1`:

* `ModularForm.AtkinLehnerDatum.sqSL W`: the matrix
  `γ₀ = !![q a² + R b, b (a + 1); N (a + 1), R b + q]` of `SL(2, ℤ)`;
* `ModularForm.AtkinLehnerDatum.sqSL_mem`: `γ₀ ∈ Γ₀(N)`;
* `ModularForm.AtkinLehnerDatum.alGL_mul_alGL`: if `N ≥ 1`, then in `GL(2, ℝ)` the square of
  `W.alGL` is the image of `W.sqSL` times the scalar `q`.

It also shows that a datum at `q` exists when `q ∣ N` and `q` is prime to `N / q`
(`ModularForm.AtkinLehnerDatum.nonempty_of_dvd_of_coprime`).
-/

@[expose] public section

set_option autoImplicit false

open Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups

namespace ModularForm.AtkinLehnerDatum

variable {N : ℕ}

-- A datum at `q` exists when `q ∣ N` and `q` is prime to `N / q`.
theorem nonempty_of_dvd_of_coprime {q : ℕ} (hq : q ∣ N) (h : q.Coprime (N / q)) :
    Nonempty (AtkinLehnerDatum N q) := by
  obtain ⟨u, v, huv⟩ := Nat.Coprime.isCoprime h
  exact ⟨⟨N / q, (Nat.mul_div_cancel' hq).symm, u, -v, by linear_combination huv⟩⟩

/-- **The matrix `γ₀` of an Atkin–Lehner datum.** For an Atkin–Lehner datum
`W : ModularForm.AtkinLehnerDatum N q`, with matrix `!![q a, b; N, q]`, `N = q R` and
`q a - R b = 1`, this is the matrix `γ₀ = !![q a² + R b, b (a + 1); N (a + 1), R b + q]` of
`SL(2, ℤ)`.

Source: derived here. No source cited here states this step. -/
def sqSL {q : ℕ} (W : AtkinLehnerDatum N q) : SL(2, ℤ) :=
  ⟨!![(q : ℤ) * W.a ^ 2 + W.R * W.b, W.b * (W.a + 1); (q : ℤ) * W.R * (W.a + 1),
      (W.R : ℤ) * W.b + q],
    by rw [det_fin_two_of]; linear_combination ((q : ℤ) * W.a - W.R * W.b + 1) * W.bezout⟩

private lemma coe_sqSL {q : ℕ} (W : AtkinLehnerDatum N q) :
    ((W.sqSL : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(q : ℤ) * W.a ^ 2 + W.R * W.b, W.b * (W.a + 1); (q : ℤ) * W.R * (W.a + 1),
        (W.R : ℤ) * W.b + q] := rfl

-- `γ₀ = W.sqSL` lies in `Γ₀(N)`: its bottom-left entry is `N (a + 1)`.
lemma sqSL_mem {q : ℕ} (W : AtkinLehnerDatum N q) : W.sqSL ∈ Gamma0 N := by
  have hNZ : (N : ℤ) = q * W.R := by exact_mod_cast W.hM
  refine Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ?_)
  rw [coe_sqSL, hNZ]
  exact ⟨W.a + 1, rfl⟩

-- In `GL₂(ℝ)`, the square of the matrix of `W` is `γ₀ = W.sqSL` times the scalar `q`.
lemma alGL_mul_alGL [NeZero N] {q : ℕ} (W : AtkinLehnerDatum N q) :
    W.alGL * W.alGL = SpecialLinearGroup.mapGL ℝ W.sqSL *
      GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (q : ℝ) (Nat.cast_ne_zero.2 W.q_pos.ne')) := by
  ext a b
  rw [Units.val_mul, Units.val_mul, AtkinLehnerDatum.alGL_coe, AtkinLehnerDatum.mat.eq_1,
    SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe, coe_sqSL,
    show ((GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 (q : ℝ) (Nat.cast_ne_zero.2 W.q_pos.ne')) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = Matrix.scalar (Fin 2) (q : ℝ) from rfl]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.natCast_apply] <;> ring

end ModularForm.AtkinLehnerDatum

end
