/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSlash
public import MathlibExt.NumberTheory.ModularForms.FrickeCuspForm

/-!
# Products of Atkin–Lehner matrices on `Γ₀(N)`

An Atkin–Lehner datum `W : ModularForm.AtkinLehnerDatum N q` gives the matrix
`W.mat = !![q a, b; q R, q]` with `N = q R` and `q a - R b = 1`. This file shows:

* the product of the matrices of data at `q₁` and `q₂` is an element `γ` of `Γ₀(N)` times the
  matrix of any datum at `q₁ q₂`, `W₁.mat · W₂.mat = γ · W.mat`
  (`ModularForm.AtkinLehnerDatum.exists_alGL_mul_alGL_eq`), so the corresponding slashes compose on
  forms on `Γ₀(N)` (`CuspForm.alSlash_alSlash_eq`);
* a datum at `q` exists when `q ∣ N` and `q` is prime to `N / q`
  (`ModularForm.AtkinLehnerDatum.nonempty_of_dvd_of_coprime`);
* at `q = 1` the slash fixes forms on `Γ₀(N)` (`CuspForm.alSlash_eq_self_of_one`), and at `q = N`
  it is the Fricke operator `CuspForm.fricke` (`CuspForm.alSlash_eq_fricke`).

The matrix `γ` in the first item is `W₁.mat · W₂.mat · adj(W.mat) / (q₁ q₂)`, with explicit
integer entries; its determinant is `1` because `det (W.mat) = q₁ q₂` and its lower-left entry is a
multiple of `N`.

## References

* W. Stein, *Newforms and Euler Products*, Math 252 lecture notes (11/10/2003), p. 96: the
  definition of the Atkin–Lehner operator `W^M_q` for a prime `q`, by the matrix
  `!![q^α x, y; M z, q^α]` with `q^{2α} x - y M z = q^α`.
* S. V. Deo and A. Medvedovsky, *Newforms mod p in squarefree level with applications to
  Monsky's Hecke-stable filtration*, arXiv:1808.04588v2 (2018), §3.1, items (2)–(4), p. 6: for
  `ℓ ∤ N`, two choices of the matrix `γ_ℓ` differ by an element of `Γ₀(Nℓ)`, `w_ℓ` is an
  involution, and for `N = 1` it is the Fricke involution.
* E. M. Baruch and S. Purkait, *Hecke algebras, new vectors and new forms on Γ₀(m)*,
  arXiv:1503.02767v1, §5.1, p. 19: for squarefree `N` and `p ∣ N`, the operator `W_p` given by the
  matrix `!![p β, 1; N γ, p]` with `p² β - N γ = p`.
-/

@[expose] public section

set_option autoImplicit false

open Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups

namespace ModularForm.AtkinLehnerDatum

variable {N : ℕ}

-- `W₁.mat · W₂.mat · adj(W.mat) / (q₁ q₂)`, written out with `N = q₁ q₂ R`.
private def alProdMat {q₁ q₂ : ℕ} (W₁ : AtkinLehnerDatum N q₁) (W₂ : AtkinLehnerDatum N q₂)
    (W : AtkinLehnerDatum N (q₁ * q₂)) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(q₁ : ℤ) * q₂ * (W₁.a * W₂.a + W₁.b * W.R) - W.R * (q₁ * W₁.a * W₂.b + W₁.b * q₂),
    -(W₁.a * W₂.a + W₁.b * W.R) * W.b + (q₁ * W₁.a * W₂.b + W₁.b * q₂) * W.a;
    (N : ℤ) * (q₂ * W₂.a + q₁ - W.R * W₂.b - 1),
    -(W.R : ℤ) * (q₂ * W₂.a + q₁) * W.b + q₁ * q₂ * (W.R * W₂.b + 1) * W.a]

-- `alProdMat · W.mat = W₁.mat · W₂.mat`.
private lemma alProdMat_mul_mat [NeZero N] {q₁ q₂ : ℕ} (W₁ : AtkinLehnerDatum N q₁)
    (W₂ : AtkinLehnerDatum N q₂) (W : AtkinLehnerDatum N (q₁ * q₂)) :
    alProdMat W₁ W₂ W * W.mat = W₁.mat * W₂.mat := by
  have hq₁ : 0 < q₁ := W₁.q_pos
  have hq₂ : 0 < q₂ := W₂.q_pos
  have hR₁ : W₁.R = q₂ * W.R :=
    Nat.eq_of_mul_eq_mul_left hq₁ (W₁.hM.symm.trans (W.hM.trans (mul_assoc _ _ _)))
  have hR₂ : W₂.R = q₁ * W.R :=
    Nat.eq_of_mul_eq_mul_left hq₂ (W₂.hM.symm.trans (W.hM.trans (by ring)))
  have hN : (N : ℤ) = q₁ * q₂ * W.R := by exact_mod_cast W.hM
  have hb : (q₁ : ℤ) * q₂ * W.a - W.R * W.b = 1 := by
    have := W.bezout
    push_cast at this
    exact this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alProdMat, AtkinLehnerDatum.mat.eq_1, Matrix.mul_apply, Fin.sum_univ_two, hR₁, hR₂, hN]
  · linear_combination ((q₁ : ℤ) * q₂ * (W₁.a * W₂.a + W₁.b * W.R)) * hb
  · linear_combination ((q₁ : ℤ) * W₁.a * W₂.b + W₁.b * q₂) * hb
  · linear_combination ((q₁ : ℤ) * q₂ * W.R * (q₂ * W₂.a + q₁)) * hb
  · linear_combination ((q₁ : ℤ) * q₂ * (W.R * W₂.b + 1)) * hb

private lemma det_alProdMat [NeZero N] {q₁ q₂ : ℕ} (W₁ : AtkinLehnerDatum N q₁)
    (W₂ : AtkinLehnerDatum N q₂) (W : AtkinLehnerDatum N (q₁ * q₂)) :
    (alProdMat W₁ W₂ W).det = 1 := by
  have h := congrArg Matrix.det (alProdMat_mul_mat W₁ W₂ W)
  rw [det_mul, det_mul, det_mat, det_mat, det_mat, Nat.cast_mul] at h
  have hq : ((q₁ : ℤ) * q₂) ≠ 0 := by
    have := W₁.q_pos
    have := W₂.q_pos
    positivity
  exact mul_right_cancel₀ hq (by rw [h, one_mul])

-- `W₁.mat · W₂.mat · W.mat⁻¹ ∈ Γ₀(N)`, as an element of `SL(2, ℤ)`.
private def alProdSL [NeZero N] {q₁ q₂ : ℕ} (W₁ : AtkinLehnerDatum N q₁)
    (W₂ : AtkinLehnerDatum N q₂) (W : AtkinLehnerDatum N (q₁ * q₂)) : SL(2, ℤ) :=
  ⟨alProdMat W₁ W₂ W, det_alProdMat W₁ W₂ W⟩

private lemma alProdSL_mem [NeZero N] {q₁ q₂ : ℕ} (W₁ : AtkinLehnerDatum N q₁)
    (W₂ : AtkinLehnerDatum N q₂) (W : AtkinLehnerDatum N (q₁ * q₂)) :
    alProdSL W₁ W₂ W ∈ Gamma0 N := by
  refine Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ?_)
  exact ⟨_, rfl⟩

-- The matrices of data at `q₁` and `q₂` multiply to that of a datum at `q₁ q₂`, up to `Γ₀(N)`.
theorem exists_alGL_mul_alGL_eq [NeZero N] {q₁ q₂ : ℕ} (W₁ : AtkinLehnerDatum N q₁)
    (W₂ : AtkinLehnerDatum N q₂) (W : AtkinLehnerDatum N (q₁ * q₂)) :
    ∃ γ ∈ Gamma0 N, W₁.alGL * W₂.alGL = SpecialLinearGroup.mapGL ℝ γ * W.alGL := by
  refine ⟨alProdSL W₁ W₂ W, alProdSL_mem W₁ W₂ W, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, alGL_coe, alGL_coe, alGL_coe,
    SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe,
    ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (Matrix.map · (algebraMap ℤ ℝ)) (alProdMat_mul_mat W₁ W₂ W).symm

-- A datum at `q` exists when `q ∣ N` and `q` is prime to `N / q`.
theorem nonempty_of_dvd_of_coprime {q : ℕ} (hq : q ∣ N) (h : q.Coprime (N / q)) :
    Nonempty (AtkinLehnerDatum N q) := by
  obtain ⟨u, v, huv⟩ := Nat.Coprime.isCoprime h
  exact ⟨⟨N / q, (Nat.mul_div_cancel' hq).symm, u, -v, by linear_combination huv⟩⟩

end ModularForm.AtkinLehnerDatum

namespace CuspForm

variable {N : ℕ} [NeZero N] {k : ℤ}

-- On forms on `Γ₀(N)`, the slashes by data at `q₁` and `q₂` compose to that at `q₁ q₂`.
theorem alSlash_alSlash_eq {q₁ q₂ : ℕ} (W₁ : AtkinLehnerDatum N q₁) (W₂ : AtkinLehnerDatum N q₂)
    (W : AtkinLehnerDatum N (q₁ * q₂)) (f : CuspForm (Gamma0 N) k) :
    alSlash W₂ k (alSlash W₁ k ⇑f) = alSlash W k ⇑f := by
  obtain ⟨γ, hγ, h⟩ := W₁.exists_alGL_mul_alGL_eq W₂ W
  rw [alSlash_def, alSlash_def, alSlash_def, ← SlashAction.slash_mul, h, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)]

-- The matrix of a datum at `q = 1`, as an element of `Γ₀(N)`.
private def oneSL (W : AtkinLehnerDatum N 1) : SL(2, ℤ) :=
  ⟨W.mat, by rw [AtkinLehnerDatum.det_mat, Nat.cast_one]⟩

-- At `q = 1` the slash fixes forms on `Γ₀(N)`.
theorem alSlash_eq_self_of_one (W : AtkinLehnerDatum N 1) (f : CuspForm (Gamma0 N) k) :
    alSlash W k ⇑f = ⇑f := by
  have hW : W.alGL = SpecialLinearGroup.mapGL ℝ (oneSL W) := by
    ext : 1
    rw [AtkinLehnerDatum.alGL_coe, SpecialLinearGroup.mapGL_coe_matrix,
      SpecialLinearGroup.map_apply_coe]
    rfl
  have hmem : oneSL W ∈ Gamma0 N := by
    refine Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ?_)
    refine ⟨1, ?_⟩
    have hN : (N : ℤ) = W.R := by simpa using W.hM_int
    change ((1 : ℕ) : ℤ) * W.R = N * 1
    rw [hN, Nat.cast_one, one_mul, mul_one]
  rw [alSlash_def, hW,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hmem)]

-- `!![R, 1; -N a, -b] ∈ Γ₀(N)` for a datum at `q = N`; `W_N` times it is the datum's matrix.
private def frickeAlSL (W : AtkinLehnerDatum N N) : SL(2, ℤ) :=
  ⟨!![(W.R : ℤ), 1; -(N : ℤ) * W.a, -W.b], by
    rw [det_fin_two_of]; linear_combination W.bezout⟩

omit [NeZero N] in
private lemma coe_frickeAlSL (W : AtkinLehnerDatum N N) :
    ((frickeAlSL W : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(W.R : ℤ), 1; -(N : ℤ) * W.a, -W.b] := rfl

private lemma frickeGL_mul_frickeAlSL (W : AtkinLehnerDatum N N) :
    frickeGL N * SpecialLinearGroup.mapGL ℝ (frickeAlSL W) = W.alGL := by
  ext a b
  rw [Units.val_mul, val_frickeGL, AtkinLehnerDatum.alGL_coe, AtkinLehnerDatum.mat.eq_1,
    SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe, coe_frickeAlSL]
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

-- At `q = N` the slash is the Fricke operator `CuspForm.fricke`.
theorem alSlash_eq_fricke (W : AtkinLehnerDatum N N) (f : CuspForm (Gamma0 N) k) :
    alSlash W k ⇑f = ⇑(fricke N k f) := by
  have hmem : frickeAlSL W ∈ Gamma0 N := by
    refine Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨-W.a, ?_⟩)
    rw [coe_frickeAlSL]
    simp
  rw [alSlash_def, ← frickeGL_mul_frickeAlSL W, SlashAction.slash_mul, ← coe_fricke,
    SlashInvariantFormClass.slash_action_eq (fricke N k f) _ (Subgroup.mem_map_of_mem _ hmem)]

end CuspForm

end
