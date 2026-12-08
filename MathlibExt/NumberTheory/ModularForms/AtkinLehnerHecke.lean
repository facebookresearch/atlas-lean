/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerCuspForm
import Mathlib.Algebra.Field.ZMod

/-!
# Atkin–Lehner operators commute with the Hecke operators `T_ℓ`, `ℓ ∤ N`

For an Atkin–Lehner datum `W : ModularForm.AtkinLehnerDatum N Q` and a prime `ℓ ∤ N`, the operator
`CuspForm.atkinLehner W k` commutes with `T_ℓ` (`CuspForm.atkinLehner_heckeTLin`).

`W` is replaced by a datum `W_ℓ = !![Q x, ℓ y; Q R ℓ, Q]` at level `N ℓ`, with `Q x - R ℓ² y = 1`,
so `W_ℓ ≡ diag(1, Q) (mod ℓ)`. A datum at the same `Q`, at a level divisible by `N`, is `γ W`
with `γ ∈ Γ₀(N)`, so `W_ℓ` acts on forms for `Γ₀(N)` as `W` does. Then
`diag(ℓ, 1) W_ℓ = γ W_ℓ diag(ℓ, 1)` and
`!![1, j; 0, ℓ] W_ℓ = γ W_ℓ !![1, j'; 0, ℓ]` with `γ ∈ Γ₀(N)` and `j' ≡ Q j (mod ℓ)`, which
permutes the coset representatives of `T_ℓ`.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160,
  doi:10.1007/BF01359701 (open copy:
  https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0185/LOG_0035.pdf). Lemma 11,
  p. 139: if `(p, m) = 1`, `q ∣ m` and `f` is on `Γ₀(m)`, then
  `(f | T_p*) | W_q = (f | W_q) | T_p*`, for cusp forms of weight `2k ≥ 2` (their "weight `k`",
  p. 135) and the operator `W_q` of a prime power `q^α ∥ m`, any matrix
  `!![q^α x, y; m z, q^α w]` of determinant `q^α` ((2.3), Lemma 9, p. 139). By p. 141 the lemma
  holds for their `T_p`, which in weight `2k` is the `T_ℓ` here. Page 139 also states that
  `W_{Q₁} W_{Q₂}` is some `W_Q`, `Q` the least common multiple of `Q₁` and `Q₂`, for the
  matrices `W_Q` of p. 138, among which are the matrices of the data here; this is cited here
  only for coprime `Q₁` and `Q₂`, where `Q = Q₁ Q₂`.
* H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in
  Mathematics 101, American Mathematical Society, 2004; author's version, pp. 17–18: the
  involution `w_N` of (2.12) on `S₂^new(N)` commutes with the Hecke operators in `T₀`, those `T_n`
  with `(n, N) = 1` (p. 15): the case `Q = N`, in weight two and on the new subspace.
* C. Delaunay, *Critical and ramification points of the modular parametrization of an elliptic
  curve*, J. Théor. Nombres Bordeaux 17 (2005), 109–124: §2, pp. 112 and 114, the Atkin–Lehner
  operator `W_Q` for `Q ∣ N` with `gcd(Q, N/Q) = 1` and its matrix.
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press,
  1997; online edition, §2.4, p. 18 (the weight-two slash `f ∣ M`) and p. 19: for each prime
  `q ∣ N`, with `q^α ∥ N`, the involution `W_q` of matrix `!![q^α x, y; N z, q^α w]` of
  determinant `q^α`, and "The operators `T_p` for primes `p` not dividing `N` and `W_q` for primes
  `q` dividing `N` together generate a commutative ℚ-algebra": the case of a prime power `Q`, in
  weight two, on all of `S₂(Γ₀(N))`.

Atkin–Lehner state the commutation for a prime power `Q` in the even weights `2k ≥ 2`, for their
stroke, which carries `(ad - bc)^k` (p. 135). The passage from their stroke to Mathlib's
weight-`2k` slash, which carries `(ad - bc)^(2k-1)`, the extension to an exact divisor `Q` that
is not a prime power, by composing the `W_q` as on p. 139, and the integral weights that are odd
or at most zero, are derived here. No source cited here states this step.
-/

@[expose] public section

set_option autoImplicit false

open Matrix UpperHalfPlane CongruenceSubgroup ModularForm
open scoped MatrixGroups

namespace CuspForm

variable {N Q : ℕ} [NeZero N]

-- An identity `γ * W.mat = V.mat` of integer matrices, read in `GL(2, ℝ)`.
private lemma alGL_eq_of_mat {M : ℕ} [NeZero M] (V : AtkinLehnerDatum M Q)
    (W : AtkinLehnerDatum N Q) {γ : SL(2, ℤ)}
    (h : (γ : Matrix (Fin 2) (Fin 2) ℤ) * W.mat = V.mat) :
    V.alGL = SpecialLinearGroup.mapGL ℝ γ * W.alGL := by
  apply Units.ext
  rw [Units.val_mul, AtkinLehnerDatum.alGL_coe, AtkinLehnerDatum.alGL_coe,
    SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe, ← Matrix.map_mul, h]

-- An identity `U * V.mat = γ * (V.mat * U')` of integer matrices, read in `GL(2, ℝ)`.
private lemma mul_alGL_eq_of_mat {M : ℕ} [NeZero M] (V : AtkinLehnerDatum M Q)
    {A A' : GL (Fin 2) ℝ} {U U' : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = U.map (algebraMap ℤ ℝ))
    (hA' : (A' : Matrix (Fin 2) (Fin 2) ℝ) = U'.map (algebraMap ℤ ℝ)) {γ : SL(2, ℤ)}
    (h : U * V.mat = γ * (V.mat * U')) :
    A * V.alGL = SpecialLinearGroup.mapGL ℝ γ * (V.alGL * A') := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, hA, hA', AtkinLehnerDatum.alGL_coe,
    SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe, ← Matrix.map_mul,
    ← Matrix.map_mul, ← Matrix.map_mul, h]

-- A datum at the same `Q`, at a level `M` divisible by `N`, is a datum at level `N` up to `Γ₀(N)`
-- on the left.
private lemma exists_alGL_eq_mapGL_mul {M : ℕ} [NeZero M] (V : AtkinLehnerDatum M Q)
    (W : AtkinLehnerDatum N Q) (hNM : N ∣ M) :
    ∃ γ ∈ Gamma0 N, V.alGL = SpecialLinearGroup.mapGL ℝ γ * W.alGL := by
  obtain ⟨t, ht⟩ : W.R ∣ V.R := by
    refine Nat.dvd_of_mul_dvd_mul_left W.q_pos ?_
    rw [← W.hM, ← V.hM]
    exact hNM
  have hN := W.hM_int
  have ht' : (V.R : ℤ) = W.R * t := by exact_mod_cast ht
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    !![Q * V.a - V.b * W.R, -V.a * W.b + V.b * W.a; N * (t - 1), -V.R * W.b + Q * W.a]
  have hA : A * W.mat = V.mat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, AtkinLehnerDatum.mat, Matrix.mul_apply, Fin.sum_univ_two, hN, ht']
    · linear_combination (Q * V.a) * W.bezout
    · linear_combination V.b * W.bezout
    · linear_combination (Q * (W.R * t)) * W.bezout
    · linear_combination (Q : ℤ) * W.bezout
  have hdet : A.det = 1 := by
    have h' := congrArg Matrix.det hA
    rw [det_mul, AtkinLehnerDatum.det_mat, AtkinLehnerDatum.det_mat] at h'
    have hQ : (Q : ℤ) ≠ 0 := by exact_mod_cast W.q_pos.ne'
    refine mul_right_cancel₀ hQ ?_
    linear_combination h'
  exact ⟨⟨A, hdet⟩, Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨_, rfl⟩),
    alGL_eq_of_mat V W hA⟩

omit [NeZero N] in
-- Bezout coefficients for a datum at level `N ℓ` with `b ≡ 0 (mod ℓ)`.
private lemma exists_heckeDatum (W : AtkinLehnerDatum N Q) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓN : ¬ ℓ ∣ N) : ∃ x y : ℤ, (Q : ℤ) * x - ((W.R * ℓ : ℕ) : ℤ) * (ℓ * y) = 1 := by
  have h1 : IsCoprime (Q : ℤ) (W.R : ℤ) := ⟨W.a, -W.b, by linear_combination W.bezout⟩
  have hQ : ¬ ℓ ∣ Q := fun h => hℓN (h.trans ⟨W.R, W.hM⟩)
  have h2 : IsCoprime (Q : ℤ) (ℓ : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hQ).symm
  obtain ⟨u, v, huv⟩ := (h1.mul_right h2).mul_right h2
  exact ⟨u, -v, by push_cast; linear_combination huv⟩

-- The datum `!![Q x, ℓ y; Q R ℓ, Q]` at level `N ℓ`.
private def heckeDatum (W : AtkinLehnerDatum N Q) (ℓ : ℕ) (x y : ℤ)
    (h : (Q : ℤ) * x - ((W.R * ℓ : ℕ) : ℤ) * (ℓ * y) = 1) : AtkinLehnerDatum (N * ℓ) Q :=
  ⟨W.R * ℓ, by rw [← mul_assoc, ← W.hM], x, ℓ * y, h⟩

omit [NeZero N] in
private lemma heckeDatum_mat (W : AtkinLehnerDatum N Q) (ℓ : ℕ) (x y : ℤ)
    (h : (Q : ℤ) * x - ((W.R * ℓ : ℕ) : ℤ) * (ℓ * y) = 1) :
    (heckeDatum W ℓ x y h).mat = !![Q * x, ℓ * y; Q * (W.R * ℓ), (Q : ℤ)] := by
  simp [heckeDatum, AtkinLehnerDatum.mat]

-- `diag(ℓ, 1) W_ℓ = γ W_ℓ diag(ℓ, 1)`, the conjugating matrix `γ`.
private def heckeDiagConj (Q R x y ℓ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![Q * x - ℓ ^ 3 * R * y, ℓ * x * y * (ℓ - 1); Q * R * (1 - ℓ), Q * x - R * ℓ * y]

private lemma heckeDiag_mul_eq (Q R x y ℓ : ℤ) (hb : Q * x - R * ℓ * (ℓ * y) = 1) :
    !![ℓ, 0; 0, 1] * !![Q * x, ℓ * y; Q * (R * ℓ), Q] =
      heckeDiagConj Q R x y ℓ * (!![Q * x, ℓ * y; Q * (R * ℓ), Q] * !![ℓ, 0; 0, 1]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heckeDiagConj, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(ℓ * (Q * x))) * hb
  · linear_combination (-(ℓ * (ℓ * y))) * hb
  · linear_combination (-(Q * (R * ℓ))) * hb
  · linear_combination (-Q) * hb

-- `!![1, J; 0, ℓ] W_ℓ = γ W_ℓ !![1, j'; 0, ℓ]` for `J = x j' + ℓ m`, the conjugating matrix `γ`.
private def heckeUpperConj (Q R x y ℓ J j' m : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![x * (Q * R) * j' + Q * x + J * (Q * R) * ℓ * R * j' + J * (Q * R) * ℓ - ℓ * y * R -
      J * (Q * R), Q * x * m + x * y * (1 - ℓ) - J * (Q * R) * x * j' - J * R * ℓ ^ 2 * y;
    Q * R * (ℓ * (R * ℓ * j' + ℓ - 1)), Q * x - R * ℓ ^ 3 * y - Q * R * ℓ * x * j']

private lemma heckeUpper_mul_eq (Q R x y ℓ j' m : ℤ) (hb : Q * x - R * ℓ * (ℓ * y) = 1) :
    !![1, x * j' + ℓ * m; 0, ℓ] * !![Q * x, ℓ * y; Q * (R * ℓ), Q] =
      heckeUpperConj Q R x y ℓ (x * j' + ℓ * m) j' m *
        (!![Q * x, ℓ * y; Q * (R * ℓ), Q] * !![1, j'; 0, ℓ]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heckeUpperConj, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(Q * x + (x * j' + ℓ * m) * (Q * (R * ℓ)))) * hb
  · linear_combination (-(ℓ * y + (x * j' + ℓ * m) * Q)) * hb
  · linear_combination (-(ℓ * (Q * (R * ℓ)))) * hb
  · linear_combination (-(ℓ * Q)) * hb

private lemma heckeDiagMatrix_mul_alGL (W : AtkinLehnerDatum N Q) {ℓ : ℕ} [NeZero (N * ℓ)]
    (hℓ : ℓ ≠ 0) {x y : ℤ} (h : (Q : ℤ) * x - ((W.R * ℓ : ℕ) : ℤ) * (ℓ * y) = 1) :
    ∃ γ ∈ Gamma0 N, heckeDiagMatrix ℓ * (heckeDatum W ℓ x y h).alGL =
      SpecialLinearGroup.mapGL ℝ γ * ((heckeDatum W ℓ x y h).alGL * heckeDiagMatrix ℓ) := by
  have hb : (Q : ℤ) * x - W.R * ℓ * (ℓ * y) = 1 := by push_cast at h; exact h
  have key := heckeDiag_mul_eq Q W.R x y ℓ hb
  rw [← heckeDatum_mat W ℓ x y h] at key
  have hdet : (heckeDiagConj Q W.R x y ℓ).det = 1 := by
    have h' := congrArg Matrix.det key
    rw [det_mul, det_mul, det_mul, AtkinLehnerDatum.det_mat, det_fin_two_of] at h'
    have hne : (Q : ℤ) * ℓ ≠ 0 :=
      mul_ne_zero (by exact_mod_cast W.q_pos.ne') (by exact_mod_cast hℓ)
    refine mul_right_cancel₀ hne ?_
    linear_combination -h'
  refine ⟨⟨_, hdet⟩, Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨1 - ℓ, ?_⟩),
    mul_alGL_eq_of_mat _ (val_heckeDiagMatrix_eq_map hℓ)
      (val_heckeDiagMatrix_eq_map hℓ) key⟩
  simp [heckeDiagConj, W.hM_int]

private lemma heckeUpperMatrix_mul_alGL (W : AtkinLehnerDatum N Q) {ℓ : ℕ} [NeZero (N * ℓ)]
    (hℓ : ℓ ≠ 0) {x y : ℤ} (h : (Q : ℤ) * x - ((W.R * ℓ : ℕ) : ℤ) * (ℓ * y) = 1) (j j' : ℕ)
    (m : ℤ) (hm : (j : ℤ) = x * j' + ℓ * m) :
    ∃ γ ∈ Gamma0 N, heckeUpperMatrix ℓ j * (heckeDatum W ℓ x y h).alGL =
      SpecialLinearGroup.mapGL ℝ γ * ((heckeDatum W ℓ x y h).alGL * heckeUpperMatrix ℓ j') := by
  have hb : (Q : ℤ) * x - W.R * ℓ * (ℓ * y) = 1 := by push_cast at h; exact h
  have key := heckeUpper_mul_eq Q W.R x y ℓ j' m hb
  rw [← hm, ← heckeDatum_mat W ℓ x y h] at key
  have hdet : (heckeUpperConj Q W.R x y ℓ j j' m).det = 1 := by
    have h' := congrArg Matrix.det key
    rw [det_mul, det_mul, det_mul, AtkinLehnerDatum.det_mat, det_fin_two_of,
      det_fin_two_of] at h'
    have hne : (Q : ℤ) * ℓ ≠ 0 :=
      mul_ne_zero (by exact_mod_cast W.q_pos.ne') (by exact_mod_cast hℓ)
    refine mul_right_cancel₀ hne ?_
    linear_combination -h'
  refine ⟨⟨_, hdet⟩, Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    ⟨ℓ * (W.R * ℓ * j' + ℓ - 1), ?_⟩), mul_alGL_eq_of_mat _
      (val_heckeUpperMatrix_eq_map hℓ j) (val_heckeUpperMatrix_eq_map hℓ j') key⟩
  simp [heckeUpperConj, W.hM_int]

-- The Atkin–Lehner operator commutes with the Hecke operators `T_ℓ` for the primes `ℓ ∤ N`, in
-- every weight; for `Q = N` this specializes, through `CuspForm.alSlash_eq_fricke`, to
-- `CuspForm.fricke_heckeTLin_any_weight`.
theorem atkinLehner_heckeTLin (W : AtkinLehnerDatum N Q) (k : ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓN : ¬ ℓ ∣ N) (f : CuspForm (Gamma0 N) k) :
    atkinLehner W k (heckeTLin k hℓ hℓN f) = heckeTLin k hℓ hℓN (atkinLehner W k f) := by
  have : NeZero (N * ℓ) := ⟨mul_ne_zero (NeZero.ne N) hℓ.ne_zero⟩
  have := Fact.mk hℓ
  obtain ⟨x, y, h⟩ := exists_heckeDatum W hℓ hℓN
  have hV : ∀ g : CuspForm (Gamma0 N) k,
      ⇑g ∣[k] (heckeDatum W ℓ x y h).alGL = ⇑g ∣[k] W.alGL := fun g => by
    obtain ⟨γ, hγ, e⟩ := exists_alGL_eq_mapGL_mul (heckeDatum W ℓ x y h) W (Dvd.intro ℓ rfl)
    rw [e, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem _ hγ)]
  have hxQ : (Q : ZMod ℓ) * x = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod ℓ) h
    push_cast at this
    simpa [ZMod.natCast_self] using this
  have hQ : (Q : ZMod ℓ) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hxQ
    exact zero_ne_one hxQ
  apply DFunLike.coe_injective
  change ModularForm.heckeT k ℓ ⇑f ∣[k] W.alGL = ModularForm.heckeT k ℓ (⇑f ∣[k] W.alGL)
  rw [← coe_heckeTLin_apply k hℓ hℓN f, ← hV, coe_heckeTLin_apply, ← hV f]
  have hsum : ∑ j ∈ Finset.range ℓ, (⇑f ∣[k] heckeUpperMatrix ℓ j) ∣[k]
      (heckeDatum W ℓ x y h).alGL = ∑ j ∈ Finset.range ℓ,
        (⇑f ∣[k] (heckeDatum W ℓ x y h).alGL) ∣[k] heckeUpperMatrix ℓ j := by
    refine Finset.sum_nbij' (fun j => ((Q : ZMod ℓ) * j).val)
      (fun j => ((Q : ZMod ℓ)⁻¹ * j).val) (fun j _ => Finset.mem_range.2 (ZMod.val_lt _))
      (fun j _ => Finset.mem_range.2 (ZMod.val_lt _)) (fun j hj => ?_) (fun j hj => ?_)
      (fun j hj => ?_)
    · rw [ZMod.natCast_zmod_val, ← mul_assoc, inv_mul_cancel₀ hQ, one_mul,
        ZMod.val_cast_of_lt (Finset.mem_range.1 hj)]
    · rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ hQ, one_mul,
        ZMod.val_cast_of_lt (Finset.mem_range.1 hj)]
    · obtain ⟨m, hm⟩ : (ℓ : ℤ) ∣ (j : ℤ) - x * (((Q : ZMod ℓ) * j).val : ℕ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (x : ZMod ℓ), hxQ, one_mul, sub_self]
      obtain ⟨γ, hγ, e⟩ := heckeUpperMatrix_mul_alGL W hℓ.ne_zero h j ((Q : ZMod ℓ) * j).val m
        (by linear_combination hm)
      rw [← SlashAction.slash_mul, e, SlashAction.slash_mul,
        SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ),
        SlashAction.slash_mul]
  obtain ⟨γ, hγ, e⟩ := heckeDiagMatrix_mul_alGL W hℓ.ne_zero h
  rw [heckeT_def, heckeT_def, SlashAction.add_slash, SlashAction.sum_slash, hsum,
    ← SlashAction.slash_mul, e, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ),
    SlashAction.slash_mul]

end CuspForm

end
