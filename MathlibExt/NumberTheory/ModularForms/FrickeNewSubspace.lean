/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.RescaleHeckeT
public import MathlibExt.NumberTheory.ModularForms.HeckeAdjointGamma0
public import MathlibExt.NumberTheory.ModularForms.FrickeCuspForm

import Mathlib.Algebra.Field.ZMod
/-!
# The Fricke operator on the old and new subspaces of `S_k(Γ₀(N))`

For `N ≥ 1` and the Fricke operator `W_N` (`CuspForm.fricke`), this file shows the following.
`W_N` is an involution in weight two (`CuspForm.fricke_fricke_two`); in weight `k` its square is
`(-1)^k N^(k-2)` times the identity (`ModularForm.slash_frickeGL_slash_frickeGL`).

* `CuspForm.fricke_heckeTLin_any_weight`: `W_N` commutes with the Hecke operators `T_ℓ` for the
  primes `ℓ ∤ N`, in every weight `k`; in weight two this is `CuspForm.fricke_heckeTLin`. The coset
  representatives `!![1, j; 0, ℓ]` and `diag(ℓ, 1)` of `T_ℓ`
  satisfy `R W_N = γ W_N R'` with `γ ∈ Γ₀(N)`, where `R ↦ R'` swaps `diag(ℓ, 1)` and
  `!![1, 0; 0, ℓ]` and sends `!![1, j; 0, ℓ]`, `0 < j < ℓ`, to `!![1, j'; 0, ℓ]` with
  `j j' N ≡ -1 (mod ℓ)`;
* `CuspForm.petersson_fricke_fricke`: `W_N` preserves the Petersson pairing on `S₂(Γ₀(N))`, since
  it normalizes `Γ₀(N)`; with `W_N² = 1` it is self-adjoint;
* `CuspForm.fricke_mem_oldSubmoduleGamma0`: `W_N` maps the old subspace to itself, from
  `diag(d, 1) W_N = W_R diag(N/(dR), 1) · d` for `d R ∣ N`;
* `CuspForm.fricke_mem_newSubmoduleGamma0` and `CuspForm.heckeTLin_mem_newSubmoduleGamma0`: `W_N`
  and the `T_ℓ`, `ℓ ∤ N`, map the new subspace of `S₂(Γ₀(N))` to itself, by adjointness.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160,
  doi:10.1007/BF01359701 (open copy:
  https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0185/LOG_0035.pdf). Lemma 11,
  p. 139: if `(p, m) = 1`, `q ∣ m` and `f` is on `Γ₀(m)`, then
  `(f | T_p*) | W_q = (f | W_q) | T_p*`, for cusp forms of weight `2k ≥ 2` (which they call
  weight `k`, p. 135) and the operator `W_q` of a prime power `q^α ∥ m` ((2.3), Lemma 9, p. 139).
  By p. 141 the lemma holds for their `T_p`, which in weight `2k` is the `T_ℓ` here. The note after
  Lemma 9, p. 139, says that `∏_{j=1}^{i} W_{q_j}` differs from `(0, -1; m, 0)` by a factor in
  `Γ₀(m)`, the matrix of `W_N`. Lemma 26, p. 148, with (5.1) and (5.2), p. 149: the action of
  each `W_q` on the oldclasses, the classes `{g | B_d}` of p. 146 for a newform `g` on `Γ₀(m')`,
  `m'` a proper divisor of `m`, and `d ∣ (m/m')`. Lemma 22, p. 146: the oldforms span `C⁻(m)`,
  where `C⁻(m)` (p. 145) is the old subspace here.
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press,
  1997; online edition (https://johncremona.github.io/book/fulltext/chapter2.pdf), by the page
  numbers printed there: Chapter II, §2.4, pp. 18–19: on `S₂(Γ₀(N))`, the weight-two slash, the
  `T_p` for primes `p ∤ N`, and the involutions `W_q` indexed by the prime divisors of `N`, whose
  product is `W_N`; these operators commute and are Petersson-self-adjoint.
* H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in
  Mathematics 101, American Mathematical Society, 2004; author's version
  (https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf), by the page
  numbers printed there: (2.6), p. 14, p. 15, §2.3 and Corollary 2.9, p. 17 (the Hecke
  operators, the new subspace `S₂^new(N)` and the action of the Hecke algebra on it), and
  (2.12), pp. 17–18 (the involution `w_N` of `S₂^new(N)`).
* W. Stein, *Newforms and Euler Products*, Math 252 lecture notes (11/10/2003), §11.1,
  pp. 95–96: the stability of the old and new subspaces under the `T_p`, `p ∤ N` (after
  Definitions 11.1.2 and 11.1.6).
* M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Corollary 2.6, p. 3 (for `Γ₁(N)`).

Atkin–Lehner state the commutation with the `T_ℓ`, and the action on the oldclasses, for each
`W_q` in the even weights `2k ≥ 2`, for their stroke, which carries `(ad - bc)^k` (p. 135), and
that the oldclasses span the old subspace. The composition over the `W_q` into the
commutation for `W_N` and into the stability of the old subspace under `W_N`, the passage from
their stroke to Mathlib's weight-`2k` slash, which carries `(ad - bc)^(2k-1)`, and the integral
weights that are odd or at most zero are derived here. No source cited here states this step.
-/

@[expose] public section

set_option autoImplicit false

open Matrix UpperHalfPlane CongruenceSubgroup ModularForm MeasureTheory
open scoped MatrixGroups

namespace CuspForm

variable {N : ℕ}

-- A cusp form on `Γ₀(N)` is invariant under `Γ₀(N)`.
private lemma slash_mapGL_eq {k : ℤ} (f : CuspForm (Gamma0 N) k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) : ⇑f ∣[k] SpecialLinearGroup.mapGL ℝ γ = ⇑f :=
  SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)

/-! ### `W_N` commutes with `T_ℓ`, `ℓ ∤ N` -/

-- For a prime `ℓ ∤ N`, the involution `j ↦ -1/(N j)` of `{1, …, ℓ - 1}`, computed in `ZMod ℓ`.
private def frickeIdx (N ℓ j : ℕ) : ℕ := (-((N : ZMod ℓ) * j)⁻¹ : ZMod ℓ).val

private lemma natCast_ne_zero_of_mem_Ico {ℓ j : ℕ} (hj : j ∈ Finset.Ico 1 ℓ) :
    (j : ZMod ℓ) ≠ 0 := by
  rw [Finset.mem_Ico] at hj
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hj.1 hj.2

private lemma frickeIdx_mem {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) {j : ℕ}
    (hj : j ∈ Finset.Ico 1 ℓ) : frickeIdx N ℓ j ∈ Finset.Ico 1 ℓ := by
  have := Fact.mk hℓ
  have hN : (N : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h0 : (-((N : ZMod ℓ) * j)⁻¹ : ZMod ℓ) ≠ 0 := by
    simp [hN, natCast_ne_zero_of_mem_Ico hj]
  rw [Finset.mem_Ico, frickeIdx]
  exact ⟨Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero _).2 h0), ZMod.val_lt _⟩

private lemma natCast_frickeIdx {ℓ : ℕ} [NeZero ℓ] (j : ℕ) :
    (frickeIdx N ℓ j : ZMod ℓ) = -((N : ZMod ℓ) * j)⁻¹ :=
  ZMod.natCast_zmod_val _

private lemma frickeIdx_frickeIdx {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) {j : ℕ}
    (hj : j ∈ Finset.Ico 1 ℓ) : frickeIdx N ℓ (frickeIdx N ℓ j) = j := by
  have := Fact.mk hℓ
  have hN : (N : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hj0 := natCast_ne_zero_of_mem_Ico hj
  have key : -((N : ZMod ℓ) * -((N : ZMod ℓ) * j)⁻¹)⁻¹ = (j : ZMod ℓ) := by
    field_simp
  rw [frickeIdx, natCast_frickeIdx, key]
  exact ZMod.val_cast_of_lt (Finset.mem_Ico.1 hj).2

private lemma exists_frickeIdx_eq {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) {j : ℕ}
    (hj : j ∈ Finset.Ico 1 ℓ) : ∃ e : ℤ, (j : ℤ) * N * (frickeIdx N ℓ j) + 1 = ℓ * e := by
  have := Fact.mk hℓ
  have hN : (N : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hj0 := natCast_ne_zero_of_mem_Ico hj
  obtain ⟨e, he⟩ : (ℓ : ℤ) ∣ (j : ℤ) * N * (frickeIdx N ℓ j) + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [natCast_frickeIdx]
    field_simp
    ring
  exact ⟨e, he⟩

-- `diag(ℓ, 1) W_N = W_N !![1, 0; 0, ℓ]`.
private lemma heckeDiagMatrix_mul_frickeGL [NeZero N] {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    heckeDiagMatrix ℓ * frickeGL N =
      SpecialLinearGroup.mapGL ℝ (1 : SL(2, ℤ)) * (frickeGL N * heckeUpperMatrix ℓ 0) := by
  rw [map_one, one_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_heckeDiagMatrix hℓ, val_frickeGL,
    val_heckeUpperMatrix hℓ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

-- `!![1, 0; 0, ℓ] W_N = W_N diag(ℓ, 1)`.
private lemma heckeUpperMatrix_zero_mul_frickeGL [NeZero N] {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    heckeUpperMatrix ℓ 0 * frickeGL N =
      SpecialLinearGroup.mapGL ℝ (1 : SL(2, ℤ)) * (frickeGL N * heckeDiagMatrix ℓ) := by
  rw [map_one, one_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_heckeDiagMatrix hℓ, val_frickeGL,
    val_heckeUpperMatrix hℓ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

-- For `j N m + 1 = ℓ e`: `!![1, j; 0, ℓ] W_N = γ W_N !![1, m; 0, ℓ]` with
-- `γ = !![e, j; N m, ℓ] ∈ Γ₀(N)`.
private lemma heckeUpperMatrix_mul_frickeGL [NeZero N] {ℓ : ℕ} (hℓ : ℓ ≠ 0) (j m : ℕ) (e : ℤ)
    (he : (j : ℤ) * N * m + 1 = ℓ * e) :
    ∃ γ ∈ Gamma0 N, heckeUpperMatrix ℓ j * frickeGL N =
      SpecialLinearGroup.mapGL ℝ γ * (frickeGL N * heckeUpperMatrix ℓ m) := by
  let γ : SL(2, ℤ) := ⟨!![e, (j : ℤ); (N : ℤ) * m, (ℓ : ℤ)], by
    rw [Matrix.det_fin_two_of]
    linear_combination -he⟩
  refine ⟨γ, ?_, ?_⟩
  · rw [Gamma0_mem]
    simp [γ]
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_mul, val_frickeGL, val_heckeUpperMatrix hℓ,
      val_heckeUpperMatrix hℓ, SpecialLinearGroup.mapGL_coe_matrix,
      SpecialLinearGroup.map_apply_coe]
    have he' : (j : ℝ) * N * m + 1 = ℓ * e := by exact_mod_cast he
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, γ]
    · linear_combination -he'
    · linear_combination

-- Moving a coset representative across `W_N`.
private lemma slash_slash_frickeGL_of_eq [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N) k)
    {A B : GL (Fin 2) ℝ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (e : A * frickeGL N = SpecialLinearGroup.mapGL ℝ γ * (frickeGL N * B)) :
    (⇑f ∣[k] A) ∣[k] frickeGL N = (⇑f ∣[k] frickeGL N) ∣[k] B := by
  rw [← SlashAction.slash_mul, e, SlashAction.slash_mul, slash_mapGL_eq f hγ,
    SlashAction.slash_mul]

/-- **The Fricke operator commutes with the Hecke operators `T_ℓ`, `ℓ ∤ N`.** Let `N ≥ 1`, let
`k` be any weight, and let `ℓ` be a prime not dividing `N`. Then for every cusp form `f` of weight
`k` on `Γ₀(N)`, `W_N (T_ℓ f) = T_ℓ (W_N f)`. Here `W_N f = f ∣ₖ !![0, -1; N, 0]` is the Fricke
operator (`CuspForm.fricke`) and `T_ℓ f = Σ_{j < ℓ} f ∣ₖ !![1, j; 0, ℓ] + f ∣ₖ diag(ℓ, 1)` is the
Hecke operator (`CuspForm.heckeTLin`), for Mathlib's weight-`k` slash action. This holds in every
weight `k`; in weight two this is `CuspForm.fricke_heckeTLin`.

Source: For weight two, J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed.
(1997), online edition, §2.4, pp. 18–19.

Source: H. Darmon, *Rational points on modular elliptic curves*
(2004), author's version, (2.12), pp. 17–18, for the new subspace.

Source: A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970),
134–160, p. 139: Lemma 11, `(f | T_p*) | W_q = (f | W_q) | T_p*` for `(p, m) = 1`, `q ∣ m` and
`f` on `Γ₀(m)`, for cusp forms of weight `2k ≥ 2` (which they call weight `k`, p. 135) and each
`W_q` of (2.3), which by p. 141 holds for their `T_p`, the `T_ℓ` here in weight `2k`; and the note
after Lemma 9, that `∏_{j=1}^{i} W_{q_j}` differs from `(0, -1; m, 0)` by a factor in `Γ₀(m)`,
the matrix of `W_N`. The composition of Lemma 11 over the `W_q` into the commutation for `W_N`,
the passage from their stroke, which carries `(ad - bc)^k`, to Mathlib's weight-`2k` slash,
which carries `(ad - bc)^(2k-1)`, and the integral weights that are odd or at most zero are
derived here. No source cited here states this step. -/
theorem fricke_heckeTLin_any_weight [NeZero N] (k : ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N)
    (f : CuspForm (Gamma0 N) k) :
    fricke N k (heckeTLin k hℓ hℓN f) = heckeTLin k hℓ hℓN (fricke N k f) := by
  apply DFunLike.coe_injective
  change ModularForm.heckeT k ℓ ⇑f ∣[k] frickeGL N =
    ModularForm.heckeT k ℓ (⇑f ∣[k] frickeGL N)
  have h1 := Subgroup.one_mem (Gamma0 N)
  have hsum : ∑ j ∈ Finset.Ico 1 ℓ, (⇑f ∣[k] heckeUpperMatrix ℓ j) ∣[k] frickeGL N =
      ∑ j ∈ Finset.Ico 1 ℓ, (⇑f ∣[k] frickeGL N) ∣[k] heckeUpperMatrix ℓ j := by
    refine Finset.sum_nbij' (frickeIdx N ℓ) (frickeIdx N ℓ) (fun j hj => frickeIdx_mem hℓ hℓN hj)
      (fun j hj => frickeIdx_mem hℓ hℓN hj) (fun j hj => frickeIdx_frickeIdx hℓ hℓN hj)
      (fun j hj => frickeIdx_frickeIdx hℓ hℓN hj) fun j hj => ?_
    obtain ⟨e, he⟩ := exists_frickeIdx_eq hℓ hℓN hj
    obtain ⟨γ, hγ, hmul⟩ := heckeUpperMatrix_mul_frickeGL hℓ.ne_zero j (frickeIdx N ℓ j) e he
    exact slash_slash_frickeGL_of_eq f hγ hmul
  rw [heckeT_def, heckeT_def, SlashAction.add_slash, SlashAction.sum_slash, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hℓ.pos, Finset.sum_eq_sum_Ico_succ_bot hℓ.pos, zero_add,
    slash_slash_frickeGL_of_eq f h1 (heckeUpperMatrix_zero_mul_frickeGL hℓ.ne_zero),
    slash_slash_frickeGL_of_eq f h1 (heckeDiagMatrix_mul_frickeGL hℓ.ne_zero), hsum]
  abel

/-! ### `W_N` preserves the Petersson pairing in weight two -/

-- `W_N` normalizes `Γ₀(N)`: every `δ ∈ Γ₀(N)` is `W_N γ W_N⁻¹` for some `γ ∈ Γ₀(N)`.
private lemma exists_frickeGL_mul_eq' [NeZero N] {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma0 N) :
    ∃ γ ∈ Gamma0 N, frickeGL N * SpecialLinearGroup.mapGL ℝ γ =
      SpecialLinearGroup.mapGL ℝ δ * frickeGL N := by
  obtain ⟨δ₁, h₁, e₁⟩ := exists_frickeGL_mul_eq N hδ
  obtain ⟨δ₂, -, e₂⟩ := exists_frickeGL_mul_eq N h₁
  refine ⟨δ₁, h₁, ?_⟩
  have hc : frickeGL N * frickeGL N * SpecialLinearGroup.mapGL ℝ δ =
      SpecialLinearGroup.mapGL ℝ δ * (frickeGL N * frickeGL N) := by
    rw [frickeGL_mul_frickeGL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.natCast_apply, mul_comm]
  have h2 : SpecialLinearGroup.mapGL ℝ δ₂ * (frickeGL N * frickeGL N) =
      SpecialLinearGroup.mapGL ℝ δ * (frickeGL N * frickeGL N) := by
    rw [← hc, ← mul_assoc, ← e₂, mul_assoc, ← e₁, mul_assoc]
  rw [e₂, mul_right_cancel h2]

/-- **The Fricke operator preserves the Petersson pairing in weight two.** Let `N ≥ 1` and let
`f, g` be cusp forms of weight `2` on `Γ₀(N)`. Then `⟨W_N f, W_N g⟩ = ⟨f, g⟩` for the Petersson
pairing (`CuspForm.petersson`), where `W_N f = f ∣₂ !![0, -1; N, 0]` is the Fricke operator
(`CuspForm.fricke`).

Source: For the weight-two Fricke operator see J. E. Cremona, *Algorithms for Modular Elliptic
Curves*, 2nd ed. (1997), online edition, §2.4, pp. 18–19. The pairing identity above is derived
here. No source cited here states this step. -/
theorem petersson_fricke_fricke [NeZero N] (f g : CuspForm (Gamma0 N) 2) :
    petersson (fricke N 2 f) (fricke N 2 g) = petersson f g := by
  have hW : (0 : ℝ) < (GeneralLinearGroup.det (frickeGL N) : ℝ) := by
    rw [det_frickeGL]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hneg : (-1 : SL(2, ℤ)) ∈ Gamma0 N := Gamma0_mem.2 (by simp)
  have hpt : UpperHalfPlane.petersson 2 ⇑(fricke N 2 f) ⇑(fricke N 2 g) =
      fun τ => UpperHalfPlane.petersson 2 ⇑f ⇑g (frickeGL N • τ) :=
    funext fun τ => petersson_slash_of_det_pos hW _ _ τ
  rw [petersson_eq_integral, petersson_eq_integral, hpt]
  exact (setIntegral_gammaFundamentalSet_comp_smul hneg hneg (frickeGL N)
    (fun γ hγ => exists_frickeGL_mul_eq N hγ) (fun δ hδ => exists_frickeGL_mul_eq' hδ)
    fun δ hδ τ => by
      rw [GammaFundamentalSet.smul_eq_mapGL_smul]
      exact SlashInvariantFormClass.petersson_smul (Subgroup.mem_map_of_mem _ hδ)).symm

-- `W_N` is self-adjoint on `S₂(Γ₀(N))`.
private lemma petersson_fricke_left [NeZero N] (f g : CuspForm (Gamma0 N) 2) :
    petersson (fricke N 2 f) g = petersson f (fricke N 2 g) := by
  calc petersson (fricke N 2 f) g
      = petersson (fricke N 2 f) (fricke N 2 (fricke N 2 g)) := by rw [fricke_fricke_two]
    _ = petersson f (fricke N 2 g) := petersson_fricke_fricke f _

/-! ### `W_N` on the old and new subspaces -/

-- `diag(d, 1) W_N = W_R diag(e, 1) · d` in `GL(2, ℝ)`, for `N = d R e`.
private lemma heckeDiagMatrix_mul_frickeGL_eq [NeZero N] {R d e : ℕ} [NeZero R] (hd : d ≠ 0)
    (he : e ≠ 0) (hN : N = d * R * e) :
    heckeDiagMatrix d * frickeGL N = frickeGL R * heckeDiagMatrix e *
      GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (d : ℝ) (Nat.cast_ne_zero.2 hd)) := by
  have hN' : (N : ℝ) = d * R * e := by exact_mod_cast hN
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, val_heckeDiagMatrix hd, val_frickeGL,
    val_frickeGL, val_heckeDiagMatrix he,
    show ((GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (d : ℝ) (Nat.cast_ne_zero.2 hd)) :
      GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.scalar (Fin 2) (d : ℝ) from rfl]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.natCast_apply]
  linear_combination hN'

-- `(g ∣ diag(d, 1)) ∣ W_N = d^(k-2) (g ∣ W_R) ∣ diag(e, 1)` for `N = d R e`.
private lemma fricke_rescaleLin [NeZero N] {k : ℤ} {R d e : ℕ} [NeZero R] (hd : d ≠ 0)
    (he : e ≠ 0) (hN : N = d * R * e) (h : d * R ∣ N) (h' : e * R ∣ N)
    (g : CuspForm (Gamma0 R) k) :
    fricke N k (rescaleLin h k g) = ((d : ℂ) ^ (k - 2)) • rescaleLin h' k (fricke R k g) := by
  apply DFunLike.coe_injective
  rw [FunLike.coe_smul]
  change (⇑g ∣[k] heckeDiagMatrix d) ∣[k] frickeGL N =
    (d : ℂ) ^ (k - 2) • ((⇑g ∣[k] frickeGL R) ∣[k] heckeDiagMatrix e)
  rw [← SlashAction.slash_mul, heckeDiagMatrix_mul_frickeGL_eq hd he hN, SlashAction.slash_mul,
    SlashAction.slash_mul, slash_scalar_natCast]

/-- **The Fricke operator preserves the old subspace.** Let `N ≥ 1` and let `k` be any weight. If a
cusp form `f` of weight `k` on `Γ₀(N)` lies in the old subspace of `S_k(Γ₀(N))`
(`CuspForm.oldSubmoduleGamma0`), then so does `W_N f = f ∣ₖ !![0, -1; N, 0]`
(`CuspForm.fricke`).

Source: A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970),
134–160, Lemma 26, p. 148, and (5.1) and (5.2), p. 149, for the action of each `W_q` on the
oldclasses, for cusp forms of weight `2k ≥ 2` (which they call weight `k`, p. 135) and `W_q` as in
(2.3), Lemma 9, p. 139. Lemma 26: for `g` on `Γ₀(m')`, `m' ∣ m`, `d ∣ (m/m')` and a prime
`q ∣ m` with `q^α ∥ m`, `q^(α-β) ∥ m'`, `q^γ ∥ d` and `γ ≤ β/2`,
`(g | A_d) | W_q = (g | W'_q) | A_{d'}` with `d' = q^(β-2γ) d`. For a newform `g` on `Γ₀(m')`,
pp. 148–149 give `(g | B_d) | W_q = λ'(q) q^(k(β-2γ)) g | B_{d'}` and
`(g | B_{d'}) | W_q = λ'(q) q^(k(2γ-β)) g | B_d`, whence the eigenforms of `W_q` in (5.1) and
(5.2). Lemma 22, p. 146: the oldforms span `C⁻(m)`; these are the members of the oldclasses
`{g | B_d}`, `g` a newform on `Γ₀(m')` for a proper divisor `m'` of `m` (p. 146); `C⁻(m)`, the
span of the `g_j | B_d` for the proper divisors `m'` of `m`, the `d ∣ (m/m')` and a basis `g_j`
of eigenforms of `⟨Γ₀(m'), k⟩₀` (p. 145), is the old subspace here. The composition over the
`W_q` into `W_N`, the passage from their stroke, which carries `(ad - bc)^k`, to Mathlib's
weight-`2k` slash, which carries `(ad - bc)^(2k-1)`, and the integral weights that are odd or at
most zero are derived here. No source cited here states this step. -/
theorem fricke_mem_oldSubmoduleGamma0 [NeZero N] {k : ℤ} {f : CuspForm (Gamma0 N) k}
    (hf : f ∈ oldSubmoduleGamma0 N k) : fricke N k f ∈ oldSubmoduleGamma0 N k := by
  have hle : oldSubmoduleGamma0 N k ≤ (oldSubmoduleGamma0 N k).comap (fricke N k) := by
    refine iSup_le fun R => iSup_le fun d => iSup_le fun h => iSup_le fun hR => ?_
    rintro _ ⟨g, rfl⟩
    have : NeZero R := ⟨fun h0 => NeZero.ne N (by simpa [h0] using h)⟩
    have hd : d ≠ 0 := fun h0 => NeZero.ne N (by simpa [h0] using h)
    obtain ⟨e, hN⟩ := id h
    have he : e ≠ 0 := fun h0 => NeZero.ne N (by simpa [h0] using hN)
    have h' : e * R ∣ N := ⟨d, by rw [hN]; ring⟩
    rw [Submodule.mem_comap, fricke_rescaleLin hd he hN h h']
    exact Submodule.smul_mem _ _ (rescaleLin_mem_oldSubmoduleGamma0 h' hR _)
  exact hle hf

/-- **The Fricke operator preserves the new subspace in weight two.** Let `N ≥ 1`. If a cusp form
`f` of weight `2` on `Γ₀(N)` lies in the new subspace of `S₂(Γ₀(N))`
(`CuspForm.newSubmoduleGamma0`: the forms Petersson-orthogonal to every old form), then so does
`W_N f = f ∣₂ !![0, -1; N, 0]` (`CuspForm.fricke`).

Source: H. Darmon, *Rational points on modular elliptic curves*, CBMS 101, AMS, 2004, author's
version, the sentence containing (2.12), pp. 17–18, which defines the involution `w_N` on
`S₂^new(N)`, the orthogonal complement of the oldforms for the Petersson product (p. 17). -/
theorem fricke_mem_newSubmoduleGamma0 [NeZero N] {f : CuspForm (Gamma0 N) 2}
    (hf : f ∈ newSubmoduleGamma0 N 2) : fricke N 2 f ∈ newSubmoduleGamma0 N 2 := fun h hh => by
  rw [← petersson_fricke_left]
  exact hf _ (fricke_mem_oldSubmoduleGamma0 hh)

/-- **The Hecke operators `T_ℓ`, `ℓ ∤ N`, preserve the new subspace in weight two.** Let `N ≥ 1` and
let `ℓ` be a prime not dividing `N`. If a cusp form `f` of weight `2` on `Γ₀(N)` lies in the new
subspace of `S₂(Γ₀(N))` (`CuspForm.newSubmoduleGamma0`: the forms Petersson-orthogonal to every old
form), then so does `T_ℓ f`, where `T_ℓ f = Σ_{j < ℓ} f ∣₂ !![1, j; 0, ℓ] + f ∣₂ diag(ℓ, 1)` is the
Hecke operator (`CuspForm.heckeTLin`).

Source: For preservation by `T_ℓ` away from the level see H. Darmon, *Rational points on modular
elliptic curves* (2004), author's version, §2.3, Corollary 2.9, p. 17.

Source: W. Stein, *Newforms
and Euler Products* (2003), §11.1, after Definition 11.1.6, p. 96, at trivial character and
weight two.

Source: M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Corollary 2.6, p. 3, for the `Γ₁(N)`
version.

Source: A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970),
134–160, p. 145, in the paragraph before Lemma 18: each `T_p` then also maps `C⁺(m)` into itself,
for the `T_p` with `(p, m) = 1`, where `C⁺(m)` is the orthogonal complement in `⟨Γ₀(m), k⟩₀` of the
space `C⁻(m)` spanned by the forms `g_j | B_d` (p. 145), the new subspace here; at their `k = 1`
(weight two, p. 135) their `T_p` ((3.1), p. 141) is the `T_ℓ` here. -/
theorem heckeTLin_mem_newSubmoduleGamma0 [NeZero N] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N)
    {f : CuspForm (Gamma0 N) 2} (hf : f ∈ newSubmoduleGamma0 N 2) :
    heckeTLin 2 hℓ hℓN f ∈ newSubmoduleGamma0 N 2 := fun h hh => by
  rw [← petersson_heckeTLin]
  exact hf _ (heckeTLin_mem_oldSubmoduleGamma0 hℓ hℓN hh)

end CuspForm

end
