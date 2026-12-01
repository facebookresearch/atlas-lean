/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.TraceFrickeHeckeU
public import MathlibExt.NumberTheory.ModularForms.TraceGamma0New
public import MathlibExt.NumberTheory.ModularForms.NewformHeckeUFrickeEigen
import MathlibExt.NumberTheory.ModularForms.NormalizedEigenform

/-!
# Hecke eigenvalues of a newform at primes dividing the level

Let `f = ∑ aₙ qⁿ` be a normalized newform of weight `2` on `Γ₀(N)` (`CuspForm.IsGamma0Newform`) and
`p` a prime dividing `N`, with `M = N / p`.

* The form `W_N f` is new, so its trace to level `M` vanishes
  (`CuspForm.trace_eq_zero_of_dvd_of_ne_of_mem_newSubmoduleGamma0`).
* If `p² ∣ N`, conjugating that trace by `W_M` gives `0 = U_p f = a_p f`: the first equality is
  `CuspForm.trace_fricke_slash_frickeGL_of_sq_dvd` applied to the vanishing trace, the second the
  eigenform equation. So `a_p = 0` (`CuspForm.IsGamma0Newform.qCoeff_eq_zero_of_sq_dvd`).
* If `p ∥ N`, it gives `U_p f + f ∣ W = 0` for an Atkin–Lehner datum `W`
  (`CuspForm.trace_fricke_slash_frickeGL_of_atkinLehnerDatum`), so `f ∣ W = -a_p f`
  (`CuspForm.IsGamma0Newform.alSlash_eq_neg_smul`). The square of the matrix `!![p a, b; N, p]` of
  `W` is `p` times a matrix of `Γ₀(N)`, so `f ∣ W ∣ W = f` and `a_p² = 1`
  (`CuspForm.IsGamma0Newform.qCoeff_eq_one_or_eq_neg_one_of_prime_of_dvd_of_not_sq_dvd`).

`CuspForm.IsGamma0Newform.qCoeff_of_prime_dvd` states both cases. In particular `a_p` is real and
`|a_p| ≤ 1`.

## References

* W. Stein, *Newforms and Euler Products*, Math 252 lecture notes (11/10/2003),
  Theorem 11.1.10(2)(b), p. 96 (statement only, printed for level `MN` and a character `ε` mod
  `MN/q`: `a_q = 0` if `q² ∣ MN`, and `a_q² = ε(q) q^{k-2}` if `q² ∤ MN`). The case here is `k = 2`
  with `ε` trivial.
* S. V. Deo and A. Medvedovsky, *Newforms mod p in squarefree level with applications to
  Monsky's Hecke-stable filtration*, arXiv:1808.04588v2 (2018), §3.3.1(1), p. 6: for a new
  eigenform of level `Nℓ` with `ℓ ∤ N`, `w_ℓ f = ε(f) f` with `ε(f) = ±1` and
  `a_ℓ(f) = -ε(f) ℓ^{(k-2)/2}` (statement, citing Atkin–Lehner).
-/

@[expose] public section

set_option autoImplicit false

open Matrix CongruenceSubgroup ModularForm ModularFormClass
open scoped MatrixGroups

namespace CuspForm

namespace IsGamma0Newform

variable {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}

-- A normalized newform has `a₁ = 1`, so `c • f = d • f` forces `c = d`.
private lemma scalar_eq_of_smul_eq_smul (hf : IsGamma0Newform f) {c d : ℂ} (h : c • f = d • f) :
    c = d := by
  have h1 := congrArg (fun F : CuspForm (Gamma0 N) 2 => qCoeff ⇑F 1) h
  simp only [qCoeff_smul, hf.2.1, mul_one] at h1
  exact h1

-- If `p² ∣ N` then `a_p = 0`.
theorem qCoeff_eq_zero_of_sq_dvd (hf : IsGamma0Newform f) {p : ℕ} (hp : p.Prime)
    (h2 : p ^ 2 ∣ N) : qCoeff ⇑f p = 0 := by
  obtain ⟨c, hc⟩ := h2
  have hNM : N = p * (p * c) := by rw [hc]; ring
  have hM0 : p * c ≠ 0 := fun h => NeZero.ne N (by rw [hNM, h, mul_zero])
  have : NeZero (p * c) := ⟨hM0⟩
  have hMN : p * c ≠ N := by
    rw [hNM]
    exact (lt_mul_left (Nat.pos_of_ne_zero hM0) hp.one_lt).ne
  have htr := trace_eq_zero_of_dvd_of_ne_of_mem_newSubmoduleGamma0 (Dvd.intro_left p hNM.symm) hMN
    (fricke_mem_newSubmoduleGamma0 hf.1)
  have key := trace_fricke_slash_frickeGL_of_sq_dvd hp hNM (dvd_mul_right p c) f
  rw [htr, FunLike.coe_zero, SlashAction.zero_slash, hf.heckeULin_eq_smul hp] at key
  refine hf.scalar_eq_of_smul_eq_smul (DFunLike.coe_injective ?_)
  rw [← key, zero_smul, FunLike.coe_zero]

-- For an Atkin–Lehner datum `W` at `p`, `f ∣ W = -a_p f`.
theorem alSlash_eq_neg_smul (hf : IsGamma0Newform f) {p : ℕ} (hp : p.Prime)
    (W : AtkinLehnerDatum N p) : alSlash W 2 ⇑f = -qCoeff ⇑f p • ⇑f := by
  have hR0 : W.R ≠ 0 := fun h => NeZero.ne N (by rw [W.hM, h, mul_zero])
  have : NeZero W.R := ⟨hR0⟩
  have hRN : W.R ≠ N := fun h => by
    have h' : W.R = p * W.R := h.trans W.hM
    have := hp.one_lt
    nlinarith [Nat.pos_of_ne_zero hR0]
  have htr := trace_eq_zero_of_dvd_of_ne_of_mem_newSubmoduleGamma0 (Dvd.intro_left p W.hM.symm)
    hRN (fricke_mem_newSubmoduleGamma0 hf.1)
  have key := trace_fricke_slash_frickeGL_of_atkinLehnerDatum hp W f
  rw [htr, FunLike.coe_zero, SlashAction.zero_slash, hf.heckeULin_eq_smul hp,
    FunLike.coe_smul] at key
  rw [neg_smul]
  exact (neg_eq_of_add_eq_zero_right key.symm).symm

-- `!![p a, b; N, p]² = p · γ₀` with `γ₀ = !![p a² + M b, b (a + 1); N (a + 1), M b + p]`.
def alSqSL {p : ℕ} (W : AtkinLehnerDatum N p) : SL(2, ℤ) :=
  ⟨!![(p : ℤ) * W.a ^ 2 + W.R * W.b, W.b * (W.a + 1); (p : ℤ) * W.R * (W.a + 1),
      (W.R : ℤ) * W.b + p],
    by rw [det_fin_two_of]; linear_combination ((p : ℤ) * W.a - W.R * W.b + 1) * W.bezout⟩

omit [NeZero N] in
private lemma coe_alSqSL {p : ℕ} (W : AtkinLehnerDatum N p) :
    ((alSqSL W : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(p : ℤ) * W.a ^ 2 + W.R * W.b, W.b * (W.a + 1); (p : ℤ) * W.R * (W.a + 1),
        (W.R : ℤ) * W.b + p] := rfl

omit [NeZero N] in
-- `γ₀ = alSqSL W` lies in `Γ₀(N)`: its bottom-left entry is `N (a + 1)`.
lemma alSqSL_mem {p : ℕ} (W : AtkinLehnerDatum N p) : alSqSL W ∈ Gamma0 N := by
  have hNZ : (N : ℤ) = p * W.R := by exact_mod_cast W.hM
  refine Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ?_)
  rw [coe_alSqSL, hNZ]
  exact ⟨W.a + 1, rfl⟩

-- In `GL₂(ℝ)`, the square of the matrix of `W` is `γ₀ = alSqSL W` times the scalar `p`.
lemma alGL_mul_alGL {p : ℕ} (hp0 : (p : ℝ) ≠ 0) (W : AtkinLehnerDatum N p) :
    W.alGL * W.alGL =
      SpecialLinearGroup.mapGL ℝ (alSqSL W) *
        GeneralLinearGroup.scalar (Fin 2) (Units.mk0 _ hp0) := by
  ext a b
  rw [Units.val_mul, Units.val_mul, AtkinLehnerDatum.alGL_coe, AtkinLehnerDatum.mat.eq_1,
    SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe, coe_alSqSL,
    show ((GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (p : ℝ) hp0) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = Matrix.scalar (Fin 2) (p : ℝ) from rfl]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.natCast_apply] <;> ring

-- `W_p` is an involution on `S₂(Γ₀(N))`.
private lemma alSlash_alSlash {p : ℕ} (hp : p.Prime) (W : AtkinLehnerDatum N p)
    (g : CuspForm (Gamma0 N) 2) : alSlash W 2 (alSlash W 2 ⇑g) = ⇑g := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [alSlash_def, alSlash_def, ← SlashAction.slash_mul, alGL_mul_alGL hp0 W,
    SlashAction.slash_mul, slash_scalar_natCast,
    SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem _ (alSqSL_mem W)),
    sub_self, zpow_zero, one_smul]

-- If `p ∥ N` then `a_p = ±1`, given an Atkin–Lehner datum at `p`.
private lemma qCoeff_eq_one_or_eq_neg_one_of_atkinLehnerDatum (hf : IsGamma0Newform f) {p : ℕ}
    (hp : p.Prime) (W : AtkinLehnerDatum N p) : qCoeff ⇑f p = 1 ∨ qCoeff ⇑f p = -1 := by
  have hdet : 0 < (GeneralLinearGroup.det W.alGL : ℝ) := by
    rw [AtkinLehnerDatum.val_det_alGL]
    exact_mod_cast hp.pos
  have h2 := alSlash_alSlash hp W f
  rw [hf.alSlash_eq_neg_smul hp W, alSlash_def, smul_slash, ← alSlash_def,
    hf.alSlash_eq_neg_smul hp W] at h2
  simp only [UpperHalfPlane.σ, hdet, ↓reduceIte, ContinuousAlgEquiv.refl_apply, smul_smul] at h2
  have h3 : (-qCoeff ⇑f p * -qCoeff ⇑f p) • f = (1 : ℂ) • f :=
    DFunLike.coe_injective (by rw [FunLike.coe_smul, h2, one_smul])
  rw [← mul_self_eq_one_iff, ← neg_mul_neg]
  exact hf.scalar_eq_of_smul_eq_smul h3

-- An Atkin–Lehner datum at `p` exists when `p ∥ N`.
omit [NeZero N] in
private lemma nonempty_atkinLehnerDatum {p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (h2 : ¬ p ^ 2 ∣ N) : Nonempty (AtkinLehnerDatum N p) := by
  obtain ⟨R, hR⟩ := hpN
  have hcop : p.Coprime R := (Nat.Prime.coprime_iff_not_dvd hp).2 fun ⟨c, hc⟩ =>
    h2 ⟨c, by rw [hR, hc]; ring⟩
  obtain ⟨u, v, huv⟩ := Nat.Coprime.isCoprime hcop
  exact ⟨⟨R, hR, u, -v, by linear_combination huv⟩⟩

-- If `p ∥ N` then `a_p = ±1`.
theorem qCoeff_eq_one_or_eq_neg_one_of_prime_of_dvd_of_not_sq_dvd (hf : IsGamma0Newform f)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) (h2 : ¬ p ^ 2 ∣ N) :
    qCoeff ⇑f p = 1 ∨ qCoeff ⇑f p = -1 :=
  hf.qCoeff_eq_one_or_eq_neg_one_of_atkinLehnerDatum hp
    (nonempty_atkinLehnerDatum hp hpN h2).some

/-- **Hecke eigenvalues of a newform at primes dividing the level.** Let `f = ∑ aₙ qⁿ` be a
normalized newform of weight `2` and level `N`, and let `p` be a prime dividing `N`. If `p² ∣ N`
then `a_p = 0`. If `p ∥ N` then `a_p ∈ {1, -1}`; more precisely `a_p = -w_p`, where `w_p ∈ {±1}` is
the eigenvalue of the Atkin–Lehner involution `W_p` on `f`.

Here `f` is a `CuspForm.IsGamma0Newform` on `Γ₀(N)`, `aₙ` is `ModularFormClass.qCoeff f n`, and
`p ∥ N` is `¬ p ^ 2 ∣ N`. `W_p` is the slash `ModularForm.alSlash W 2` by the matrix
`!![p a, b; N, p]` of an Atkin–Lehner datum `W : ModularForm.AtkinLehnerDatum N p`, with
`p a - (N / p) b = 1`, and the statement holds for each such datum. That a datum exists when
`p ∥ N` is not part of this statement. -/
theorem qCoeff_of_prime_dvd (hf : IsGamma0Newform f) {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
    (p ^ 2 ∣ N → qCoeff ⇑f p = 0) ∧
      (¬ p ^ 2 ∣ N → (qCoeff ⇑f p = 1 ∨ qCoeff ⇑f p = -1) ∧
        ∀ W : AtkinLehnerDatum N p, ∃ w : ℂ, (w = 1 ∨ w = -1) ∧
          alSlash W 2 ⇑f = w • ⇑f ∧ qCoeff ⇑f p = -w) :=
  ⟨hf.qCoeff_eq_zero_of_sq_dvd hp, fun h2 =>
    ⟨hf.qCoeff_eq_one_or_eq_neg_one_of_prime_of_dvd_of_not_sq_dvd hp hpN h2, fun W =>
    ⟨-qCoeff ⇑f p, (hf.qCoeff_eq_one_or_eq_neg_one_of_atkinLehnerDatum hp W).symm.imp
      (fun h => by rw [h, neg_neg]) (fun h => by rw [h]),
      hf.alSlash_eq_neg_smul hp W, (neg_neg _).symm⟩⟩⟩

-- `a_p ∈ {0, 1, -1}` for `p ∣ N`.
private lemma qCoeff_eq_zero_or_one_or_neg_one (hf : IsGamma0Newform f) {p : ℕ} (hp : p.Prime)
    (hpN : p ∣ N) : qCoeff ⇑f p = 0 ∨ qCoeff ⇑f p = 1 ∨ qCoeff ⇑f p = -1 := by
  by_cases h2 : p ^ 2 ∣ N
  · exact Or.inl (hf.qCoeff_eq_zero_of_sq_dvd hp h2)
  · exact Or.inr (hf.qCoeff_eq_one_or_eq_neg_one_of_prime_of_dvd_of_not_sq_dvd hp hpN h2)

-- The `q`-coefficients at primes dividing the level are real.
open UpperHalfPlane in
theorem starRingEnd_qExpansion_coeff_of_dvd (hf : IsGamma0Newform f) :
    ∀ p, p.Prime → p ∣ N →
      starRingEnd ℂ ((qExpansion 1 f).coeff p) = (qExpansion 1 f).coeff p := by
  intro p hp hpN
  change starRingEnd ℂ (qCoeff ⇑f p) = qCoeff ⇑f p
  rcases hf.qCoeff_eq_zero_or_one_or_neg_one hp hpN with h | h | h <;> rw [h] <;> simp

-- The `q`-coefficients at primes dividing the level have absolute value at most `1`.
open UpperHalfPlane in
theorem norm_qExpansion_coeff_le_one_of_dvd (hf : IsGamma0Newform f) :
    ∀ p, p.Prime → p ∣ N → ‖(qExpansion 1 f).coeff p‖ ≤ 1 := by
  intro p hp hpN
  change ‖qCoeff ⇑f p‖ ≤ 1
  rcases hf.qCoeff_eq_zero_or_one_or_neg_one hp hpN with h | h | h <;> rw [h] <;> simp

end IsGamma0Newform

end CuspForm

end
