/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinHecke
public import MathlibExt.NumberTheory.ModularForms.EigenformWith
public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon

/-!
# The decomposition into cusp forms and Eisenstein series

* `MetaMathlibExt.EisensteinBasis`: the decomposition of the forms of type `(k, ε)` into cusp forms
  and the coefficient sequences `EisData.coeff`, as an explicit hypothesis on `q`-coefficients.
* `MetaMathlibExt.EisensteinBasis.EisData.isHeckeRec`: the sequences `EisData.coeff` satisfy the
  Hecke recurrence at the primes `p ∤ N`, with eigenvalue `ψ(p) + φ(p) p^{k-1}` (`k - 1` the
  truncated subtraction of natural numbers).
* `MetaMathlibExt.EisensteinBasis.eq_zero_of_qCoeff_eq_zero`: a form of nonzero weight whose
  coefficients `a_n`, `n ≥ 1`, vanish is `0`.
-/

@[expose] public section
open CongruenceSubgroup ModularFormClass UpperHalfPlane MetaMathlibExt.HeckeMultiplicative
  MetaMathlibExt.EisensteinHecke
open scoped MatrixGroups

namespace MetaMathlibExt.EisensteinBasis

/-- **Index data of a coefficient sequence of Eisenstein type** for a Dirichlet character `ε` mod
`N`: Dirichlet characters `ψ` mod `u` and `φ` mod `v` with `u ∣ N` and `v ∣ N`, not necessarily
primitive, such that `ψ φ = ε` as characters mod `N`; a factor `t ∣ N`; and a flag `e2` choosing the
second of the two sequences of `EisData.coeff`. The flag is chosen freely, the product `u v t`
need not divide `N`, and the weight is not part of the data.

These data are wider than the indices of Stein's basis (§5.3, Theorems 5.8 and 5.9, p. 88), which
are described here in weight `k ≥ 2` only (in weight `1`, the pairs `(ψ, φ)` and `(φ, ψ)` give the
same positive coefficients). There `t` is a positive integer, `ψ` and `φ` are primitive of
conductors `u` and `v`, `ψ φ = ε`, `ψ(-1) φ(-1) = (-1)^k`, and `u v t ∣ N`; the basis vector is the
dilation `E_{k,ψ,φ}(q^t)` (the sequence with `e2 = false`), except in weight `2` with `ψ = φ = 1`,
where it is `E_2(q) - t E_2(q^t)` with `t > 1` (the sequence with `e2 = true`). Here the data need
not come from a modular form of level `N`: at level `5`, weight `3` and trivial characters, `t = 1`
and `e2 = false` give a sequence with first coefficient `1`, although a form of odd weight and
trivial character on `Γ₀(5)` vanishes; and `e2 = true` with `t = 1` gives the zero sequence, which
is not a basis vector. -/
structure EisData (N : ℕ) (ε : DirichletCharacter ℂ N) where
  u : ℕ
  v : ℕ
  t : ℕ
  ψ : DirichletCharacter ℂ u
  φ : DirichletCharacter ℂ v
  hu : u ∣ N
  hv : v ∣ N
  ht : t ∣ N
  mul_eq : ψ.changeLevel hu * φ.changeLevel hv = ε
  e2 : Bool

variable {N : ℕ} {ε : DirichletCharacter ℂ N}

/-- **The coefficient sequence of the data `D` in weight `k`.** With
`σ(n) = EisensteinSeries.sigmaChar (k - 1) ψ φ n`, the twisted divisor sum
`∑_{d ∣ n} ψ(n/d) φ(d) d^{k-1}` (`k - 1` the truncated subtraction of natural numbers, so the
exponent is `max(k - 1, 0)`), it is `n ↦ σ(n/t)`, zero unless `t ∣ n`, when `e2` is false, and
`n ↦ σ(n) - t σ(n/t)`, the second term zero unless `t ∣ n`, when `e2` is true. For `k ≥ 1`, `σ(n)`
is given by the formula of Stein's (5.3.1) (§5.3, p. 88) for the coefficient of `q^n`, `n ≥ 1`, in
`E_{k,ψ,φ}(q)`. For the data of Stein's basis in weight `k ≥ 2` (see `EisData`), the sequence with
`e2 = false` is that of the dilation `E_{k,ψ,φ}(q^t)`, and the sequence with `e2 = true`, used
there only in weight `2` with `ψ = φ = 1` and `t > 1`, is that of `E_2(q) - t E_2(q^t)`; the
definition does not ask for this. -/
noncomputable def EisData.coeff (D : EisData N ε) (k n : ℕ) : ℂ :=
  if D.e2 then EisensteinSeries.sigmaChar (k - 1) D.ψ D.φ n -
      D.t * (if D.t ∣ n then EisensteinSeries.sigmaChar (k - 1) D.ψ D.φ (n / D.t) else 0)
  else if D.t ∣ n then EisensteinSeries.sigmaChar (k - 1) D.ψ D.φ (n / D.t) else 0

/-- The number `ψ(p) + φ(p) p^{k-1}`, with `k - 1` the truncated subtraction of natural numbers.
At a prime `p ∤ N` it is the eigenvalue of the Hecke recurrence of `EisData.coeff`
(`EisData.isHeckeRec`). -/
noncomputable def EisData.eigenvalue (D : EisData N ε) (k p : ℕ) : ℂ :=
  D.ψ (p : ZMod D.u) + D.φ (p : ZMod D.v) * (p : ℂ) ^ (k - 1)

/-- **The decomposition of the forms of type `(k, ε)` into cusp forms and coefficient sequences of
Eisenstein type**, as an explicit hypothesis, stated on `q`-coefficients. For `N ≥ 1`, a weight
`k : ℕ` and a Dirichlet character `ε` mod `N`:

1. every form `f` of type `(k, ε)` on `Γ₀(N)` is a cusp form `g` of type `(k, ε)` plus a finite
   combination of the sequences `EisData.coeff` on the positive coefficients: for `n ≥ 1`,
   `a_n(f) = a_n(g) + ∑_i y_i c_i(n)`, where each `c_i` is `n ↦ σ^{ψ,φ}_{k-1}(n/t)` (zero unless
   `t ∣ n`) or `n ↦ σ^{ψ,φ}_{k-1}(n) - t σ^{ψ,φ}_{k-1}(n/t)`, with
   `σ^{ψ,φ}_{k-1}(n) = ∑_{d ∣ n} ψ(n/d) φ(d) d^{max(k-1, 0)}`, for Dirichlet characters `ψ` mod `u`
   and `φ` mod `v` with `u ∣ N` and `v ∣ N`, not necessarily primitive, such that `ψ φ = ε` mod
   `N`, a factor `t ∣ N`, and either of the two sequences, freely chosen (`EisData`); the product
   `u v t` need not divide `N`;
2. the sum is direct: a cusp form of type `(k, ε)` whose positive coefficients are such a
   combination is `0`.

The proposition is stated for every `k : ℕ`. It asks for spanning by this family on the positive
coefficients and for a trivial intersection with the cusp forms; it does not ask that the sequences
be coefficients of modular forms, nor that they form a basis. As background: for `k ≥ 2`, Stein's
Theorems 5.8 and 5.9 (§5.3, p. 88) give a basis of `E_k(N, ε)` by the series `E_{k,ψ,φ}(q^t)` with
`ψ` and `φ` primitive of conductors `u` and `v`, `ψ φ = ε`, `ψ(-1) φ(-1) = (-1)^k`, `t ≥ 1` and
`u v t ∣ N`, except that in weight `2` with `ψ = φ = 1` the series are `E_2(q) - t E_2(q^t)` with
`t > 1` and `t ∣ N`. Their positive coefficients are the sequences above with `e2 = false`, and, in
that one case, with `e2 = true`. That the cusp forms of type `(k, ε)` are stable under the `T_p`,
`p ∤ N`, is not part of the hypothesis: it is `CuspForm.hasNebentypus_heckeT_and_qCoeff`.

Source: W. Stein, *Modular Forms, a Computational Approach*, Graduate Studies in Mathematics 79,
AMS (2007), author's copy <https://wstein.org/books/modform/stein-modform.pdf>: §5.1, p. 83, for
the decomposition as modules over the Hecke algebra, and §5.3, Theorems 5.8 and 5.9, p. 88, for the
basis; P. Deligne and
J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
§1.9, p. 510. -/
def _root_.MetaMathlibExt.EisensteinBasis (k : ℕ) (N : ℕ) [NeZero N]
    (ε : DirichletCharacter ℂ N) : Prop :=
  (∀ f : ModularForm (Gamma1 N) k, ModularForm.HasNebentypus ε f →
    ∃ (g : CuspForm (Gamma1 N) k) (m : ℕ) (D : Fin m → EisData N ε) (y : Fin m → ℂ),
      CuspForm.HasNebentypus ε g ∧
        ∀ n, n ≠ 0 → qCoeff f n = qCoeff g n + ∑ i, y i * (D i).coeff k n) ∧
  (∀ (g : CuspForm (Gamma1 N) k) (m : ℕ) (D : Fin m → EisData N ε) (y : Fin m → ℂ),
    CuspForm.HasNebentypus ε g → (∀ n, n ≠ 0 → qCoeff g n = ∑ i, y i * (D i).coeff k n) →
      ⇑g = 0)

-- `ε(p) = ψ(p) φ(p)` at primes `p ∤ N`.
theorem EisData.eps_eq (D : EisData N ε) {p : ℕ} (hp : p.Prime) (hpN : ¬p ∣ N) [NeZero N] :
    ε (p : ZMod N) = D.ψ (p : ZMod D.u) * D.φ (p : ZMod D.v) := by
  have hu : IsUnit (p : ZMod N) :=
    (ZMod.isUnit_iff_coprime p N).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  have h := congrArg (fun χ : DirichletCharacter ℂ N => χ (hu.unit : ZMod N)) D.mul_eq
  rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, IsUnit.unit_spec, ZMod.cast_natCast D.hu,
    ZMod.cast_natCast D.hv] at h
  exact h.symm

/-- The sequence `c = EisData.coeff D k` satisfies the Hecke recurrence of type `(k, ε)` at every
prime `p ∤ N`: for every `n`,
`c(pn) + ε(p) p^{k-1} c(n/p) = (ψ(p) + φ(p) p^{k-1}) c(n)`, with `c(n/p) = 0` when `p ∤ n` and
`k - 1` the truncated subtraction of natural numbers. -/
theorem EisData.isHeckeRec [NeZero N] (D : EisData N ε) (k : ℕ) :
    IsHeckeRec (D.eigenvalue k) (fun p => ε (p : ZMod N) * (p : ℂ) ^ (k - 1)) N
      (D.coeff k) := by
  have hbase : IsHeckeRec (D.eigenvalue k) (fun p => ε (p : ZMod N) * (p : ℂ) ^ (k - 1)) N
      (EisensteinSeries.sigmaChar (k - 1) D.ψ D.φ) := fun p hp hpN n => by
    have h := isHeckeRec_sigmaChar (k := k) (ψ := D.ψ) (φ := D.φ) N p hp hpN n
    dsimp only at h ⊢
    rw [EisData.eigenvalue, D.eps_eq hp hpN]
    linear_combination h
  have hr := isHeckeRec_raise D.ht hbase
  rcases hD : D.e2 with _ | _
  · have : D.coeff k = fun n =>
        if D.t ∣ n then EisensteinSeries.sigmaChar (k - 1) D.ψ D.φ (n / D.t) else 0 := by
      funext n; simp [EisData.coeff, hD]
    rw [this]; exact hr
  · have : D.coeff k = EisensteinSeries.sigmaChar (k - 1) D.ψ D.φ +
        (-(D.t : ℂ)) • fun n =>
          if D.t ∣ n then EisensteinSeries.sigmaChar (k - 1) D.ψ D.φ (n / D.t) else 0 := by
      funext n; simp [EisData.coeff, hD, sub_eq_add_neg]
    rw [this]; exact isHeckeRec_add hbase (isHeckeRec_smul _ hr)

/-- A form of nonzero weight `k` on `Γ₁(N)` whose `q`-coefficients `a_n`, `n ≥ 1`, vanish is
`0`. -/
theorem eq_zero_of_qCoeff_eq_zero [NeZero N] {k : ℤ} (hk : k ≠ 0)
    (f : ModularForm (Gamma1 N) k) (hf : ∀ n, n ≠ 0 → qCoeff f n = 0) : ⇑f = 0 := by
  have h1 : (1 : ℝ) ∈ ((Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples 1
  have hconst : ∀ τ, f τ = qCoeff f 0 := fun τ => by
    have hs := ModularForm.hasSum_qExpansion f one_pos h1 τ
    refine hs.unique ?_
    convert hasSum_single (f := fun m => (PowerSeries.coeff m) (qExpansion 1 ⇑f) *
      Function.Periodic.qParam 1 ↑τ ^ m) 0 (fun m hm => by
        rw [show (PowerSeries.coeff m) (qExpansion 1 ⇑f) = qCoeff f m from rfl, hf m hm,
          zero_mul]) using 1
    simp [qCoeff]
  set γ : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hγ : γ ∈ Gamma1 N := by
    rw [Gamma1_mem]; simp [γ]
  set τ : ℍ := UpperHalfPlane.I
  have h := SlashInvariantForm.slash_action_eqn_SL'' f hγ τ
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) (τ : ℂ) = N * Complex.I + 1 := by
    have e10 : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = N := rfl
    have e11 : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 1 := rfl
    have h0 : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) (τ : ℂ) =
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℂ) * (τ : ℂ) +
          (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℂ) := by
      simp [UpperHalfPlane.denom]
    rw [h0, e10, e11]
    simp [τ]
  rw [hden, hconst, hconst] at h
  have hne : (N * Complex.I + 1 : ℂ) ^ k ≠ 1 := by
    intro h'
    have := congrArg norm h'
    rw [norm_zpow, norm_one] at this
    have hgt : 1 < ‖(N * Complex.I + 1 : ℂ)‖ := by
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.I_re, mul_zero,
        Complex.natCast_im, Complex.I_im, mul_one, sub_zero, Complex.one_re, Complex.add_im,
        Complex.mul_im, add_zero, Complex.one_im, zero_add]
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
      nlinarith
    rcases lt_or_gt_of_ne hk with hk | hk
    · exact absurd this (ne_of_lt (zpow_lt_one_of_neg₀ hgt hk))
    · exact absurd this (ne_of_gt (one_lt_zpow₀ hgt hk))
  have h0 : qCoeff f 0 = 0 := by
    have : (1 - (N * Complex.I + 1 : ℂ) ^ k) * qCoeff f 0 = 0 := by
      rw [sub_mul, one_mul, ← h, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))
  funext τ
  rw [hconst, h0, Pi.zero_apply]

end MetaMathlibExt.EisensteinBasis
