/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.JExpansion
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import MathlibExt.NumberTheory.ModularForms.HeckeEigenform
import MathlibExt.NumberTheory.ModularForms.HeckeRecurrenceMultiplicative
import MathlibExt.NumberTheory.ModularForms.HeckeMultiplicative
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Tactic

/-!
# The Dirichlet inverse of Ramanujan's tau function

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §5, Proposition 5.1 and Example 5.7.
-/
open UpperHalfPlane Matrix PowerSeries Finset
open scoped MatrixGroups ModularForm
namespace ArithmeticFunction
private noncomputable abbrev series :=
  PowerSeries.X * ModularCurve.dedekindEtaUnit

private noncomputable def tau : ArithmeticFunction ℤ :=
  ⟨fun n => coeff n series, by simp [series]⟩

private lemma coef (n : ℕ) :
    (tau n : ℂ) = (qExpansion 1 ModularForm.discriminant).coeff n := by
  rw [ModularCurve.qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit, coeff_map]; rfl

private lemma t1 : tau 1 = 1 := by
  apply Int.cast_injective (α := ℂ)
  rw [coef, Int.cast_one]; exact ModularForm.discriminant_qExpansion_coeff_one

private lemma recTau (p n : ℕ) (hp : p.Prime) :
    tau (p * n) = tau p * tau n - (p : ℤ) ^ 11 * (if p ∣ n then tau (n / p) else 0) := by
  have g0 : (CongruenceSubgroup.Gamma0 1 : Subgroup SL(2, ℤ)) = ⊤ := by
    ext A
    simp [CongruenceSubgroup.Gamma0_mem, eq_iff_true_of_subsingleton]
  have G :
    ((CongruenceSubgroup.Gamma0 1 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ :=
    by rw [g0]; ext x; simp [Subgroup.mem_map, MonoidHom.mem_range]
  let cast {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (e : Γ = Γ') (f : CuspForm Γ 12) :
    CuspForm Γ' 12 := e ▸ f
  have funCast {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (e : Γ = Γ') (f : CuspForm Γ 12) :
    ⇑(cast e f) = ⇑f := by subst Γ'; rfl
  let d := cast G.symm CuspForm.discriminant
  have hd : ⇑d = ModularForm.discriminant := funCast ..
  let T := CuspForm.heckeTLin 12 hp hp.not_dvd_one d
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (cast G T)
  have eig :
    ModularForm.heckeT 12 p ModularForm.discriminant = c • ModularForm.discriminant := by
    have e := congrArg (fun f : CuspForm 𝒮ℒ 12 => ⇑f) hc; rw [funCast] at e
    simpa only [T, CuspForm.coe_heckeTLin_apply, hd, FunLike.coe_smul,
      CuspForm.coe_discriminant] using e.symm
  have eq :=
    (ModularFormClass.heckeT_eq_smul_iff d
          (CongruenceSubgroup.one_mem_strictPeriods_Gamma0 1) hp.ne_zero c).mp
      (by simpa only [hd] using eig)
  have qt (j : ℕ) : ModularFormClass.qCoeff d j = (tau j : ℂ) := by
    rw [hd]
    exact (coef j).symm
  have first := eq 1
  rw [ModularForm.coeffHeckeT, ite_eq_right hp.not_dvd_one, qt, qt, t1] at first
  simp only [one_mul, add_zero, Int.cast_one, mul_one] at first; have e := eq n
  simp only [ModularForm.coeffHeckeT, qt, ← first] at e; rw [Nat.mul_comm n p] at e
  by_cases div : p ∣ n
  · simp only [div, ↓reduceIte, Int.reduceSub, zpow_ofNat] at e ⊢
    apply Int.cast_injective (α := ℂ); push_cast; linear_combination e
  · simp only [div, ↓reduceIte, add_zero, mul_zero, sub_zero] at e ⊢
    apply Int.cast_injective (α := ℂ); push_cast; linear_combination e

private lemma tm : tau.IsMultiplicative :=
  ⟨t1, fun h => MetaMathlibExt.HeckeRecursion.mul_of_coprime t1 recTau h⟩

private noncomputable abbrev pol (p : ℕ) : PowerSeries ℤ :=
  1 - C (tau p) * X + C ((p : ℤ) ^ 11) * X ^ 2

private noncomputable abbrev localB (p i : ℕ) :=
  coeff i (pol p)

private lemma loc (p i : ℕ) :
    localB p i =
      if i = 0 then 1 else if i = 1 then -tau p else if i = 2 then (p : ℤ) ^ 11 else 0 := by
  classical
    simp only [localB, pol, map_add, map_sub, coeff_one, coeff_C_mul, coeff_X,
    coeff_X_pow]
  split_ifs <;> simp_all

private noncomputable abbrev B :=
  ofPrimePowerValues localB

private lemma bm : B.IsMultiplicative :=
  isMultiplicative_ofPrimePowerValues _

private lemma bp {p : ℕ} (pr : p.Prime) (i : ℕ) : B (p ^ i) = localB p i := by
  by_cases z : i = 0
  · simp [z, bm.map_one, loc]
  · exact ofPrimePowerValues_prime_pow _ pr z

private lemma conv : tau * B = 1 := by
  apply ((tm.mul bm).eq_iff_eq_on_prime_powers _ _ isMultiplicative_one).mpr
  intro p i hp
  have e := congrArg (coeff i) (MetaMathlibExt.HeckeRecursion.mk_pow_mul t1 recTau hp)
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => coeff u (PowerSeries.mk (fun r => tau (p ^ r))) * coeff v (pol p)),
    coeff_one] at e
  simp only [coeff_mk] at e
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => tau a * B b),
    Nat.divisors_prime_pow hp i, Finset.sum_map]
  calc
    _ = ∑ j ∈ range (i + 1), tau (p ^ j) * localB p (i - j) := by
      apply sum_congr rfl
      intro j hj; change tau (p ^ j) * B (p ^ i / p ^ j) = _
      rw [Nat.pow_div (mem_range_succ_iff.mp hj) hp.pos, bp hp]
    _ = _ := by
      rw [e, ArithmeticFunction.one_apply]
      cases i with
      | zero => simp
      | succ k => simp [hp.ne_one]

private lemma cube {p n : ℕ} (pr : p.Prime) (h : p ^ 3 ∣ n) : B n = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  have k := (pr.pow_dvd_iff_le_factorization hn).mp h
  rw [bm.multiplicative_factorization B hn]; apply prod_eq_zero (i := p)
  · exact Finsupp.mem_support_iff.mpr (by omega)
  · change B (p ^ n.factorization p) = 0; rw [bp pr, loc]; split_ifs <;> omega

private lemma sf (r s : ℕ) (rr : Squarefree r) (ss : Squarefree s) (co : r.Coprime s) :
    B (r * s ^ 2) = moebius r * tau r * (s : ℤ) ^ 11 := by
  rw [bm.map_mul_of_coprime (co.pow_right 2)]
  have h (p : ℕ) (pr : p.Prime) : B p = moebius p * tau p := by
    rw [← pow_one p, bp pr, loc, pow_one, moebius_apply_prime pr]; norm_num
  have r1 : B r = moebius r * tau r := by
    rw [← bm.prod_primeFactors rr, ← isMultiplicative_moebius.prod_primeFactors rr, ←
      tm.prod_primeFactors rr, ← prod_mul_distrib]
    exact prod_congr rfl fun p hp => h p (Nat.prime_of_mem_primeFactors hp)
  have ssq : s ^ 2 = ∏ p ∈ s.primeFactors, p ^ 2 := by
    rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree ss]
  have sc : ∀ i ∈ s.primeFactors, ∀ j ∈ s.primeFactors, i ≠ j → (i ^ 2).Coprime (j ^ 2) := by
    intro i hi j hj ne
    exact
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
                  (Nat.prime_of_mem_primeFactors hj)).mpr
              ne).pow_left
          2 |>.pow_right
        2
  rw [r1, ssq, bm.map_prod]
  · congr 1
    calc
      _ = ∏ p ∈ s.primeFactors, (p : ℤ) ^ 11 := by
        apply prod_congr rfl; intro p hp
        rw [bp (Nat.prime_of_mem_primeFactors hp), loc]; norm_num
      _ = _ := by
        rw [Finset.prod_pow, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ss]
  · exact fun i hi j hj ne => sc i hi j hj ne

/-- **The Dirichlet inverse of the coefficients of the normalized discriminant.**
Let $b$ be the Dirichlet inverse of $\tau$. Its Euler factor at $p$ is $1-\tau(p)p^{-s}+p^{11-2s}$,
so $b$ is multiplicative with $b(p)=-\tau(p)$, $b(p^2)=p^{11}$ and $b(n)=0$ whenever a prime cube
divides $n$. For coprime squarefree $r,s$, $b(rs^2)=\mu(r)\tau(r)s^{11}$. No nonvanishing assertion
at cube-free indices is needed.

Source: J. S. Milne, [*Modular Functions and Modular
Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §5, Proposition 5.1, p. 67
and Example 5.7, p. 69. The global inverse formula is derived from these Euler factors.
-/
public theorem ramanujan_tau_dirichlet_inverse_on_cube_free_indices :
    let Δ : PowerSeries ℤ := PowerSeries.X * ModularCurve.dedekindEtaUnit
    ∃ t b : ArithmeticFunction ℤ,
      (∀ n,
          t n = Δ.coeff n ∧ (t n : ℂ) = (qExpansion 1 ModularForm.discriminant).coeff n) ∧
        t * b = 1 ∧
          b.IsMultiplicative ∧
            (∀ p : ℕ,
                p.Prime →
                  b p = -t p ∧
                    b (p ^ 2) = (p : ℤ) ^ 11 ∧
                      (PowerSeries.mk (fun e => t (p ^ e))) *
                          (1 - C (t p) * X + C ((p : ℤ) ^ 11) * X ^ 2) =
                        1) ∧
              (∀ p n : ℕ, p.Prime → p ^ 3 ∣ n → b n = 0) ∧
                (∀ r s : ℕ,
                    Squarefree r →
                      Squarefree s →
                        r.Coprime s → b (r * s ^ 2) = moebius r * t r * (s : ℤ) ^ 11) ∧
                  ∀ b' : ArithmeticFunction ℤ, t * b' = 1 → b' = b := by
  intro Δ
  refine ⟨tau, B, fun n => ⟨rfl, coef n⟩, conv, bm, ?_, fun _ _ hp h => cube hp h, sf, ?_⟩
  · intro p hp; refine ⟨?_, ?_, MetaMathlibExt.HeckeRecursion.mk_pow_mul t1 recTau hp⟩
    · simpa [loc] using bp hp 1
    · simpa [loc] using bp hp 2
  · intro b' hb
    calc
      b' = b' * (tau * B) := by rw [conv, mul_one]
      _ = B := by rw [← mul_assoc, mul_comm b' tau, hb, one_mul]


end ArithmeticFunction
