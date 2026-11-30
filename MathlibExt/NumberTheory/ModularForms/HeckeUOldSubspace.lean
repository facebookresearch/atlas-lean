/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.RescaleHeckeT
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

/-!
# The operators `U_p` on the old subspace of `S_k(Γ₀(N))`

For `N ≥ 1` and a prime `p ∣ N`, the operator `U_p` (`CuspForm.heckeULin`) maps the old subspace
of `S_k(Γ₀(N))` to itself (`CuspForm.heckeULin_mem_oldSubmoduleGamma0`). For `g` of level `R` with
`d R ∣ N`, comparing `q`-expansions (`a_n(U_p F) = a_{np}(F)`, and `g ∣[k] diag(d, 1)` has
coefficients `d^(k-1) a_{n/d}(g)`):

* if `p ∣ d`, then `U_p (g ∣ diag(d, 1)) = p^(k-1) g ∣ diag(d/p, 1)`;
* if `p ∤ d` and `p ∣ R`, then `U_p (g ∣ diag(d, 1)) = (U_p g) ∣ diag(d, 1)`, with `U_p` at
  level `R`;
* if `p ∤ d R`, then `U_p (g ∣ diag(d, 1)) + g ∣ diag(dp, 1) = (T_p g) ∣ diag(d, 1)`, with `T_p` at
  level `R`, and `d p R ∣ N`.

## References

* W. Stein, *Newforms and Euler Products*, Math 252 lecture notes (2003), §11.1: the operators
  `U^N_d`, `B_d` and `T_p = U^N_p + ε(p) p^(k-1) B_p` on `q`-expansions.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass ModularForm
open scoped MatrixGroups
namespace CuspForm

variable {N : ℕ} {k : ℤ}

-- Cusp forms on `Γ₀(N)` with the same `q`-coefficients are equal.
private theorem ext_qCoeff {f g : CuspForm (Gamma0 N) k} (h : qCoeff ⇑f = qCoeff ⇑g) :
    f = g := by
  have hΓ := one_mem_strictPeriods_Gamma0 N
  have : Fact (IsCusp OnePoint.infty
      ((Gamma0 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hc : ∀ n, (UpperHalfPlane.qExpansion 1 ⇑f).coeff n =
      (UpperHalfPlane.qExpansion 1 ⇑g).coeff n := congrFun h
  refine DFunLike.ext f g fun τ => ?_
  have hf := ModularForm.hasSum_qExpansion one_pos hΓ (f := f) τ
  simp only [hc] at hf
  exact hf.unique (ModularForm.hasSum_qExpansion one_pos hΓ (f := g) τ)

private lemma qCoeff_smul (c : ℂ) (F : CuspForm (Gamma0 N) k) (n : ℕ) :
    qCoeff ⇑(c • F) n = c * qCoeff ⇑F n := by
  rw [FunLike.coe_smul]
  simp only [qCoeff]
  rw [ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0 N), PowerSeries.coeff_smul,
    smul_eq_mul]

private lemma qCoeff_add (F G : CuspForm (Gamma0 N) k) (n : ℕ) :
    qCoeff ⇑(F + G) n = qCoeff ⇑F n + qCoeff ⇑G n := by
  rw [FunLike.coe_add]
  simp only [qCoeff]
  rw [ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma0 N), map_add]

private lemma qCoeff_heckeULin_rescaleLin [NeZero N] {R d p : ℕ} (h : d * R ∣ N) (hpN : p ∣ N)
    (hp0 : p ≠ 0) (g : CuspForm (Gamma0 R) k) (n : ℕ) :
    qCoeff ⇑(heckeULin k hpN (rescaleLin h k g)) n =
      if d ∣ n * p then (d : ℂ) ^ (k - 1) * qCoeff ⇑g (n * p / d) else 0 := by
  rw [coe_heckeULin_apply, qCoeff_heckeU _ (one_mem_strictPeriods_Gamma0 N) hp0,
    coeffHeckeU_apply, qCoeff_rescaleLin]

-- `p ∣ d`: `U_p (g ∣ diag(p d', 1)) = p^(k-1) g ∣ diag(d', 1)`.
private lemma heckeULin_rescaleLin_of_dvd [NeZero N] {R d' p : ℕ} (hp0 : p ≠ 0)
    (h : p * d' * R ∣ N) (h' : d' * R ∣ N) (hpN : p ∣ N) (g : CuspForm (Gamma0 R) k) :
    heckeULin k hpN (rescaleLin h k g) = ((p : ℂ) ^ (k - 1)) • rescaleLin h' k g := by
  refine ext_qCoeff (funext fun n => ?_)
  rw [qCoeff_heckeULin_rescaleLin h hpN hp0, qCoeff_smul, qCoeff_rescaleLin]
  have hiff : p * d' ∣ n * p ↔ d' ∣ n := by
    rw [mul_comm n p]
    exact Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hp0)
  by_cases hd : d' ∣ n
  · rw [ite_eq_left (hiff.2 hd), ite_eq_left hd, mul_comm n p,
      Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hp0), Nat.cast_mul, mul_zpow, mul_assoc]
  · rw [ite_eq_right (fun h => hd (hiff.1 h)), ite_eq_right hd, mul_zero]

-- `p ∤ d`, `p ∣ R`: `U_p (g ∣ diag(d, 1)) = (U_p g) ∣ diag(d, 1)`.
private lemma heckeULin_rescaleLin_of_dvd_level [NeZero N] {R d p : ℕ} [NeZero R] (hp : p.Prime)
    (hpd : ¬ p ∣ d) (h : d * R ∣ N) (hpN : p ∣ N) (hpR : p ∣ R) (g : CuspForm (Gamma0 R) k) :
    heckeULin k hpN (rescaleLin h k g) = rescaleLin h k (heckeULin k hpR g) := by
  refine ext_qCoeff (funext fun n => ?_)
  have hcop : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd).symm
  rw [qCoeff_heckeULin_rescaleLin h hpN hp.ne_zero, qCoeff_rescaleLin, coe_heckeULin_apply,
    qCoeff_heckeU _ (one_mem_strictPeriods_Gamma0 R) hp.ne_zero, coeffHeckeU_apply]
  by_cases hd : d ∣ n
  · rw [ite_eq_left (hd.mul_right p), ite_eq_left hd, Nat.div_mul_right_comm hd]
  · rw [ite_eq_right (fun h => hd (hcop.dvd_of_dvd_mul_right h)), ite_eq_right hd]

-- `p ∤ d R`: `U_p (g ∣ diag(d, 1)) + g ∣ diag(d p, 1) = (T_p g) ∣ diag(d, 1)`.
private lemma heckeULin_rescaleLin_add [NeZero N] {R d p : ℕ} [NeZero R] (hp : p.Prime)
    (hpd : ¬ p ∣ d) (hpR : ¬ p ∣ R) (h : d * R ∣ N) (h' : d * p * R ∣ N) (hpN : p ∣ N)
    (g : CuspForm (Gamma0 R) k) :
    heckeULin k hpN (rescaleLin h k g) + rescaleLin h' k g =
      rescaleLin h k (heckeTLin k hp hpR g) := by
  refine ext_qCoeff (funext fun n => ?_)
  have hcop : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd).symm
  rw [qCoeff_add, qCoeff_heckeULin_rescaleLin h hpN hp.ne_zero, qCoeff_rescaleLin,
    qCoeff_rescaleLin, coe_heckeTLin_apply,
    qCoeff_heckeT _ (one_mem_strictPeriods_Gamma0 R) hp.ne_zero, coeffHeckeT_apply]
  by_cases hd : d ∣ n
  · rw [ite_eq_left (hd.mul_right p), ite_eq_left hd, Nat.div_mul_right_comm hd, mul_add]
    by_cases hp' : p ∣ n / d
    · have hdp : d * p ∣ n := (Nat.dvd_div_iff_mul_dvd hd).1 hp'
      rw [ite_eq_left hdp, ite_eq_left hp', Nat.div_div_eq_div_mul, Nat.cast_mul, mul_zpow]
      ring
    · have hdp : ¬ d * p ∣ n := fun h => hp' ((Nat.dvd_div_iff_mul_dvd hd).2 h)
      rw [ite_eq_right hdp, ite_eq_right hp', mul_zero, add_zero]
  · have hdp : ¬ d * p ∣ n := fun h => hd ((Dvd.intro p rfl).trans h)
    rw [ite_eq_right (fun h => hd (hcop.dvd_of_dvd_mul_right h)), ite_eq_right hdp,
      ite_eq_right hd, add_zero]

-- `U_p`, for a prime `p ∣ N`, maps the old subspace of `S_k(Γ₀(N))` to itself.
theorem heckeULin_mem_oldSubmoduleGamma0 [NeZero N] {p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    {f : CuspForm (Gamma0 N) k} (hf : f ∈ oldSubmoduleGamma0 N k) :
    heckeULin k hpN f ∈ oldSubmoduleGamma0 N k := by
  have hle : oldSubmoduleGamma0 N k ≤ (oldSubmoduleGamma0 N k).comap (heckeULin k hpN) := by
    refine iSup_le fun R => iSup_le fun d => iSup_le fun h => iSup_le fun hR => ?_
    rintro _ ⟨g, rfl⟩
    have : NeZero R := ⟨fun h0 => NeZero.ne N (by simpa [h0] using h)⟩
    rw [Submodule.mem_comap]
    by_cases hpd : p ∣ d
    · obtain ⟨d', rfl⟩ := hpd
      have h' : d' * R ∣ N := (Dvd.intro_left p (by ring)).trans h
      rw [heckeULin_rescaleLin_of_dvd hp.ne_zero h h' hpN]
      exact Submodule.smul_mem _ _ (rescaleLin_mem_oldSubmoduleGamma0 h' hR g)
    by_cases hpR : p ∣ R
    · rw [heckeULin_rescaleLin_of_dvd_level hp hpd h hpN hpR]
      exact rescaleLin_mem_oldSubmoduleGamma0 h hR _
    · have hcop : Nat.Coprime p (d * R) :=
        (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => (hp.dvd_mul.1 h).elim hpd hpR
      have h' : d * p * R ∣ N := by
        rw [mul_right_comm]
        exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop.symm h hpN)
      rw [← add_sub_cancel_right (heckeULin k hpN (rescaleLin h k g)) (rescaleLin h' k g),
        heckeULin_rescaleLin_add hp hpd hpR h h' hpN]
      exact Submodule.sub_mem _ (rescaleLin_mem_oldSubmoduleGamma0 h hR _)
        (rescaleLin_mem_oldSubmoduleGamma0 h' hR _)
  exact hle hf

end CuspForm

end
