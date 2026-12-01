/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0
public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerMainLemma
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

/-!
# Multiplicity one for weight-two newforms on `Γ₀(N)`

Let `f = ∑ aₙ qⁿ` be a normalized newform of weight `2` on `Γ₀(N)` (`CuspForm.IsGamma0Newform`). A
form `g` of the new subspace with `T_ℓ g = a_ℓ g` for every prime `ℓ ∤ N` is the multiple
`a₁(g) f` of `f` (`CuspForm.IsGamma0Newform.eq_smul_of_mem_newSubmoduleGamma0`).

The form `h = g - a₁(g) f` is new, has the `T_ℓ`-eigenvalues of `f` and `a₁(h) = 0`. From
`a_{mℓ}(h) + ℓ a_{m/ℓ}(h) = a_ℓ a_m(h)` and induction on `n`, `a_n(h) = 0` for every `n` prime to
`N`. By Atkin and Lehner's main lemma (`CuspForm.mem_iSup_range_rescaleLin_of_qCoeff_eq_zero`), `h`
is then old, so `h = 0` (`CuspForm.eq_zero_of_mem_oldSubmoduleGamma0_of_mem_newSubmoduleGamma0`).

## References

* M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Theorem 3.4 and its proof, and Theorem 3.6
  (the case `g = g^new` of its proof), for `Γ₁(N)`.
* D. Carlton, *On a Result of Atkin and Lehner*, arXiv:math/9903131, §3, Proposition 4 and the
  proof of Theorem 6.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass ModularForm

namespace CuspForm

variable {N : ℕ} {k : ℤ}

private lemma qCoeff_smul' (c : ℂ) (F : CuspForm (Gamma0 N) k) (n : ℕ) :
    qCoeff ⇑(c • F) n = c * qCoeff ⇑F n := by
  rw [FunLike.coe_smul]
  simp only [qCoeff]
  rw [ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0 N), PowerSeries.coeff_smul,
    smul_eq_mul]

private lemma qCoeff_sub' (F G : CuspForm (Gamma0 N) k) (n : ℕ) :
    qCoeff ⇑(F - G) n = qCoeff ⇑F n - qCoeff ⇑G n := by
  rw [FunLike.coe_sub]
  simp only [qCoeff]
  rw [ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_Gamma0 N), map_sub]

-- An eigenform of the `T_ℓ`, `ℓ ∤ N`, with `a₁ = 0` has `a_n = 0` for every `n` prime to `N`.
private lemma qCoeff_eq_zero_of_coprime [NeZero N] {g : CuspForm (Gamma0 N) k} (c : ℕ → ℂ)
    (hg : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), heckeTLin k hℓ hℓN g = c ℓ • g)
    (h1 : qCoeff ⇑g 1 = 0) (n : ℕ) (hn : n.Coprime N) : qCoeff ⇑g n = 0 := by
  have key : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (m : ℕ), qCoeff ⇑g (m * ℓ) +
      (if ℓ ∣ m then (ℓ : ℂ) ^ (k - 1) * qCoeff ⇑g (m / ℓ) else 0) = c ℓ * qCoeff ⇑g m := by
    intro ℓ hℓ hℓN m
    have h := congrArg (fun F : CuspForm (Gamma0 N) k => qCoeff ⇑F m) (hg ℓ hℓ hℓN)
    rwa [coe_heckeTLin_apply, qCoeff_heckeT _ (one_mem_strictPeriods_Gamma0 N) hℓ.ne_zero,
      coeffHeckeT_apply, qCoeff_smul'] at h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_trichotomy n 1 with hlt | rfl | hgt
    · obtain rfl : n = 0 := by omega
      exact CuspFormClass.qExpansion_coeff_zero g one_pos (one_mem_strictPeriods_Gamma0 N)
    · exact h1
    · obtain ⟨ℓ, hℓ, hℓn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      obtain ⟨m, rfl⟩ := hℓn
      have hℓN : ¬ ℓ ∣ N :=
        (Nat.Prime.coprime_iff_not_dvd hℓ).1 (Nat.Coprime.coprime_dvd_left (Dvd.intro m rfl) hn)
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hgt
      have hlt : m < ℓ * m := lt_mul_left (Nat.pos_of_ne_zero hm0) hℓ.one_lt
      have hmN : m.Coprime N := Nat.Coprime.coprime_dvd_left (Dvd.intro_left ℓ rfl) hn
      have hk := key ℓ hℓ hℓN m
      rw [ih m hlt hmN, mul_zero] at hk
      rw [mul_comm]
      by_cases hd : ℓ ∣ m
      · rwa [ite_eq_left hd, ih (m / ℓ) ((Nat.div_le_self m ℓ).trans_lt hlt)
          (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hd) hmN), mul_zero, add_zero] at hk
      · rwa [ite_eq_right hd, add_zero] at hk

/-- **Multiplicity one for weight-two newforms.** Let `N ≥ 1` and let `f = ∑ aₙ qⁿ` be a normalized
newform of weight `2` on `Γ₀(N)` (`CuspForm.IsGamma0Newform`), so that `T_ℓ f = a_ℓ f` for every
prime `ℓ ∤ N` (`CuspForm.heckeTLin`). If a cusp form `g` of weight `2` on `Γ₀(N)` lies in the new
subspace (`CuspForm.newSubmoduleGamma0`) and has the same `T_ℓ`-eigenvalues as `f`, that is
`T_ℓ g = a_ℓ g` for every prime `ℓ ∤ N`, then `g = a₁(g) f`, where `a₁(g)` is the first
`q`-coefficient of `g`. Here the `n`-th `q`-coefficient of a form `h` is
`ModularFormClass.qCoeff h n`. -/
theorem IsGamma0Newform.eq_smul_of_mem_newSubmoduleGamma0 [NeZero N]
    {f g : CuspForm (Gamma0 N) 2} (hf : IsGamma0Newform f) (hg : g ∈ newSubmoduleGamma0 N 2)
    (hT : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), heckeTLin 2 hℓ hℓN g = qCoeff ⇑f ℓ • g) :
    g = qCoeff ⇑g 1 • f := by
  set h := g - qCoeff ⇑g 1 • f with hh
  have hnew : h ∈ newSubmoduleGamma0 N 2 :=
    Submodule.sub_mem _ hg (Submodule.smul_mem _ _ hf.1)
  have hTh : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
      heckeTLin 2 hℓ hℓN h = qCoeff ⇑f ℓ • h := by
    intro ℓ hℓ hℓN
    rw [hh, map_sub, map_smul, hT ℓ hℓ hℓN, hf.2.2 ℓ hℓ hℓN, smul_sub,
      smul_comm (qCoeff ⇑g 1) (qCoeff ⇑f ℓ) f]
  have h1 : qCoeff ⇑h 1 = 0 := by
    rw [hh, qCoeff_sub', qCoeff_smul', hf.2.1, mul_one, sub_self]
  have hold : h ∈ oldSubmoduleGamma0 N 2 :=
    iSup_range_rescaleLin_prime_le_oldSubmoduleGamma0
      (mem_iSup_range_rescaleLin_of_qCoeff_eq_zero (qCoeff_eq_zero_of_coprime _ hTh h1))
  exact sub_eq_zero.1 (eq_zero_of_mem_oldSubmoduleGamma0_of_mem_newSubmoduleGamma0 hold hnew)

end CuspForm

end
