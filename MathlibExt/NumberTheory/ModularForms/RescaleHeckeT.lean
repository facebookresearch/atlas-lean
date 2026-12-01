/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0
public import MathlibExt.NumberTheory.ModularForms.CuspFormRescale
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

/-!
# Rescaling commutes with the Hecke operators `T_ℓ`, `ℓ ∤ N`

For `d R ∣ N` and a prime `ℓ ∤ N`, the map `g ↦ g ∣[k] diag(d, 1)` from cusp forms on `Γ₀(R)` to
cusp forms on `Γ₀(N)` (`CuspForm.rescaleLin`) commutes with `T_ℓ`
(`CuspForm.heckeTLin_rescaleLin`). Hence `T_ℓ` maps the old subspace of `S_k(Γ₀(N))` to itself
(`CuspForm.heckeTLin_mem_oldSubmoduleGamma0`).

The proof compares `q`-expansions: `g ∣[k] diag(d, 1)` has coefficients `d^(k-1) a_{n/d}` (zero
when `d ∤ n`; main's `CuspForm.qCoeff_rescaleLin`), and `T_ℓ` acts by `ModularForm.coeffHeckeT`;
the two operations on coefficient sequences commute because `ℓ` and `d` are coprime.

## References

* W. Stein, *Newforms and Euler Products*, Math 252 lecture notes (2003), §11.1: `T_p B_q = B_q T_p`
  and the stability of the old subspace under the `T_p`, `p ∤ N`.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass ModularForm
open scoped MatrixGroups

namespace CuspForm

variable {N : ℕ} {k : ℤ}

-- Cusp forms on `Γ₀(N)` with the same `q`-coefficients are equal (as main's private
-- `ext_qCoeff` in `HeckeAlgebra.lean`).
private theorem ext_qCoeff' {f g : CuspForm (Gamma0 N) k} (h : qCoeff ⇑f = qCoeff ⇑g) :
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

-- On coefficient sequences, `T_ℓ` commutes with `a ↦ (n ↦ c a_{n/d})` when `ℓ` and `d` are coprime.
private theorem coeffHeckeT_rescale {ℓ d : ℕ} (hℓd : Nat.Coprime ℓ d) (c : ℂ) (a : ℕ → ℂ)
    (n : ℕ) :
    coeffHeckeT k ℓ (fun m => if d ∣ m then c * a (m / d) else 0) n =
      if d ∣ n then c * coeffHeckeT k ℓ a (n / d) else 0 := by
  have hdl : d ∣ n * ℓ ↔ d ∣ n := ⟨fun h => hℓd.symm.dvd_of_dvd_mul_right h,
    fun h => h.mul_right ℓ⟩
  by_cases hdn : d ∣ n
  · rw [ite_eq_left hdn, coeffHeckeT_apply, coeffHeckeT_apply, ite_eq_left (hdl.2 hdn),
      Nat.div_mul_right_comm hdn]
    by_cases hln : ℓ ∣ n
    · have hdl' : d * ℓ ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hℓd.symm hdn hln
      have h1 : d ∣ n / ℓ := (Nat.dvd_div_iff_mul_dvd hln).2 (by rwa [mul_comm])
      have h2 : ℓ ∣ n / d := (Nat.dvd_div_iff_mul_dvd hdn).2 hdl'
      rw [ite_eq_left hln, ite_eq_left h2, ite_eq_left h1, Nat.div_div_eq_div_mul,
        Nat.div_div_eq_div_mul, mul_comm ℓ d]
      ring
    · have h2 : ¬ ℓ ∣ n / d := fun h => hln ((h.mul_right d).trans (Nat.div_mul_cancel hdn).dvd)
      rw [ite_eq_right hln, ite_eq_right h2, add_zero, add_zero]
  · rw [ite_eq_right hdn, coeffHeckeT_apply, ite_eq_right (fun h => hdn (hdl.1 h)), zero_add]
    by_cases hln : ℓ ∣ n
    · have h1 : ¬ d ∣ n / ℓ := fun h => hdn (h.trans (Nat.div_dvd_of_dvd hln))
      rw [ite_eq_left hln, ite_eq_right h1, mul_zero]
    · rw [ite_eq_right hln]

-- `T_ℓ` commutes with rescaling: for `d R ∣ N` and a prime `ℓ ∤ N`,
-- `T_ℓ (g ∣[k] diag(d, 1)) = (T_ℓ g) ∣[k] diag(d, 1)`.
theorem heckeTLin_rescaleLin [NeZero N] {R d ℓ : ℕ} (h : d * R ∣ N) (hℓ : ℓ.Prime)
    (hℓN : ¬ ℓ ∣ N) (g : CuspForm (Gamma0 R) k) :
    heckeTLin k hℓ hℓN (rescaleLin h k g) =
      rescaleLin h k (heckeTLin k hℓ
        (fun hR => hℓN (hR.trans ((Dvd.intro_left d rfl : R ∣ d * R).trans h))) g) := by
  have hℓd : Nat.Coprime ℓ d :=
    (Nat.Prime.coprime_iff_not_dvd hℓ).2 fun hd =>
      hℓN (hd.trans ((Dvd.intro R rfl : d ∣ d * R).trans h))
  have hR : NeZero R := ⟨by
    rintro rfl
    exact NeZero.ne N (Nat.eq_zero_of_zero_dvd (mul_zero d ▸ h))⟩
  refine ext_qCoeff' (funext fun n => ?_)
  rw [coe_heckeTLin_apply, qCoeff_heckeT _ (one_mem_strictPeriods_Gamma0 N) hℓ.ne_zero,
    qCoeff_rescaleLin]
  have hfun : qCoeff ⇑(rescaleLin h k g) =
      fun m => if d ∣ m then (d : ℂ) ^ (k - 1) * qCoeff ⇑g (m / d) else 0 :=
    funext (qCoeff_rescaleLin h k g)
  rw [hfun, coeffHeckeT_rescale hℓd, coe_heckeTLin_apply,
    qCoeff_heckeT _ (one_mem_strictPeriods_Gamma0 R) hℓ.ne_zero]

-- `T_ℓ`, `ℓ ∤ N`, maps the old subspace of `S_k(Γ₀(N))` to itself.
theorem heckeTLin_mem_oldSubmoduleGamma0 [NeZero N] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N)
    {f : CuspForm (Gamma0 N) k} (hf : f ∈ oldSubmoduleGamma0 N k) :
    heckeTLin k hℓ hℓN f ∈ oldSubmoduleGamma0 N k := by
  have hle : oldSubmoduleGamma0 N k ≤
      (oldSubmoduleGamma0 N k).comap (heckeTLin k hℓ hℓN) := by
    refine iSup_le fun R => iSup_le fun d => iSup_le fun h => iSup_le fun hR => ?_
    rintro _ ⟨g, rfl⟩
    rw [Submodule.mem_comap, heckeTLin_rescaleLin]
    exact rescaleLin_mem_oldSubmoduleGamma0 h hR _
  exact hle hf

end CuspForm

end
