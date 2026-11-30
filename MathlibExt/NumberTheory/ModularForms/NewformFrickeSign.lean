/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.FrickeNewSubspace
public import MathlibExt.NumberTheory.ModularForms.MultiplicityOneGamma0
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

/-!
# The Fricke sign of a weight-two newform on `Γ₀(N)`

A normalized newform `f` of weight `2` on `Γ₀(N)` (`CuspForm.IsGamma0Newform`) is an eigenform of
the Fricke involution `W_N` (`CuspForm.fricke`): there is `ε = ±1` with `f ∣ W_N = -ε f`
(`CuspForm.IsGamma0Newform.exists_fricke_eq_neg_smul`).

The form `f ∣ W_N` is new (`CuspForm.fricke_mem_newSubmoduleGamma0`) and has the `T_ℓ`-eigenvalues
of `f` (`CuspForm.fricke_heckeTLin`), so by multiplicity one
(`CuspForm.IsGamma0Newform.eq_smul_of_mem_newSubmoduleGamma0`) it is `c f` for `c = a₁(f ∣ W_N)`.
Since `W_N` is an involution in weight two (`CuspForm.fricke_fricke_two`) and `a₁(f) = 1`,
`c² = 1`.

## References

* M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Corollary 3.7 and its proof (an operator that
  commutes with the Hecke algebra away from `N` and preserves the new subspace maps a newform to a
  multiple of itself), for `Γ₁(N)`.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass ModularForm

namespace CuspForm

variable {N : ℕ}

private lemma qCoeff_smul_aux (c : ℂ) (F : CuspForm (Gamma0 N) 2) (n : ℕ) :
    qCoeff ⇑(c • F) n = c * qCoeff ⇑F n := by
  rw [FunLike.coe_smul]
  simp only [qCoeff]
  rw [ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0 N), PowerSeries.coeff_smul,
    smul_eq_mul]

-- A normalized newform `f` of weight two on `Γ₀(N)` is an eigenform of the Fricke involution:
-- `f ∣ W_N = -ε f` with `ε = ±1`.
theorem IsGamma0Newform.exists_fricke_eq_neg_smul [NeZero N] {f : CuspForm (Gamma0 N) 2}
    (hf : IsGamma0Newform f) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ fricke N 2 f = -ε • f := by
  set c := qCoeff ⇑(fricke N 2 f) 1 with hcdef
  have hc : fricke N 2 f = c • f :=
    hf.eq_smul_of_mem_newSubmoduleGamma0 (fricke_mem_newSubmoduleGamma0 hf.1) fun ℓ hℓ hℓN => by
      rw [← fricke_heckeTLin, hf.2.2 ℓ hℓ hℓN, map_smul]
  have hc2 : c * c = 1 := by
    have h : qCoeff ⇑(fricke N 2 (fricke N 2 f)) 1 = qCoeff ⇑f 1 := by
      rw [fricke_fricke_two]
    rw [hc, map_smul, hc, smul_smul, qCoeff_smul_aux, hf.2.1, mul_one] at h
    exact h
  refine ⟨-c, ?_, by rw [neg_neg, hc]⟩
  rcases mul_self_eq_one_iff.1 hc2 with h | h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, neg_neg])

end CuspForm

end
