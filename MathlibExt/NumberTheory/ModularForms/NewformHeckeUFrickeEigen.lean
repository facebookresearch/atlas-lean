/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.HeckeEigenform
public import MathlibExt.NumberTheory.ModularForms.HeckeUNewSubspace
public import MathlibExt.NumberTheory.ModularForms.MultiplicityOneGamma0
import MathlibExt.NumberTheory.ModularForms.HeckeAlgebra
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

/-!
# Weight-two newforms on `Γ₀(N)` are `U_p`-eigenforms

A normalized newform `f = ∑ aₙ qⁿ` of weight `2` on `Γ₀(N)` (`CuspForm.IsGamma0Newform`) satisfies
`U_p f = a_p f` for every prime `p ∣ N` (`CuspForm.IsGamma0Newform.heckeULin_eq_smul`), so it is a
normalized eigenform (`CuspForm.IsGamma0Newform.isNormalizedEigenform`).
`CuspForm.IsGamma0Newform.heckeULin_eigen` states both. The Fricke sign `f ∣ W_N = -ε f`,
`ε = ±1`, is `CuspForm.IsGamma0Newform.exists_fricke_eq_neg_smul`.

The form `U_p f` belongs to the new subspace (`CuspForm.heckeULin_mem_newSubmoduleGamma0`).
For every prime `ℓ ∤ N` it satisfies `T_ℓ (U_p f) = a_ℓ (U_p f)`, by
`CuspForm.heckeTLin_heckeULin_comm` and the eigenform equation for `f`. By multiplicity one
(`CuspForm.IsGamma0Newform.eq_smul_of_mem_newSubmoduleGamma0_of_heckeTLin_eq`) it is `c f` with
`c = a₁(U_p f)`, and comparing first coefficients (`ModularFormClass.heckeU_eq_smul_iff`) gives
`c = a_p`.

## References

* M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Corollary 3.7 and its proof, p. 4: the
  `Γ₁(N)` analogue (a newform that is an eigenfunction of the Hecke operators prime to `N` is an
  eigenform of the whole Hecke algebra).
* W. Stein, *Newforms and Euler Products*, Math 252 lecture notes (2003), Theorem 11.1.10(1),
  p. 96 (statement only).
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass ModularForm

namespace CuspForm

variable {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}

-- A normalized newform `f` of weight two on `Γ₀(N)` satisfies `U_p f = a_p f` for every prime
-- `p ∣ N`.
theorem IsGamma0Newform.heckeULin_eq_smul (hf : IsGamma0Newform f) {p : ℕ} (hp : p.Prime)
    (hpN : p ∣ N) : heckeULin 2 hpN f = qCoeff ⇑f p • f := by
  have hc := hf.eq_smul_of_mem_newSubmoduleGamma0_of_heckeTLin_eq
    (heckeULin_mem_newSubmoduleGamma0 hp hpN hf.1) fun ℓ hℓ hℓN => by
      have h := LinearMap.congr_fun (heckeTLin_heckeULin_comm 2 hℓ hℓN hpN).eq f
      change heckeTLin 2 hℓ hℓN (heckeULin 2 hpN f) = heckeULin 2 hpN (heckeTLin 2 hℓ hℓN f) at h
      rw [h, hf.2.2 ℓ hℓ hℓN, map_smul]
  set c := qCoeff ⇑(heckeULin 2 hpN f) 1
  have h1 : heckeU 2 p ⇑f = c • ⇑f := by
    rw [← coe_heckeULin_apply 2 hpN, hc, FunLike.coe_smul]
  have h2 := (heckeU_eq_smul_iff f (one_mem_strictPeriods_Gamma0 N) hp.ne_zero c).1 h1 1
  simp only [coeffHeckeU, one_mul, mul_one, hf.2.1] at h2
  rw [hc, h2]

-- A normalized newform of weight two on `Γ₀(N)` is a normalized eigenform.
theorem IsGamma0Newform.isNormalizedEigenform (hf : IsGamma0Newform f) :
    f.IsNormalizedEigenform :=
  (isNormalizedEigenform_iff_heckeTLin f).2
    ⟨hf.2.1, fun _ hp => ⟨fun hpN => hf.2.2 _ hp hpN, fun hpN => hf.heckeULin_eq_smul hp hpN⟩⟩

/-- **Weight-two newforms are `U_p`-eigenforms.** Let `f = ∑ aₙ qⁿ` be a normalized newform of
weight `2` and level `N ≥ 1` (`CuspForm.IsGamma0Newform`), `aₙ` being
`ModularFormClass.qCoeff f n`. For every prime `p ∣ N`, `U_p f = a_p f`, where
`U_p f = Σ_{j < p} f ∣₂ !![1, j; 0, p]` (`CuspForm.heckeULin`); hence `f` is a normalized
eigenform of weight `2` on `Γ₀(N)` (`CuspForm.IsNormalizedEigenform`), an eigenform of every
`T_ℓ` (primes `ℓ ∤ N`) and every `U_p` (primes `p ∣ N`) with `a₁ = 1`.

Source: A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970),
134–160, doi:10.1007/BF01359701, Theorem 3 (i) and (ii), p. 147: a newform
`F = x + Σ a(n) xⁿ` on `Γ₀(m)` satisfies `F | T_p = a(p) F` for the primes `p ∤ m` and
`F | U_q = a(q) F` for the primes `q ∣ m`. Their "weight `k`" is weight `2k` here (p. 135); at
their `k = 1`, weight `2`, their `T_p` and `U_q` ((3.1), p. 141) are the `T_ℓ` and `U_p` here,
and their newforms (Lemma 18, p. 145, normalized by (4.1), p. 146) are, by Lemma 21, p. 146, the
forms `CuspForm.IsGamma0Newform` here.

Source: W. Stein, *Newforms and Euler Products*, Math 252 lecture
notes (11/10/2003), Theorem 11.1.10(1), p. 96, for `U_p f = a_p f` at every level (statement
only; trivial character, `k = 2`).

Source: M. Corato Zanarella, *Atkin-Lehner Theory* (2018),
Corollary 3.7 and its proof, p. 4, for the argument, for `Γ₁(N)`. -/
theorem IsGamma0Newform.heckeULin_eigen (hf : IsGamma0Newform f) :
    (∀ (p : ℕ) (_ : p.Prime) (hpN : p ∣ N), heckeULin 2 hpN f = qCoeff ⇑f p • f) ∧
      f.IsNormalizedEigenform :=
  ⟨fun _ hp hpN => hf.heckeULin_eq_smul hp hpN, hf.isNormalizedEigenform⟩

end CuspForm

end
