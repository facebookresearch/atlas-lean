/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerNewSubspace
public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerHecke
public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerProduct
public import MathlibExt.NumberTheory.ModularForms.MultiplicityOneGamma0
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

/-!
# Atkin–Lehner eigenvalues of a weight-two newform on `Γ₀(N)`

A normalized newform `f` of weight `2` on `Γ₀(N)` (`CuspForm.IsGamma0Newform`) is an eigenform of
every Atkin–Lehner involution `W_Q`, `Q ∥ N`, with eigenvalue `ε_Q = ±1`; for `Q = N`, `ε_N` is the
Fricke eigenvalue (`CuspForm.IsGamma0Newform.atkinLehner_eigenvalue`).

The form `f ∣ W_Q` is new (`CuspForm.atkinLehner_mem_newSubmoduleGamma0`) and has the
`T_ℓ`-eigenvalues of `f` (`CuspForm.atkinLehner_heckeTLin`), so by multiplicity one
(`CuspForm.IsGamma0Newform.eq_smul_of_mem_newSubmoduleGamma0`) it is `c f` with `c = a₁(f ∣ W_Q)`.
As `W_Q` is an involution in weight two (`CuspForm.atkinLehner_atkinLehner`) and `a₁(f) = 1`,
`c² = 1`. This is the argument of `CuspForm.IsGamma0Newform.exists_fricke_eq_neg_smul` for a general
exact divisor `Q`.

## References

* C. Delaunay, *Critical and ramification points of the modular parametrization of an elliptic
  curve*, J. Théor. Nombres Bordeaux 17 (2005), 109–124: §2, p. 112, `f ∣ W_Q = ±f` for the
  normalized weight-two newform `f` on `Γ₀(N)` of p. 110 and every `Q ∣ N` with
  `gcd(Q, N/Q) = 1`; p. 114, the matrix of `W_Q`, of determinant `Q`.
* M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Theorem 3.6 (multiplicity one, the step from
  equal Hecke eigenvalues to a multiple of `f`), for `Γ₁(N)`.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass ModularForm

namespace CuspForm

variable {N : ℕ}

/-- **Atkin–Lehner eigenvalues of a weight-two newform.** Let `f` be a normalized newform of
weight `2` on `Γ₀(N)`, let `Q ∣ N` with `gcd(Q, N/Q) = 1`, and let `w_Q` be the Atkin–Lehner
involution of `X₀(N)`; for `Q = N` it is the Fricke involution `w_N`. Then
`w_Q^* ω_f = ε_Q ω_f` for a sign `ε_Q ∈ {1, -1}`, where `ω_f = 2πi f(z) dz`; for `Q = N`, `ε_N` is
the Fricke eigenvalue `ε` of `f`.

Here `w_Q` is given by an Atkin–Lehner datum `W : ModularForm.AtkinLehnerDatum N Q`, acting by its
matrix `W.mat = !![Q a, b; N, Q]` of determinant `Q`; such a datum exists exactly when `Q ∣ N` and
`gcd(Q, N/Q) = 1` (`ModularForm.AtkinLehnerDatum.nonempty_of_coprime`). In weight two,
`(f ∣[2] W)(z) dz = f(W • z) d(W • z)`, so `w_Q^* ω_f = ε_Q ω_f` is
`ModularForm.alSlash W 2 ⇑f = ε_Q • ⇑f`. The newform is `CuspForm.IsGamma0Newform f`, and the
Fricke eigenvalue is that of `CuspForm.fricke N 2`, as in
`CuspForm.IsGamma0Newform.fricke_eigenvalue`. -/
theorem IsGamma0Newform.atkinLehner_eigenvalue [NeZero N] {f : CuspForm (Gamma0 N) 2}
    (hf : IsGamma0Newform f) {Q : ℕ} (W : AtkinLehnerDatum N Q) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ alSlash W 2 ⇑f = ε • ⇑f ∧ (Q = N → fricke N 2 f = ε • f) := by
  set c := qCoeff ⇑(atkinLehner W 2 f) 1 with hcdef
  have hc : atkinLehner W 2 f = c • f :=
    hf.eq_smul_of_mem_newSubmoduleGamma0 (atkinLehner_mem_newSubmoduleGamma0 W hf.1)
      fun ℓ hℓ hℓN => by rw [← atkinLehner_heckeTLin, hf.2.2 ℓ hℓ hℓN, map_smul]
  have hcc : c * c = 1 := by
    have h1 : atkinLehner W 2 (atkinLehner W 2 f) = f := by
      rw [atkinLehner_atkinLehner]
      simp
    rw [hc, map_smul, hc, smul_smul] at h1
    have h2 : qCoeff ⇑((c * c) • f) 1 = c * c * qCoeff ⇑f 1 := by
      rw [FunLike.coe_smul]
      simp only [qCoeff]
      rw [ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0 N),
        PowerSeries.coeff_smul, smul_eq_mul]
    rw [h1, hf.2.1, mul_one] at h2
    exact h2.symm
  have hslash : alSlash W 2 ⇑f = c • ⇑f := by
    rw [← coe_atkinLehner, hc, FunLike.coe_smul]
  refine ⟨c, ?_, hslash, fun hQ => ?_⟩
  · rcases mul_self_eq_one_iff.1 hcc with h | h
    · exact Or.inl h
    · exact Or.inr h
  · subst hQ
    apply DFunLike.coe_injective
    rw [FunLike.coe_smul, ← alSlash_eq_fricke W f, hslash]

end CuspForm

end
