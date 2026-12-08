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
import MathlibExt.NumberTheory.ModularForms.QCoeffExt

/-!
# Atkin–Lehner eigenvalues of a weight-two newform on `Γ₀(N)`

A normalized newform `f` of weight `2` on `Γ₀(N)` (`CuspForm.IsGamma0Newform`) is an eigenform of
every Atkin–Lehner involution `W_Q`, `Q ∥ N`, with eigenvalue `ε_Q = ±1`; for `Q = N`, `ε_N` is the
Fricke eigenvalue (`CuspForm.IsGamma0Newform.atkinLehner_eigenvalue`).

The form `f ∣ W_Q` is new (`CuspForm.atkinLehner_mem_newSubmoduleGamma0`) and has the
`T_ℓ`-eigenvalues of `f` (`CuspForm.atkinLehner_heckeTLin`), so by multiplicity one
(`CuspForm.IsGamma0Newform.eq_smul_of_mem_newSubmoduleGamma0_of_heckeTLin_eq`) it is `c f` with
`c = a₁(f ∣ W_Q)`.
As `W_Q` is an involution in weight two (`CuspForm.atkinLehner_atkinLehner`) and `a₁(f) = 1`,
`c² = 1`. This is the argument of `CuspForm.IsGamma0Newform.exists_fricke_eq_neg_smul` for a general
exact divisor `Q`.

An Atkin–Lehner datum at `Q` exists when `Q ∣ N` and `gcd(Q, N/Q) = 1`
(`ModularForm.AtkinLehnerDatum.nonempty_of_dvd_of_coprime`). On `X₀(N)`, `W` induces the
Atkin–Lehner involution `w_Q` (the Fricke involution `w_N` for `Q = N`); in weight two
`(f ∣[2] W)(z) dz = f(W • z) d(W • z)`, so the slash identity reads `w_Q^* ω_f = ε ω_f` for
`ω_f = 2πi f(z) dz`.

## References

* C. Delaunay, *Critical and ramification points of the modular parametrization of an elliptic
  curve*, J. Théor. Nombres Bordeaux 17 (2005), 109–124: §2, p. 112, `f ∣ W_Q = ±f` for the
  normalized weight-two newform `f` on `Γ₀(N)` of p. 110 and every `Q ∣ N` with
  `gcd(Q, N/Q) = 1`; p. 114, the matrix of `W_Q`, of determinant `Q`.
* M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Theorem 3.6 (multiplicity one, the step from
  equal Hecke eigenvalues to a multiple of `f`), for `Γ₁(N)`.
* H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in
  Mathematics 101, American Mathematical Society, 2004; author's version, (2.12) and (2.13),
  pp. 17–18: the case `Q = N`, `w_N(f) = εf` with `ε = ±1`; Darmon's `w_N` is `-(f ∣₂ W_N)`.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass ModularForm

namespace CuspForm

variable {N : ℕ}

/-- **Atkin–Lehner eigenvalues of a weight-two newform.** Let `N ≥ 1`, let `f` be a normalized
newform of weight `2` on `Γ₀(N)` (`CuspForm.IsGamma0Newform f`), and let
`W : ModularForm.AtkinLehnerDatum N Q` be an Atkin–Lehner datum: `N = Q R` and integers `a`, `b`
with `Q a - R b = 1`, acting by its matrix `W.mat = !![Q a, b; N, Q]` of determinant `Q`. Then
for every `W` there is `ε = ±1` with `alSlash W 2 ⇑f = ε • ⇑f`; if `Q = N`, also
`fricke N 2 f = ε • f`, so `ε` is then the Fricke eigenvalue of `f`, in the convention of
`CuspForm.IsGamma0Newform.fricke_eigenvalue`.

Source: C. Delaunay, *Critical and ramification points of the modular parametrization of an
elliptic curve*, J. Théor. Nombres Bordeaux 17 (2005), 109–124, §2, p. 112, for `f ∣ W_Q = ±f`
for every `Q ∣ N` with `gcd(Q, N/Q) = 1`, there for the newform `f` of weight two on `Γ₀(N)`
attached to an elliptic curve over `ℚ` of conductor `N` (p. 110), and p. 114, for the matrix
`!![Q x, y; N z, Q w]` of `W_Q`, of determinant `Q`.

Source: H. Darmon, *Rational points on modular
elliptic curves*, CBMS Regional Conference Series in Mathematics 101, AMS, 2004, author's
version, (2.12) and (2.13), pp. 17–18, for the case `Q = N` and every newform of level `N`
("`w_N(f) = εf`, where `ε = ±1`"; Darmon's `w_N` is `-(f ∣₂ W_N)`, so his `ε` is the negative of
the one here). Beyond these cases (for `Q ≠ N`, a newform not attached to an elliptic curve; for
every `Q`, a form asked to be an eigenvector of the `T_ℓ`, `ℓ ∤ N`, only) the statement is
derived here. No source cited here states this step. -/
theorem IsGamma0Newform.atkinLehner_eigenvalue [NeZero N] {f : CuspForm (Gamma0 N) 2}
    (hf : IsGamma0Newform f) {Q : ℕ} (W : AtkinLehnerDatum N Q) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ alSlash W 2 ⇑f = ε • ⇑f ∧ (Q = N → fricke N 2 f = ε • f) := by
  set c := qCoeff ⇑(atkinLehner W 2 f) 1 with hcdef
  have hc : atkinLehner W 2 f = c • f :=
    hf.eq_smul_of_mem_newSubmoduleGamma0_of_heckeTLin_eq
      (atkinLehner_mem_newSubmoduleGamma0 W hf.1)
      fun ℓ hℓ hℓN => by rw [← atkinLehner_heckeTLin, hf.2.2 ℓ hℓ hℓN, map_smul]
  have hcc : c * c = 1 := by
    have h1 : atkinLehner W 2 (atkinLehner W 2 f) = f := by
      rw [atkinLehner_atkinLehner]
      simp
    rw [hc, map_smul, hc, smul_smul] at h1
    have h2 := qCoeff_smul (c * c) f 1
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
