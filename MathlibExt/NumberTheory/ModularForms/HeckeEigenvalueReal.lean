/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeAdjointGamma0
public import MathlibExt.NumberTheory.ModularForms.HeckeEigenform
public import MathlibExt.NumberTheory.ModularForms.CuspFormConj
import MathlibExt.NumberTheory.ModularForms.PeterssonPositive

/-!
# Reality of the Hecke eigenvalues of a weight-two normalized eigenform

For a normalized eigenform `f` of weight `2` on `Γ₀(N)` and a prime `p ∤ N`, the `p`-th
`q`-expansion coefficient `a_p(f)` is real (`CuspForm.IsNormalizedEigenform.conj_qCoeff_prime`):
`T_p` is self-adjoint for the Petersson product, `T_p f = a_p f`, and `⟨f, f⟩ > 0`.
-/

@[expose] public section

open UpperHalfPlane CongruenceSubgroup

namespace CuspForm

/-- **The Hecke eigenvalues of a weight-two normalized eigenform are real.** Let `N ≥ 1`, let
`f = Σ aₙ qⁿ` be a normalized eigenform of weight `2` on `Γ₀(N)` (`CuspForm.IsNormalizedEigenform`),
and let `p` be a prime with `p ∤ N`. Then `a_p` is real: `conj(a_p) = a_p`.

Since `T_p f = a_p f` and `T_p` is self-adjoint for the Petersson product
(`CuspForm.petersson_heckeTLin`), `conj(a_p) ⟨f, f⟩ = ⟨T_p f, f⟩ = ⟨f, T_p f⟩ = a_p ⟨f, f⟩`, and
`⟨f, f⟩ ≠ 0` as `f ≠ 0` (`a_1 = 1`).

Milne, *Modular Functions and Modular Forms*, v1.31, Corollary 5.6 (p. 69), at level one. -/
theorem IsNormalizedEigenform.conj_qCoeff_prime {N : ℕ} [NeZero N]
    {f : CuspForm (Gamma0 N) 2} (hf : f.IsNormalizedEigenform) {p : ℕ} (hp : p.Prime)
    (hpN : ¬ p ∣ N) :
    starRingEnd ℂ ((qExpansion 1 f).coeff p) = (qExpansion 1 f).coeff p := by
  rw [← ModularFormClass.qCoeff_eq]
  obtain ⟨h1, hT⟩ := (isNormalizedEigenform_iff_heckeTLin f).1 hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [ModularFormClass.qCoeff_eq] at h1
    simp [qExpansion_zero] at h1
  have hne : petersson f f ≠ 0 := fun h => by
    have := (petersson_self_pos hf0).2
    rw [h] at this
    simp at this
  have key := petersson_heckeTLin hp hpN f f
  rw [(hT p hp).1 hpN, petersson_smul_left, petersson_smul_right] at key
  exact mul_right_cancel₀ hne key

end CuspForm
