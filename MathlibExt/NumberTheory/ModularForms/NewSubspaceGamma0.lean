/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.OldForms
public import MathlibExt.NumberTheory.ModularForms.PeterssonPositive
public import MathlibExt.NumberTheory.ModularForms.PeterssonSesquilinear
public import MathlibExt.NumberTheory.ModularForms.HeckeOperator

/-!
# Old and new subspaces of cusp forms on `Γ₀(N)`

For `N ≥ 1` and a weight `k`, this file defines

* `CuspForm.oldSubmoduleGamma0 N k`: the old subspace of `S_k(Γ₀(N))`, spanned by the forms
  `g ∣[k] diag(d, 1)` (`CuspForm.rescaleLin`, essentially `z ↦ g(dz)`) for every proper divisor
  `R ≠ N` with `d R ∣ N` and every `g ∈ S_k(Γ₀(R))`;
* `CuspForm.newSubmoduleGamma0 N k`: its orthogonal complement for the Petersson pairing
  `CuspForm.petersson`;
* `CuspForm.IsGamma0Newform f`: `f ∈ S₂(Γ₀(N))` is a normalized newform, a form of the new subspace
  with `a₁ = 1` that is an eigenvector of the Hecke operators `T_ℓ` for the primes `ℓ ∤ N`.

The new subspace meets the old one only in `0` (`CuspForm.eq_zero_of_mem_oldSubmoduleGamma0`), by
the positivity of the Petersson pairing (`CuspForm.petersson_self_pos`).

## Relation to the forms of type `(k, ε)` on `Γ₁(N)`

`MathlibExt.NumberTheory.ModularForms.PrimitiveFormsTypeKEpsilon` defines, inside the cusp forms on
`Γ₁(N)`, the old forms `CuspForm.oldSubmodule N k ε` of the type submodule `S_k(N, ε)` (spanned by
the `CuspForm.levelRaise` images), the pairing `CuspForm.peterssonGamma1`, the new subspace
`CuspForm.MemNewSubspace ε` and the primitive forms `CuspForm.IsNormalizedNewform ε`. The notions
here are the trivial-character case of those, stated on a different ambient space: the cusp forms
on `Γ₀(N)` themselves, with `CuspForm.rescaleLin` in the role of `levelRaise`, main's `Γ₀`
pairing `CuspForm.petersson`, and the `Γ₀` Hecke operators `CuspForm.heckeTLin`, as used by the
weight-two consumers on `Γ₀(N)`.

## References

* D. Carlton, *On a Result of Atkin and Lehner*, arXiv:math/9903131, §2 (the maps `i_d`, given up
  to a constant by `f ↦ f ∣ diag(d, 1)`).
* M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Definition 2.3 (old forms as the sum of the
  images of the level-raising maps, new forms as their Petersson orthogonal complement).
* W. Stein, *Newforms and Euler Products*, Math 252 lecture notes (2003), Definitions 11.1.2,
  11.1.6 and 11.1.8 (old subspace, new subspace, newform).
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass

namespace CuspForm

/-- The old subspace of `S_k(Γ₀(N))`: for `N ≥ 1`, the span of the forms `g ∣[k] diag(d, 1)`,
that is `z ↦ d^(k-1) g(dz)` (`CuspForm.rescaleLin`), for every `R ≠ N` and `d` with `d R ∣ N`
and every cusp form `g` of weight `k` on `Γ₀(R)`. -/
noncomputable def oldSubmoduleGamma0 (N : ℕ) [NeZero N] (k : ℤ) :
    Submodule ℂ (CuspForm (Gamma0 N) k) :=
  ⨆ (R : ℕ) (d : ℕ) (h : d * R ∣ N) (_ : R ≠ N), LinearMap.range (rescaleLin h k)

/-- The new subspace of `S_k(Γ₀(N))`: for `N ≥ 1`, the cusp forms `f` of weight `k` on `Γ₀(N)`
orthogonal to the old subspace (`CuspForm.oldSubmoduleGamma0`) for the Petersson pairing,
`⟨h, f⟩ = 0` for every old form `h`. -/
noncomputable def newSubmoduleGamma0 (N : ℕ) [NeZero N] (k : ℤ) :
    Submodule ℂ (CuspForm (Gamma0 N) k) where
  carrier := {f | ∀ h ∈ oldSubmoduleGamma0 N k, petersson h f = 0}
  add_mem' {f g} hf hg h hh := by
    rw [petersson_add_right, hf h hh, hg h hh, add_zero]
  zero_mem' h _ := by
    have h0 := petersson_smul_right (0 : ℂ) h 0
    rwa [zero_smul, zero_mul] at h0
  smul_mem' c f hf h hh := by
    rw [petersson_smul_right, hf h hh, mul_zero]

variable {N : ℕ} [NeZero N] {k : ℤ}

-- Membership in the new subspace.
theorem mem_newSubmoduleGamma0 {f : CuspForm (Gamma0 N) k} :
    f ∈ newSubmoduleGamma0 N k ↔ ∀ h ∈ oldSubmoduleGamma0 N k, petersson h f = 0 :=
  Iff.rfl

-- The forms `g ∣[k] diag(d, 1)` from a proper level `R` are old.
theorem rescaleLin_mem_oldSubmoduleGamma0 {R d : ℕ} (h : d * R ∣ N) (hR : R ≠ N)
    (g : CuspForm (Gamma0 R) k) : rescaleLin h k g ∈ oldSubmoduleGamma0 N k :=
  Submodule.mem_iSup_of_mem R <| Submodule.mem_iSup_of_mem d <| Submodule.mem_iSup_of_mem h <|
    Submodule.mem_iSup_of_mem hR (LinearMap.mem_range_self _ g)

-- The span of the forms `g ∣[k] diag(p, 1)`, `g` of level `N / p`, for the primes `p ∣ N` (the
-- conclusion of Atkin and Lehner's main lemma) lies in the old subspace.
theorem iSup_range_rescaleLin_prime_le_oldSubmoduleGamma0 :
    (⨆ (p : ℕ) (_ : p.Prime) (hpN : p ∣ N),
      LinearMap.range (rescaleLin (dvd_of_eq (Nat.mul_div_cancel' hpN)) k)) ≤
        oldSubmoduleGamma0 N k := by
  refine iSup_le fun p => iSup_le fun hp => iSup_le fun hpN => ?_
  rintro _ ⟨g, rfl⟩
  exact rescaleLin_mem_oldSubmoduleGamma0 _
    (Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) hp.one_lt).ne g

-- A form that is both old and new is zero: the `Γ₀`, trivial-character analogue of the same
-- statement for `CuspForm.MemNewSubspace` and `CuspForm.peterssonGamma1` on `Γ₁(N)`
-- (`PrimitiveFormsTypeKEpsilon`).
theorem eq_zero_of_mem_oldSubmoduleGamma0_of_mem_newSubmoduleGamma0 {f : CuspForm (Gamma0 N) k}
    (hold : f ∈ oldSubmoduleGamma0 N k) (hnew : f ∈ newSubmoduleGamma0 N k) : f = 0 := by
  by_contra hf
  have hpos := (petersson_self_pos hf).2
  rw [hnew f hold, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

-- A new form is orthogonal to every old form on the right as well: the `Γ₀`, trivial-character
-- analogue of the same statement for `CuspForm.MemNewSubspace` and `CuspForm.peterssonGamma1` on
-- `Γ₁(N)` (`PrimitiveFormsTypeKEpsilon`).
theorem petersson_eq_zero_of_mem_newSubmoduleGamma0_of_mem_oldSubmoduleGamma0
    {f h : CuspForm (Gamma0 N) k}
    (hf : f ∈ newSubmoduleGamma0 N k) (hh : h ∈ oldSubmoduleGamma0 N k) : petersson f h = 0 := by
  rw [petersson_conj_symm, hf h hh, map_zero]

/-- Normalized newforms of weight two on `Γ₀(N)`: for `N ≥ 1`, a cusp form `f = ∑ aₙ qⁿ` of
weight `2` on `Γ₀(N)` is a normalized newform when it lies in the new subspace
(`CuspForm.newSubmoduleGamma0`), `a₁ = 1`, and `T_ℓ f = a_ℓ f` for every prime `ℓ ∤ N`
(`CuspForm.heckeTLin`). Here `aₙ` is `ModularFormClass.qCoeff f n`. -/
def IsGamma0Newform (f : CuspForm (Gamma0 N) 2) : Prop :=
  f ∈ newSubmoduleGamma0 N 2 ∧ qCoeff f 1 = 1 ∧
    ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), heckeTLin 2 hℓ hℓN f = qCoeff f ℓ • f

end CuspForm

end
