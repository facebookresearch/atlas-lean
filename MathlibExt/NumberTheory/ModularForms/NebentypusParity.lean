/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon

/-!
# The nebentypus of a nonzero modular form has the parity of the weight

If a nonzero modular form `f` of weight `k` on `Γ₁(N)` has nebentypus `χ`, that is,
`f ((a z + b) / (c z + d)) = χ(d) (c z + d) ^ k f(z)` for all `(a, b; c, d) ∈ Γ₀(N)`, then
`χ(-1) = (-1) ^ k` (`ModularForm.HasNebentypus.neg_one_eq`); the same holds for cusp forms
(`CuspForm.HasNebentypus.neg_one_eq`). Indeed `-1 ∈ Γ₀(N)` fixes every point of the upper
half-plane, so the transformation law for `-1` reads `f = χ(-1) (-1) ^ k f`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530: §1.5, p. 509 ("si ε et k n'étaient pas de même parité, cette formule
  entraînerait f = 0").
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups

namespace ModularForm

variable {N : ℕ} {k : ℤ}

/-- The parity argument for a function `F` on the upper half-plane with the transformation law of
nebentypus `χ` in weight `k`: if `F` is not identically zero, then `χ(-1) = (-1) ^ k`. -/
theorem neg_one_eq_of_transform (χ : DirichletCharacter ℂ N) (F : ℍ → ℂ)
    (hF : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ τ : ℍ,
      F (γ • τ) =
        χ ((γ 1 1 : ℤ) : ZMod N) * ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ k * F τ))
    {τ : ℍ} (hτ : F τ ≠ 0) : χ (-1) = (-1) ^ k := by
  have hmem : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp
  have h := hF (-1) hmem τ
  have hτ' : (-1 : SL(2, ℤ)) • τ = τ := by simp
  rw [hτ'] at h
  have h1 : χ (-1) * (-1 : ℂ) ^ k = 1 := by
    have h' : F τ = (χ (-1) * (-1 : ℂ) ^ k) * F τ := by
      convert h using 1
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
        Matrix.neg_apply, Matrix.one_apply_eq]
      simp [mul_assoc]
    exact mul_right_cancel₀ hτ (h'.symm.trans (one_mul (F τ)).symm)
  have hk : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
    rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
  calc χ (-1) = χ (-1) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by rw [hk, mul_one]
    _ = (χ (-1) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
    _ = (-1) ^ k := by rw [h1, one_mul]

/-- **The nebentypus of a nonzero modular form has the parity of the weight.** Let $N \ge 1$ and
$k$ be integers, $\chi$ a Dirichlet character modulo $N$, and $f$ a nonzero modular form of weight
$k$ for $\Gamma_1(N)$ with nebentypus $\chi$:
$$f\left(\frac{az+b}{cz+d}\right) = \chi(d)\,(cz+d)^k f(z) \qquad
\text{for all } \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N).$$
Then $\chi(-1) = (-1)^k$. The statement holds for every $N$.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.5, p. 509. -/
theorem HasNebentypus.neg_one_eq {χ : DirichletCharacter ℂ N} {f : ModularForm (Gamma1 N) k}
    (hf : HasNebentypus χ f) (hf0 : f ≠ 0) : χ (-1) = (-1) ^ k := by
  by_contra hne
  exact hf0 (hf.eq_zero_of_ne hne)

end ModularForm

namespace CuspForm

variable {N : ℕ} {k : ℤ}

/-- **The nebentypus of a nonzero cusp form has the parity of the weight.** Let $N \ge 1$ and $k$
be integers, $\chi$ a Dirichlet character modulo $N$, and $f$ a nonzero cusp form of weight $k$ for
$\Gamma_1(N)$ with nebentypus $\chi$ (`CuspForm.HasNebentypus`):
$$f\left(\frac{az+b}{cz+d}\right) = \chi(d)\,(cz+d)^k f(z) \qquad
\text{for all } \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N).$$
Then $\chi(-1) = (-1)^k$. The statement holds for every $N$.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.5, p. 509. -/
theorem HasNebentypus.neg_one_eq {χ : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) k}
    (hf : HasNebentypus χ f) (hf0 : f ≠ 0) : χ (-1) = (-1) ^ k := by
  obtain ⟨τ, hτ⟩ : ∃ τ, f τ ≠ 0 := not_forall.1 fun h => hf0 (CuspForm.ext h)
  exact ModularForm.neg_one_eq_of_transform χ f hf hτ

end CuspForm

end
