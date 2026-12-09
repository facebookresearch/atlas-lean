/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinEigenvalues
public import MathlibExt.NumberTheory.ModularForms.EisensteinWeightOneRep

/-!
# Hecke's description of the eigenvalues of a weight-one form that is not a cusp form

* `MetaMathlibExt.DeligneSerre41.eisensteinEigenvaluesWeightOne`: a weight-one eigenform that is
  not a cusp form has `a_p = χ₁(p) + χ₂(p)` at the primes `p ∤ N`, for Dirichlet characters `χ₁`,
  `χ₂` mod `N` with `χ₁ χ₂ = ε`; that is, `EisensteinEigenvaluesWeightOne` holds. It is the case
  `k = 1` of `ModularForm.exists_dirichletCharacters_of_not_cuspForm`, proved through the constant
  terms at the cusps.
* `MetaMathlibExt.DeligneSerre41.exists_galoisRep_of_not_cuspForm_unconditional`: Théorème 4.1
  of Deligne–Serre for a weight-one eigenform that is not a cusp form, with no hypothesis on the
  eigenvalues: `exists_galoisRep_of_not_cuspForm` with its hypothesis discharged by
  `eisensteinEigenvaluesWeightOne`.
-/

@[expose] public section

open CongruenceSubgroup ModularFormClass

namespace MetaMathlibExt.DeligneSerre41

local notation "GQ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- **Eigenvalues of a weight-one eigenform that is not a cusp form** (Hecke). If a nonzero form
`f` of type `(1, ε)` on `Γ₁(N)`, an eigenvector of the `T_p`, `p ∤ N`, with eigenvalues `a p`, is
not a cusp form, then there are Dirichlet characters `χ₁`, `χ₂` mod `N` with `χ₁ χ₂ = ε` and
`a p = χ₁(p) + χ₂(p)` for every prime `p ∤ N`: the hypothesis `EisensteinEigenvaluesWeightOne`
holds. This is the case `k = 1` of `ModularForm.exists_dirichletCharacters_of_not_cuspForm`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.1, p. 525 ("Si f est une série d'Eisenstein, il existe des caractères χ₁ et
χ₂ de (Z/NZ)* tels que χ₁.χ₂ = ε et que a_p = χ₁(p)+χ₂(p) pour p ∤ N (cf. [9], p. 690)"), for
the statement. Deligne–Serre attribute the result to Hecke: their [9] is E. Hecke, *Mathematische
Werke* (2nd ed.), Vandenhoeck und Ruprecht, Göttingen, 1970, which was not read; p. 690 is cited
through Deligne–Serre. The proof is given by `exists_dirichletCharacters_of_not_cuspForm`,
through the constant terms at the cusps. -/
theorem eisensteinEigenvaluesWeightOne : EisensteinEigenvaluesWeightOne := by
  intro N _ ε f _ hfε a ha hnc
  obtain ⟨ψ, χ, hψχ, hval⟩ := ModularForm.exists_dirichletCharacters_of_not_cuspForm hfε
    (a := a) (fun p hp hpN n => by simpa using ha p hp hpN n) hnc
  exact ⟨ψ, χ, hψχ, fun p hp hpN => by simpa using hval p hp hpN⟩

variable {N : ℕ} [NeZero N]

/-- **Théorème 4.1 of Deligne–Serre for a form that is not a cusp form.** Let `f ≠ 0` be a form of
type `(1, ε)` on `Γ₁(N)` that is an eigenvector of the `T_p`, `p ∤ N`, with eigenvalues `a p`,
and is not a cusp form. Then there is a continuous representation `ρ : Gal(ℚ̄/ℚ) → GL₂(ℂ)` with
finite image, trivial on the inertia groups at the primes `p ∤ N`, with `Tr ρ(σ) = a p` and
`det ρ(σ) = ε(p)` for every arithmetic Frobenius element `σ` at a maximal ideal of `Z̄` over
`p ∤ N`, and reducible: some nonzero vector is an eigenvector of every `ρ(σ)`. This is
`exists_galoisRep_of_not_cuspForm` with its hypothesis `EisensteinEigenvaluesWeightOne` (Hecke's
description of the eigenvalues) discharged by `eisensteinEigenvaluesWeightOne`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.1, p. 525, for the statement. The proof is given by
`exists_dirichletCharacters_of_not_cuspForm`, through the constant terms at the cusps. -/
theorem exists_galoisRep_of_not_cuspForm_unconditional (ε : DirichletCharacter ℂ N)
    (f : ModularForm (Gamma1 N) 1) (hf : f ≠ 0) (hfε : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n)
    (hnc : ¬∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) :
    ∃ ρ : GQ →* GL (Fin 2) ℂ,
      Continuous ρ ∧ (Set.range ρ).Finite ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} →
          (∀ σ ∈ 𝔭.inertia GQ, ρ σ = 1) ∧
          ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
            (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).trace = a p ∧
              (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).det = ε (p : ZMod N)) ∧
      ¬∀ w : Fin 2 → ℂ, w ≠ 0 →
        ∃ σ : GQ, ∀ c : ℂ, (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w ≠ c • w :=
  exists_galoisRep_of_not_cuspForm eisensteinEigenvaluesWeightOne ε f hf hfε a ha hnc

end MetaMathlibExt.DeligneSerre41
