/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinWeightOneRep
public import MathlibExt.NumberTheory.ModularForms.EigenformCuspidalOrEisenstein

/-!
# Théorème 4.1 of Deligne–Serre

* `MetaMathlibExt.DeligneSerre41.exists_galoisRep_of_weight_one`: a weight-one eigenform of type
  `(1, ε)` has a Galois representation with the Frobenius traces `a_p` and determinants `ε(p)`,
  irreducible if and only if the form is a cusp form, assuming four explicit hypotheses for the
  inputs that are not in Lean.
-/

@[expose] public section

open CongruenceSubgroup ModularFormClass
open scoped MatrixGroups
open MetaMathlibExt MetaMathlibExt.UniformBoundModL

namespace MetaMathlibExt.DeligneSerre41

/-- **Hecke's description of the eigenvalues from the coefficient decomposition.** If
`EisensteinBasis 1 M ε` holds at every positive level `M` and for every Dirichlet character `ε`
modulo `M`, then `EisensteinEigenvaluesWeightOne` holds: for a nonzero eigenform `f` of type
`(1, ε)` that is not a cusp form, `a_p = χ₁(p) + χ₂(p)` for the primes `p ∤ N`, for Dirichlet
characters `χ₁`, `χ₂` modulo `N` with `χ₁χ₂ = ε`. `EisensteinBasis` is a condition on positive
`q`-coefficients: every form of type `(1, ε)` agrees there with a cusp form plus a finite linear
combination of the coefficient sequences `EisData.coeff`, which need not be coefficients of modular
forms of the given level, and a cusp form whose positive coefficients are such a combination is
zero. The proof is `EisensteinBasis.cuspForm_or_eisenstein` at `k = 1`. Deligne and Serre (§8.1,
p. 525, citing Hecke's *Mathematische Werke*, p. 690) give this formula for an Eisenstein series:
there are characters `χ₁`, `χ₂` of `(ℤ/Nℤ)*` with `χ₁χ₂ = ε` and `a_p = χ₁(p) + χ₂(p)` for
`p ∤ N`. -/
theorem eisensteinEigenvaluesWeightOne_of_basis
    (hB : ∀ (M : ℕ) [NeZero M] (ε : DirichletCharacter ℂ M), EisensteinBasis 1 M ε) :
    EisensteinEigenvaluesWeightOne := by
  intro N _ ε f _ hfε a ha hnc
  rcases EisensteinBasis.cuspForm_or_eisenstein le_rfl (hB N ε) f hfε a
    (fun p hp hpN n => by simpa using ha p hp hpN n) with h | ⟨D, hD⟩
  · exact absurd h hnc
  · refine ⟨D.ψ.changeLevel D.hu, D.φ.changeLevel D.hv, D.mul_eq, fun p hp hpN => ?_⟩
    have hu : IsUnit (p : ZMod N) :=
      (ZMod.isUnit_iff_coprime p N).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
    have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd D.ψ D.hu hu.unit
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd D.φ D.hv hu.unit
    rw [IsUnit.unit_spec, ZMod.cast_natCast D.hu] at e1
    rw [IsUnit.unit_spec, ZMod.cast_natCast D.hv] at e2
    rw [hD p hp hpN, EisensteinBasis.EisData.eigenvalue, e1, e2]
    simp

/-- **Théorème 4.1 of Deligne–Serre.** Let `N ≥ 1`, let `ε` be a Dirichlet character mod `N` with
`ε(-1) = -1`, and let `f ≠ 0` be a form of weight one on `Γ₁(N)` with nebentypus `ε` on `Γ₀(N)`
that is an eigenvector of the `T_p`, `p ∤ N`, with eigenvalues `a p`. Then there is a continuous
representation `ρ : Gal(ℚ̄/ℚ) → GL₂(ℂ)` with finite image, trivial on the inertia groups at the
primes `p ∤ N`, with `Tr ρ(σ) = a p` and `det ρ(σ) = ε(p)` for every arithmetic Frobenius element
`σ` at a maximal ideal of `Z̄` over `p ∤ N`; it is irreducible (no line of `ℂ²` is stable under
every `ρ(σ)`) if and only if `f` is a cusp form. This is the conclusion of the statement
`ModularForm.exists_galoisRep_trace_det_frob_of_weight_one`, with the same hypotheses on `f`.

This is conditional on explicit hypotheses for the inputs that are not in Lean: Deligne's Théorème
6.1 (`Deligne61`); the Chebotarev density theorem (`ChebotarevDensity`); at every positive level
`M`, not only at `N`, an integral structure on the modular forms of weight one on `Γ₁(M)`
(`ModularForm.HasIntegralStructureGamma1`), where Proposition 2.7 of Deligne–Serre (p. 512) gives
the lattice and its base change, (2.7.1)–(2.7.2), for cusp forms only, and the complex spanning that
`ModularForm.HasIntegralStructureGamma1` also asks for all modular forms is an additional
hypothesis; and, at every positive level `M` and for every Dirichlet character modulo `M`, the
coefficient decomposition `EisensteinBasis` in weight one. That decomposition is a condition on
positive `q`-coefficients: every form of the given type agrees there with a cusp form plus a finite
linear combination of the coefficient sequences `EisData.coeff`, which need not be coefficients of
modular forms of the given level, and a cusp form whose positive coefficients are such a
combination is zero. Hecke's description of the eigenvalues of a form that is not a cusp form
follows from it (`eisensteinEigenvaluesWeightOne_of_basis`): `a_p = χ₁(p) + χ₂(p)` for the primes
`p ∤ N`, for Dirichlet characters `χ₁`, `χ₂` modulo `N` with `χ₁χ₂ = ε`. Rankin's bound is proved
(`RankinBoundNebentypus.rankin511`). A cusp form is `exists_galoisRep_of_cuspForm` (§8.2–8.7) and
any other form `exists_galoisRep_of_not_cuspForm` (§8.1). The hypothesis `ε(-1) = -1` holds for
every nonzero form of type `(1, ε)` and is not used.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Théorème 4.1 and (4.1.1), pp. 513–514, proved in §8.1–8.7. -/
theorem exists_galoisRep_of_weight_one (hDel : DeligneSerre67.Deligne61)
    (hCheb : ChebotarevDensity)
    (hΓ : ∀ (M : ℕ) [NeZero M], ModularForm.HasIntegralStructureGamma1 M 1)
    (hB : ∀ (M : ℕ) [NeZero M] (ε : DirichletCharacter ℂ M), EisensteinBasis 1 M ε)
    (N : ℕ) [NeZero N] (ε : DirichletCharacter ℂ N) (_hε : ε (-1) = -1)
    (f : ModularForm (Gamma1 N) 1) (hf : f ≠ 0)
    (hfε : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ τ : UpperHalfPlane,
      f (γ • τ) =
        ε ((γ 1 1 : ℤ) : ZMod N) * ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) * f τ))
    (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ,
      qCoeff f (p * n) + ε (p : ZMod N) * (if p ∣ n then qCoeff f (n / p) else 0) =
        a p * qCoeff f n) :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) ℂ,
      Continuous ρ ∧ (Set.range ρ).Finite ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} →
          (∀ σ ∈ 𝔭.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), ρ σ = 1) ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ 𝔭 →
            (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).trace = a p ∧
              (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).det = ε (p : ZMod N)) ∧
      ((∀ w : Fin 2 → ℂ, w ≠ 0 →
          ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ c : ℂ,
            (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w ≠ c • w) ↔
        ∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) := by
  by_cases hc : ∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f
  · obtain ⟨ρ, h1, h2, h3, h4⟩ :=
      exists_galoisRep_of_cuspForm hDel hCheb hΓ N ε f hf hfε a ha hc
    exact ⟨ρ, h1, h2, h3, iff_of_true h4 hc⟩
  · obtain ⟨ρ, h1, h2, h3, h4⟩ :=
      exists_galoisRep_of_not_cuspForm (eisensteinEigenvaluesWeightOne_of_basis hB) ε f hf
      (WeightOneGaloisBridges.hasNebentypus_of_law hfε) a ha hc
    exact ⟨ρ, h1, h2, h3, iff_of_false h4 hc⟩

end MetaMathlibExt.DeligneSerre41
