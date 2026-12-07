/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.TheoremSixSeven
public import MathlibExt.NumberTheory.NumberField.LocalRingComplex
public import MathlibExt.NumberTheory.ModularForms.UniformBoundModL

/-!
# The representations modulo `ℓ` of a weight-one eigenform at places of degree one

* `MetaMathlibExt.ResidualFamily.exists_zmod_rep`: Théorème 6.7 over the valuation ring of a number
  field at a place of degree one, transported to `GL₂(ℤ/ℓℤ)`.
-/

@[expose] public section

open CongruenceSubgroup ModularFormClass NumberField IsDedekindDomain Polynomial
open MetaMathlibExt.DeligneSerre67 MetaMathlibExt.NumberFieldLocalRing
open MetaMathlibExt.UniformBoundModL MetaMathlibExt.CongruentForms

namespace MetaMathlibExt.ResidualFamily

local notation "GQ" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

-- A ring homomorphism from a field to `ZMod ℓ` is bijective.
theorem bijective_toZMod {F : Type*} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] (ψ : F →+* ZMod ℓ) :
    Function.Bijective ψ :=
  ⟨ψ.injective, fun z ↦ ⟨(z.val : F), by rw [map_natCast, ZMod.natCast_zmod_val]⟩⟩

-- `det(1 - gT)` after a ring homomorphism, for `2 × 2` matrices.
theorem charpolyRev_map_fin_two {F R : Type*} [CommRing F] [CommRing R] (ψ : F →+* R)
    (M : Matrix (Fin 2) (Fin 2) F) :
    (M.map ψ).charpolyRev = frobPoly (ψ M.trace) (ψ M.det) := by
  rw [Matrix.charpolyRev_fin_two, frobPoly, Matrix.trace_fin_two, Matrix.trace_fin_two,
    Matrix.det_fin_two, Matrix.det_fin_two]
  simp [map_add, map_sub, map_mul]

/-- **Théorème 6.7 at a place of degree one, over `ℤ/ℓℤ`.** Let `K` be a number field with an
embedding `σK : K → ℂ`, `v` a prime of `𝓞 K` of degree one over `ℓ`, given by a surjection
`r : 𝓞 K → ℤ/ℓℤ` with kernel `v`, and `g` a form of type `(1, ε)` on `Γ₁(N)` whose coefficients,
whose eigenvalues `a p` for the `T_p`, `p ∤ N`, and the values of `ε` lie in `σK(𝓞 K)`, with some
coefficient not in `v`. Assuming Deligne's Théorème 6.1 (`Deligne61`) and Chebotarev
(`ChebotarevFrob`), there is a semisimple `ρ : Gal(ℚ̄/ℚ) → GL₂(ℤ/ℓℤ)` with open kernel, unramified
outside `Nℓ`, with `det(1 - ρ(σ)T) = 1 - r(a_p) T + r(ε(p)) T²` at the Frobenius elements at
`p ∤ Nℓ`.

This applies Théorème 6.7 (`exists_isAttached_of_isDatum`) to `g` over the valuation ring of `K`
at `v` (`NumberFieldLocalRing.localRing`), whose residue field is `ℤ/ℓℤ`, and transports the
representation along `k_f ≅ ℤ/ℓℤ`; semisimplicity descends by `isSemisimpleModule_asModule_of_map`.
These are the representations `ρ_ℓ` of §8.2 of Deligne–Serre.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.2, p. 525. -/
theorem exists_zmod_rep (hDel : Deligne61) (hCheb : FrobeniusFillsImage.ChebotarevFrob)
    {K : Type*} [Field K] [NumberField K] (σK : K →+* ℂ) {N : ℕ} [NeZero N]
    {ε : DirichletCharacter ℂ N} {g : ModularForm (Gamma1 N) 1}
    (hgε : ModularForm.HasNebentypus ε g) (a e : ℕ → 𝓞 K)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff g (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff g (n / p) else 0) = σK (a p) * qCoeff g n)
    (he : ∀ p : ℕ, σK (e p) = ε (p : ZMod N)) (hεK : ∀ d : ZMod N, ∃ x : 𝓞 K, σK x = ε d)
    (hcoef : ∀ n, ∃ x : 𝓞 K, σK x = qCoeff g n) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (v : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K →+* ZMod ℓ) (hr : Function.Surjective r)
    (hker : RingHom.ker r = v.asIdeal) {n₀ : ℕ} {x₀ : 𝓞 K} (hx₀ : σK x₀ = qCoeff g n₀)
    (hx₀v : x₀ ∉ v.asIdeal) :
    ∃ ρ : GQ →* GL (Fin 2) (ZMod ℓ),
      IsSemisimpleModule (MonoidAlgebra (ZMod ℓ) GQ)
        (Representation.asModule ((Matrix.GeneralLinearGroup.stdRep (Fin 2) (ZMod ℓ)).comp ρ)) ∧
      IsOpen (ρ.ker : Set GQ) ∧
      ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} →
          (∀ σ ∈ 𝔭.inertia GQ, ρ σ = 1) ∧
          ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
            (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev =
              (frobPoly (a p) (e p)).map r := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set O := localRing σK v
  have hcoe : ∀ x : 𝓞 K, ((algebraMap (𝓞 K) O x : O) : ℂ) = σK x := fun _ ↦ rfl
  have hinj : ∀ y z : O, (y : ℂ) = z → y = z := fun y z h ↦ Subtype.ext h
  have hℓO : (ℓ : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [← map_natCast (algebraMap (𝓞 K) O), algebraMap_mem_maximalIdeal_iff, ← hker,
      RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  set a' : ℕ → IsLocalRing.ResidueField O := fun p ↦ IsLocalRing.residue O (algebraMap _ O (a p))
  have hD : IsDatum O N ℓ 1 ε g a' := by
    refine ⟨le_rfl, fun d ↦ ?_, hgε, fun n ↦ ?_, ⟨n₀, ?_⟩, fun p hp hpN n ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hεK d; exact hx ▸ coe_mem σK v x
    · obtain ⟨x, hx⟩ := hcoef n; exact hx ▸ coe_mem σK v x
    · rintro ⟨m, hm, hmc⟩
      have : m = algebraMap (𝓞 K) O x₀ := hinj _ _ (by rw [hmc, hcoe, hx₀])
      exact hx₀v ((algebraMap_mem_maximalIdeal_iff σK v x₀).1 (this ▸ hm))
    · obtain ⟨x, hx⟩ := hcoef n
      have hpN' : ¬p ∣ N := fun h ↦ hpN (Dvd.dvd.mul_right h ℓ)
      refine ⟨algebraMap _ O (a p * x), algebraMap _ O x, ?_, by rw [hcoe, hx], ?_⟩
      · rw [hcoe, show ((a p * x : 𝓞 K) : K) = (a p : K) * x from rfl, map_mul, hx, heckeCoeff,
          Nat.sub_self, pow_zero, mul_one, ha p hp hpN' n]
      · simp only [a', map_mul]
  obtain ⟨F, _, ρ₀, ι, hι, hss, hopen, hfrob⟩ := exists_isAttached_of_isDatum hDel hCheb hℓ hℓO hD
  set ψ : F →+* ZMod ℓ := (resZModEquiv σK v r hr hker).toRingHom.comp ι
  set eψ : F ≃+* ZMod ℓ := RingEquiv.ofBijective ψ (bijective_toZMod ψ)
  have hres : ∀ x : 𝓞 K, resZModEquiv σK v r hr hker
      (IsLocalRing.residue O (algebraMap _ O x)) = r x := resZModEquiv_residue σK v r hr hker
  have hmapinj : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) ψ) :=
    fun A B h ↦ Matrix.GeneralLinearGroup.ext fun i j ↦ ψ.injective (by
      rw [← Matrix.GeneralLinearGroup.map_apply, ← Matrix.GeneralLinearGroup.map_apply, h])
  refine ⟨(Matrix.GeneralLinearGroup.map ψ).comp ρ₀, ?_, ?_, fun p hp hpNℓ 𝔭 h𝔭 hp𝔭 ↦ ?_⟩
  · -- semisimplicity descends along the isomorphism `ZMod ℓ ≃ F`
    let : Algebra (ZMod ℓ) F := eψ.symm.toRingHom.toAlgebra
    have hbij : Function.Bijective (algebraMap (ZMod ℓ) F) := eψ.symm.bijective
    let eA : ZMod ℓ ≃ₐ[ZMod ℓ] F := AlgEquiv.ofBijective (Algebra.ofId (ZMod ℓ) F) hbij
    have := IsGalois.self (ZMod ℓ)
    have : IsGalois (ZMod ℓ) F := IsGalois.of_algEquiv eA
    have : FiniteDimensional (ZMod ℓ) F := LinearEquiv.finiteDimensional eA.toLinearEquiv
    have hcomp : (Matrix.GeneralLinearGroup.map (algebraMap (ZMod ℓ) F)).comp
        ((Matrix.GeneralLinearGroup.map ψ).comp ρ₀) = ρ₀ :=
      MonoidHom.ext fun σ ↦ Matrix.GeneralLinearGroup.ext fun i j ↦ by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Matrix.GeneralLinearGroup.map_apply,
          Matrix.GeneralLinearGroup.map_apply]
        exact eψ.symm_apply_apply _
    have : IsSemisimpleModule (MonoidAlgebra F GQ) (Representation.asModule
        ((Matrix.GeneralLinearGroup.stdRep (Fin 2) F).comp
          ((Matrix.GeneralLinearGroup.map (algebraMap (ZMod ℓ) F)).comp
            ((Matrix.GeneralLinearGroup.map ψ).comp ρ₀)))) := by
      rw [hcomp]; exact hss
    exact Matrix.GeneralLinearGroup.isSemisimpleModule_asModule_of_map (K := F) _
  · have hk : ((Matrix.GeneralLinearGroup.map ψ).comp ρ₀).ker = ρ₀.ker := by
      ext σ
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, ← map_one
        (Matrix.GeneralLinearGroup.map (n := Fin 2) ψ), hmapinj.eq_iff]
    rw [hk]; exact hopen
  · obtain ⟨hin, hfr⟩ := hfrob p hp hpNℓ 𝔭 h𝔭 hp𝔭
    refine ⟨fun σ hσ ↦ by rw [MonoidHom.comp_apply, hin σ hσ, map_one], fun σ hσ ↦ ?_⟩
    obtain ⟨htr, y, hy, hdet⟩ := hfr σ hσ
    have hmat : ((Matrix.GeneralLinearGroup.map ψ (ρ₀ σ) : GL (Fin 2) (ZMod ℓ)) :
        Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = (ρ₀ σ : Matrix (Fin 2) (Fin 2) F).map ψ := by
      ext i j; exact Matrix.GeneralLinearGroup.map_apply ψ i j _
    rw [MonoidHom.comp_apply, hmat, charpolyRev_map_fin_two]
    have hy' : y = algebraMap _ O (e p) :=
      hinj _ _ (by rw [hy, hcoe, he, Nat.sub_self, pow_zero, mul_one])
    have h1 : ψ ((ρ₀ σ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).trace = r (a p) := by
      change resZModEquiv σK v r hr hker (ι _) = _
      rw [htr]; exact hres (a p)
    have h2 : ψ ((ρ₀ σ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = r (e p) := by
      change resZModEquiv σK v r hr hker (ι _) = _
      rw [hdet, hy']; exact hres (e p)
    rw [h1, h2]
    simp [frobPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]

end MetaMathlibExt.ResidualFamily
