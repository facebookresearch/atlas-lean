/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ResidualFamilyZMod
public import MathlibExt.NumberTheory.NumberField.DegreeOnePrimes
public import MathlibExt.NumberTheory.ModularForms.WeightOneCuspidalAssembly
public import MathlibExt.NumberTheory.ModularForms.IrreducibilityWeightOne
public import MathlibExt.NumberTheory.ModularForms.XEtaOfRankin
public import MathlibExt.NumberTheory.ModularForms.RankinBoundNebentypus
public import MathlibExt.NumberTheory.ModularForms.IntegralModelWeightOne

/-!
# Théorème 4.1 of Deligne–Serre for cusp forms

* `MetaMathlibExt.DeligneSerre41.exists_galoisRep_of_cuspForm`: a weight-one cuspidal eigenform has
  an irreducible Galois representation `Gal(ℚ̄/ℚ) → GL₂(ℂ)` with finite image, unramified outside
  `N`, with Frobenius traces `a_p` and determinants `ε(p)`, conditional on explicit hypotheses.
-/

@[expose] public section

open CongruenceSubgroup ModularFormClass NumberField IsDedekindDomain Polynomial MatrixGroups Matrix
open MetaMathlibExt MetaMathlibExt.UniformBoundModL

namespace MetaMathlibExt.WeightOneGaloisBridges

/-- The transformation law of Théorème 4.1's statement is `HasNebentypus` in weight one. -/
theorem hasNebentypus_of_law {N : ℕ} [NeZero N] {ε : DirichletCharacter ℂ N}
    {f : ModularForm (Gamma1 N) 1}
    (hfε : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ τ : UpperHalfPlane,
      f (γ • τ) =
        ε ((γ 1 1 : ℤ) : ZMod N) * ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) * f τ)) :
    ModularForm.HasNebentypus ε f := fun γ hγ τ ↦ by
  rw [hfε γ hγ τ, zpow_one]

/-- A homomorphism from a compact group with open kernel is continuous with finite range. -/
theorem continuous_and_finite_of_isOpen_ker {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H] (ρ : G →* H)
    (hopen : IsOpen (ρ.ker : Set G)) : Continuous ρ ∧ (Set.range ρ).Finite := by
  refine ⟨IsLocallyConstant.continuous ?_, ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
    have hU : IsOpen ((fun y ↦ x⁻¹ * y) ⁻¹' (ρ.ker : Set G)) :=
      hopen.preimage (continuous_const.mul continuous_id)
    filter_upwards [hU.mem_nhds (show x⁻¹ * x ∈ (ρ.ker : Set G) by
      rw [inv_mul_cancel]; exact ρ.ker.one_mem)] with y hy
    have hy' : ρ (x⁻¹ * y) = 1 := hy
    rw [map_mul, map_inv, inv_mul_eq_one] at hy'
    exact hy'.symm
  · have := Subgroup.quotient_finite_of_isOpen ρ.ker hopen
    have : Finite ρ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv
    rw [← MonoidHom.coe_range]
    exact Set.toFinite _

/-- No stable line gives irreducibility in Théorème 4.1's per-vector form. -/
theorem irreducible_of_not_stable_line {G : Type*} [Group G] (ρ : G →* GL (Fin 2) ℂ)
    (h : ∀ L : Submodule ℂ (Fin 2 → ℂ), Module.finrank ℂ L = 1 →
      ¬∀ σ, ∀ v ∈ L, (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ L) :
    ∀ w : Fin 2 → ℂ, w ≠ 0 →
      ∃ σ : G, ∀ c : ℂ, (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w ≠ c • w := by
  intro w hw
  by_contra hcon
  push Not at hcon
  refine h (ℂ ∙ w) (finrank_span_singleton hw) fun σ v hv ↦ ?_
  obtain ⟨c, hc⟩ := hcon σ
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [Matrix.mulVec_smul, hc, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)

/-- A finite set of values pulls back along an injective map: for an injective `σ : R → S` and a
finite set `Y` in `S`, some finite set `Y'` in `R` contains every `x` with `σ x ∈ Y`. -/
theorem exists_finset_of_injective {R S : Type*} {σ : R → S}
    (hσ : Function.Injective σ) (Y : Finset S) : ∃ Y' : Finset R, ∀ x, σ x ∈ Y → x ∈ Y' := by
  classical
  exact ⟨Y.preimage σ hσ.injOn, fun _ hx ↦ Finset.mem_preimage.2 hx⟩

end MetaMathlibExt.WeightOneGaloisBridges

namespace MetaMathlibExt.DeligneSerre41

local notation "GQ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- `frobPoly` commutes with ring homomorphisms. -/
theorem frobPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a e : R) :
    (frobPoly a e).map φ = frobPoly (φ a) (φ e) := by
  simp [frobPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]

/-- **The integral model of a weight-one eigenform, with its Galois conjugates, from the integral
structure.** If the modular forms of weight one on every `Γ₁(N)` have the integral structure
`ModularForm.HasIntegralStructureGamma1 N 1`, then `IntegralModelWeightOne` holds. That is: for
every nonzero form `f` of type `(1, ε)` on `Γ₀(N)` that is an eigenvector of the `T_p`, `p ∤ N`,
with eigenvalues `a p`, there are a number field `K` with an embedding `σK : K → ℂ` and a nonzero
form `g` of type `(1, ε)` with the same eigenvalues, such that the `q`-coefficients of `g`, the
`a p` and the values of `ε` are the images under `σK` of integers of `K`; and for every embedding
`τ : K → ℂ` there is a nonzero eigenform `gτ`, the conjugate of `g` by `τ`, with character
`τ ∘ e'` (for `e'` the integers of `K` giving the values of `ε`), whose `q`-coefficients and
eigenvalues are the images under `τ` of those of `g`. The forms `g` and `gτ` are cusp forms when
`f` is one. At each level `N` this is
`IntegralModelWeightOne.integralModelWeightOne_of_hasIntegralStructure`.

Proposition 2.7 of Deligne–Serre (p. 512) gives the lattice and its base change, (2.7.1)–(2.7.2),
for cusp forms only; the complex spanning that `ModularForm.HasIntegralStructureGamma1` also asks
for all modular forms is an additional hypothesis.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Proposition 2.7 and its proof, p. 512. -/
theorem integralModelWeightOne_of_forall_hasIntegralStructure
    (hΓ : ∀ (N : ℕ) [NeZero N], ModularForm.HasIntegralStructureGamma1 N 1) :
    IntegralModelWeightOne := fun N _ _ _ hf0 hf a ha ↦
  MetaMathlibExt.IntegralModelWeightOne.integralModelWeightOne_of_hasIntegralStructure (hΓ N)
    hf0 hf a ha

/-- **Théorème 4.1 of Deligne–Serre, cuspidal case.** Let `N ≥ 1`, `ε` a Dirichlet character mod
`N`, and `f ≠ 0` a cusp form of weight one on `Γ₁(N)` of type `(1, ε)` on `Γ₀(N)` that is an
eigenvector of the Hecke operators `T_p`, `p ∤ N`, with eigenvalues `a p`. Then there is a
continuous representation `ρ : Gal(ℚ̄/ℚ) → GL₂(ℂ)` with finite image, unramified at every prime
`p ∤ N`, with `Tr ρ(Frob_p) = a_p` and `det ρ(Frob_p) = ε(p)` for every prime `p ∤ N`, and `ρ` is
irreducible. The hypotheses and conclusion are those of the cuspidal half of
`ModularForm.exists_galoisRep_trace_det_frob_of_weight_one` (the condition `ε(-1) = -1` is not
needed).

This is conditional on three explicit hypotheses: Deligne's Théorème 6.1 (`Deligne61`), the
Chebotarev density theorem (`ChebotarevDensity`) and an integral structure
on the modular forms of weight one on every `Γ₁(N)` (`ModularForm.HasIntegralStructureGamma1`).
Proposition 2.7 of Deligne–Serre (p. 512) gives the lattice and its base change, (2.7.1)–(2.7.2),
for cusp forms only; the complex spanning that `ModularForm.HasIntegralStructureGamma1` also asks
for all modular forms is an additional hypothesis, not part of (2.7.1)–(2.7.2). The integral model
of §2.7 with its conjugates comes
from that structure (`IntegralModelWeightOne.integralModelWeightOne_of_hasIntegralStructure`),
Rankin's bound is proved (`RankinBoundNebentypus.rankin511`), and the sets `X_η` of §5 are obtained
from it (`xEta_of_rankin`); the class field theory of §8.7 is replaced by Chebotarev density
(`ChebotarevCharacterSums.norm_tsum_le_of_chebotarev`). The proof is §8 of Deligne–Serre: Théorème
6.7 at places of degree one (`ResidualFamily.exists_zmod_rep`), the uniform bound of Lemme 8.4
(`exists_card_range_le_uniform`), the lift of §§8.5–8.6
(`WeightOneCuspidalAssembly.exists_galoisRep_complex`) over a field containing the roots of unity of
order `⌈A⌉!`, and the irreducibility of §8.7
(`IrreducibilityWeightOne.not_stable_line_of_weight_one`).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Théorème 4.1, pp. 513–514, and §8, pp. 525–527. -/
theorem exists_galoisRep_of_cuspForm (hDel : DeligneSerre67.Deligne61) (hCheb : ChebotarevDensity)
    (hΓ : ∀ (N : ℕ) [NeZero N], ModularForm.HasIntegralStructureGamma1 N 1)
    (N : ℕ) [NeZero N] (ε : DirichletCharacter ℂ N)
    (f : ModularForm (Gamma1 N) 1) (hf : f ≠ 0)
    (hfε : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ τ : UpperHalfPlane,
      f (γ • τ) =
        ε ((γ 1 1 : ℤ) : ZMod N) * ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) * f τ))
    (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ,
      qCoeff f (p * n) + ε (p : ZMod N) * (if p ∣ n then qCoeff f (n / p) else 0) =
        a p * qCoeff f n)
    (hcusp : ∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) :
    ∃ ρ : GQ →* GL (Fin 2) ℂ,
      Continuous ρ ∧ (Set.range ρ).Finite ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} →
          (∀ σ ∈ 𝔭.inertia GQ, ρ σ = 1) ∧
          ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
            (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).trace = a p ∧
              (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).det = ε (p : ZMod N)) ∧
      ∀ w : Fin 2 → ℂ, w ≠ 0 →
        ∃ σ : GQ, ∀ c : ℂ, (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w ≠ c • w := by
  classical
  have hR := RankinBoundNebentypus.rankin511
  have hInt := integralModelWeightOne_of_forall_hasIntegralStructure hΓ
  have hfN := WeightOneGaloisBridges.hasNebentypus_of_law hfε
  -- an integral eigenform `g` with the same eigenvalues (DS §2.7)
  obtain ⟨K, _, _, σK, a₀, e₀', b, g, ha₀', he₀', hg0, hgε, hga, hgb, -, -⟩ :=
    hInt N ε f hf hfN a ha
  have hgcoef : ∀ n, ∃ x : 𝓞 K, σK x = qCoeff g n := fun n ↦ ⟨b n, hgb n⟩
  have ha₀ : ∀ p : ℕ, p.Prime ∧ ¬p ∣ N → σK (a₀ p) = a p := fun p h ↦ ha₀' p h.1 h.2
  set e₀ : ℕ → 𝓞 K := fun p ↦ e₀' (p : ZMod N)
  have hσinj : Function.Injective fun x : 𝓞 K ↦ σK x :=
    σK.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  -- Lemme 8.4: a bound `A` for every family of representations mod `ℓ` with these polynomials
  have he : (Set.range e₀).Finite :=
    (Set.finite_range e₀').subset (Set.range_subset_iff.2 fun p ↦ ⟨_, rfl⟩)
  have hX : ∀ η > 0, ∃ X : Set ℕ, UpperDensityLE X η ∧
      ∃ Y : Finset (𝓞 K), ∀ p : ℕ, p.Prime → ¬p ∣ N → p ∉ X → a₀ p ∈ Y := fun η hη ↦ by
    obtain ⟨X, hXd, Y, hY⟩ := xEta_of_rankin hR hInt N ε f hcusp hf hfN a ha η hη
    obtain ⟨Y', hY'⟩ := WeightOneGaloisBridges.exists_finset_of_injective hσinj Y
    exact ⟨X, hXd, Y', fun p hp hpN hpX ↦ hY' _ (by rw [ha₀ p ⟨hp, hpN⟩]; exact hY p hp hpN hpX)⟩
  obtain ⟨A, hA⟩ := exists_card_range_le_uniform hCheb a₀ e₀ he hX
  -- the field `K'` generated by `σK(K)` and the roots of unity of order `⌈A⌉!`
  set K₀ : IntermediateField ℚ ℂ := σK.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ K₀ :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField σK.toRatAlgHom).toLinearEquiv
  obtain ⟨K', hK'fd, hle, s, hs⟩ :=
    DegreeOnePrimes.exists_roots_of_unity K₀ (Nat.factorial_pos ⌈A⌉₊)
  have : NumberField K' := { to_finiteDimensional := hK'fd }
  set σK' : K' →+* ℂ := K'.val.toRingHom
  set φ : K →+* K' := (σK.codRestrict K'.toSubfield fun x ↦ hle ⟨x, rfl⟩)
  set ι : 𝓞 K →+* 𝓞 K' := RingOfIntegers.mapRingHom φ
  have hι : ∀ x : 𝓞 K, σK' (ι x) = σK x := fun _ ↦ rfl
  have hσ'inj : Function.Injective fun x : 𝓞 K' ↦ σK' x :=
    σK'.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K') K')
  set a₁ : ℕ → 𝓞 K' := fun p ↦ ι (a₀ p)
  set e₁ : ℕ → 𝓞 K' := fun p ↦ ι (e₀ p)
  -- a nonzero coefficient of `g`
  obtain ⟨n₀, hn₀⟩ : ∃ n, qCoeff g n ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (ModularForm.sturm_bound_Gamma1 N g fun n _ ↦ h n)
  obtain ⟨x₀, hx₀⟩ := hgcoef n₀
  have hx₀' : ι x₀ ≠ 0 := fun h ↦ hn₀ (by rw [← hx₀, ← hι, h]; simp)
  -- the primes `ℓ` with a place `λ` of degree one in `K'` not containing `ι x₀`
  set L : Set ℕ := {p | p.Prime ∧ ∃ r : 𝓞 K' →+* ZMod p, Function.Surjective r} \
    {ℓ : ℕ | ℓ.Prime ∧ ∃ w : HeightOneSpectrum (𝓞 K'), ι x₀ ∈ w.asIdeal ∧ (ℓ : 𝓞 K') ∈ w.asIdeal}
  have hLinf : L.Infinite := (DegreeOnePrimes.infinite_primes_surjective hCheb K').sdiff
    (NumberFieldLocalRing.finite_bad_primes hx₀')
  have hLp : ∀ ℓ ∈ L, ℓ.Prime := fun ℓ h ↦ h.1.1
  have hrex : ∀ ℓ ∈ L, ∃ r : 𝓞 K' →+* ZMod ℓ, Function.Surjective r := fun ℓ h ↦ h.1.2
  choose r hr using hrex
  have hfact : ∀ ℓ ∈ L, Fact ℓ.Prime := fun ℓ h ↦ ⟨hLp ℓ h⟩
  let vL : ∀ ℓ ∈ L, HeightOneSpectrum (𝓞 K') := fun ℓ h ↦
    have := hfact ℓ h
    { asIdeal := RingHom.ker (r ℓ h)
      isPrime := (RingHom.ker_isMaximal_of_surjective _ (hr ℓ h)).isPrime
      ne_bot := fun hb ↦ by
        have : (ℓ : 𝓞 K') ∈ RingHom.ker (r ℓ h) := by
          rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
        rw [hb, Ideal.mem_bot, Nat.cast_eq_zero] at this
        exact (hLp ℓ h).ne_zero this }
  obtain ⟨ℓ₀, hℓ₀⟩ := hLinf.nonempty
  let v : ℕ → HeightOneSpectrum (𝓞 K') := fun ℓ ↦ if h : ℓ ∈ L then vL ℓ h else vL ℓ₀ hℓ₀
  have hv : ∀ ℓ (h : ℓ ∈ L), v ℓ = vL ℓ h := fun ℓ h ↦ by simp [v, h]
  have hker : ∀ ℓ (h : ℓ ∈ L), RingHom.ker (r ℓ h) = (v ℓ).asIdeal := fun ℓ h ↦ by rw [hv ℓ h]
  have hx₀v : ∀ ℓ (h : ℓ ∈ L), ι x₀ ∉ (v ℓ).asIdeal := fun ℓ h hmem ↦ h.2 ⟨hLp ℓ h, v ℓ, hmem, by
    rw [← hker ℓ h, RingHom.mem_ker, map_natCast, ZMod.natCast_self]⟩
  -- Théorème 6.7 at each `λ_ℓ`: representations `ρ_ℓ` over `ℤ/ℓℤ`
  have hga' : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff g (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff g (n / p) else 0) = σK' (a₁ p) * qCoeff g n := fun p hp hpN n ↦ by
    rw [hι, ha₀ p ⟨hp, hpN⟩, hga p hp hpN n]
  have he₁ : ∀ p : ℕ, σK' (e₁ p) = ε (p : ZMod N) := fun p ↦ by rw [hι]; exact he₀' _
  have hεK' : ∀ d : ZMod N, ∃ x : 𝓞 K', σK' x = ε d := fun d ↦ ⟨ι (e₀' d), he₀' d⟩
  have hcoef' : ∀ n, ∃ x : 𝓞 K', σK' x = qCoeff g n := fun n ↦ by
    obtain ⟨x, hx⟩ := hgcoef n; exact ⟨ι x, by rw [hι, hx]⟩
  have hρex := fun ℓ (h : ℓ ∈ L) ↦ ResidualFamily.exists_zmod_rep hDel
    (chebotarevFrob_of_chebotarevDensity hCheb) σK' hgε a₁ e₁ hga' he₁ hεK' hcoef' (hLp ℓ h)
    (v ℓ) (r ℓ h) (hr ℓ h) (hker ℓ h) (by rw [hι]; exact hx₀) (hx₀v ℓ h)
  choose ρL hρss hρopen hρfrob using hρex
  let ρ : ∀ ℓ : ℕ, GQ →* GL (Fin 2) (ZMod ℓ) := fun ℓ ↦ if h : ℓ ∈ L then ρL ℓ h else 1
  have hρ : ∀ ℓ (h : ℓ ∈ L), ρ ℓ = ρL ℓ h := fun ℓ h ↦ by simp [ρ, h]
  -- Lemme 8.4 for this family
  have hcard := hA L hLp ρ (fun ℓ h ↦ (r ℓ h).comp ι)
    (fun ℓ h ↦ by rw [hρ ℓ h]; exact hρss ℓ h) (fun ℓ h ↦ by rw [hρ ℓ h]; exact hρopen ℓ h)
    (fun ℓ h p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ ↦ by
      rw [hρ ℓ h, ((hρfrob ℓ h p hp hpN 𝔭 h𝔭 hp𝔭).2 σ hσ)]
      simp only [frobPoly_map]
      rfl)
  -- §8.6: the complex representation
  obtain ⟨ρC, hCopen, hCunr, hCfrob⟩ := WeightOneCuspidalAssembly.exists_galoisRep_complex
    (chebotarevFrob_of_chebotarevDensity hCheb)
    σK' (NeZero.ne N) a₁ e₁ hLinf hLp v r hker ρ (fun ℓ h ↦ by rw [hρ ℓ h]; exact hρopen ℓ h)
    (A := ⌈A⌉₊) (fun ℓ h ↦ by exact_mod_cast (hcard ℓ h).trans (Nat.le_ceil A)) hs
    (fun ℓ h p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ ↦ by
      rw [hρ ℓ h]; exact (hρfrob ℓ h p hp hpN 𝔭 h𝔭 hp𝔭).1 σ hσ)
    (fun ℓ h p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ ↦ by
      rw [hρ ℓ h]; exact (hρfrob ℓ h p hp hpN 𝔭 h𝔭 hp𝔭).2 σ hσ)
  -- traces and determinants at the Frobenius elements
  have htd : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (ρC σ : Matrix (Fin 2) (Fin 2) ℂ).trace = a p ∧
            (ρC σ : Matrix (Fin 2) (Fin 2) ℂ).det = ε (p : ZMod N) := by
    intro p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ
    have h := hCfrob p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ
    rw [Matrix.charpolyRev_fin_two, frobPoly_map, frobPoly] at h
    have h1 := congrArg (fun q : ℂ[X] ↦ q.coeff 1) h
    have h2 := congrArg (fun q : ℂ[X] ↦ q.coeff 2) h
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.coe_add,
      Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, coeff_one, one_ne_zero, ↓reduceIte, coeff_mul_X,
      coeff_C_zero, zero_sub, coeff_C_mul, coeff_X_pow, OfNat.one_ne_ofNat, mul_zero, add_zero,
      RingHom.coe_comp, Function.comp_apply, neg_inj, OfNat.ofNat_ne_zero, coeff_C_succ, sub_self,
      mul_one, zero_add] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [h1]; exact (hι (a₀ p)).trans (ha₀ p ⟨hp, hpN⟩)
    · rw [h2]; exact he₁ p
  refine ⟨ρC, (WeightOneGaloisBridges.continuous_and_finite_of_isOpen_ker ρC hCopen).1,
    (WeightOneGaloisBridges.continuous_and_finite_of_isOpen_ker ρC hCopen).2,
    fun p hp hpN 𝔭 h𝔭 hp𝔭 ↦ ⟨hCunr p hp hpN 𝔭 h𝔭 hp𝔭, htd p hp hpN 𝔭 h𝔭 hp𝔭⟩, ?_⟩
  -- §8.7: irreducibility
  exact WeightOneGaloisBridges.irreducible_of_not_stable_line ρC fun L hL1 ↦
    IrreducibilityWeightOne.not_stable_line_of_weight_one hCheb hR f hcusp hf hfN a ha ρC hCopen
      hCunr (fun p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ ↦ (htd p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ).1) L hL1

end MetaMathlibExt.DeligneSerre41
