/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.WeightOneLiftOverCompletion
public import MathlibExt.RepresentationTheory.CompleteLift
public import MathlibExt.NumberTheory.NumberField.Completion.AdicCompletionEmbedComplex

/-!
# The complex Galois representation from the representations modulo `ℓ`

Deligne–Serre's §8.6, assembled: from representations `ρ_ℓ` modulo infinitely many primes `ℓ`, of
bounded image, each unramified outside `Nℓ`, with Frobenius polynomials the reductions of
`1 - a_p T + e_p T²`, the Chebotarev density theorem gives a complex representation with finite
image, unramified outside `N`, with these Frobenius polynomials (`exists_galoisRep_complex`). The
hypothesis that each `ρ_ℓ` is unramified outside `Nℓ` controls the ramification of the result;
bounded image and compatible Frobenius polynomials do not replace it. The lifting step comes from
`CompleteLift.exists_lift_of_isAdicComplete` (`finiteGroupRepLift`), and the embedding of the
completion into `ℂ` from `NumberField.exists_ringHom_adicCompletion_complex`.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial IsDedekindDomain NumberField

namespace MetaMathlibExt.WeightOneCuspidalAssembly

local notation "GQ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

open UniformBoundModL WeightOneLiftOverCompletion WeightOneLiftComparison

-- The lifting step `FiniteGroupRepLift`, from the lift over an adically complete ring.
theorem finiteGroupRepLift : FiniteGroupRepLift := by
  intro R _ _ _ _ H _ _ n hunit ρbar
  obtain ⟨ρ', h⟩ := CompleteLift.exists_lift_of_isAdicComplete (n := Fin n)
    (IsLocalRing.maximalIdeal R) hunit ρbar
  refine ⟨ρ', fun g => ?_⟩
  have := congrArg (fun f => ((f g : GL (Fin n) (R ⧸ IsLocalRing.maximalIdeal R)) :
    Matrix (Fin n) (Fin n) (R ⧸ IsLocalRing.maximalIdeal R))) h
  ext i j
  have hij := congrFun (congrFun this i) j
  simp only [MonoidHom.comp_apply, Matrix.GeneralLinearGroup.map_apply] at hij
  simp only [Matrix.map_apply]
  exact hij

-- The matrix of the image of `g` under `GL₂(f)`.
theorem coe_map_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : GL (Fin 2) R) :
    ((Matrix.GeneralLinearGroup.map f g : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) =
      (g : Matrix (Fin 2) (Fin 2) R).map f := by
  ext i j
  simp [Matrix.GeneralLinearGroup.map_apply]

-- A prime `p ∤ N` other than the prime `ℓ` does not divide `Nℓ`.
theorem not_dvd_mul_of_ne {p N ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hN : ¬p ∣ N)
    (hne : p ≠ ℓ) : ¬p ∣ N * ℓ := by
  rw [hp.dvd_mul, not_or]
  exact ⟨hN, fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h)⟩

-- The image of `x ∈ 𝒪_K` in the completion at `v`, through the completed integers, is the image of
-- `x ∈ K`.
theorem coe_algebraMap_adicCompletionIntegers {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K x) := by
  rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
  rfl

-- The lift of the representation modulo `ℓ`, with values in the completion `K_v` itself: a
-- representation with open kernel, trivial on inertia outside `Nℓ` and with the given Frobenius
-- polynomials at the primes `p ∤ Nℓ`. The conclusion does not give an integral model reducing to
-- `ρbar`.
theorem exists_lift_adicCompletion {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [Fact ℓ.Prime] (r : 𝓞 K →+* ZMod ℓ)
    (hker : RingHom.ker r = v.asIdeal) {N : ℕ} (a e : ℕ → 𝓞 K) (ρbar : GQ →* GL (Fin 2) (ZMod ℓ))
    (hopen : IsOpen (ρbar.ker : Set GQ)) {A : ℕ} (hA : Nat.card ρbar.range ≤ A) (hAℓ : A < ℓ)
    {s : Multiset (𝓞 K)} (hs : (X ^ A.factorial - 1 : (𝓞 K)[X]) = (s.map fun ζ => X - C ζ).prod)
    (hY : ∀ α ∈ s, ∀ β ∈ s, ∀ α' ∈ s, ∀ β' ∈ s,
      ((1 - C α * X) * (1 - C β * X)).map r = ((1 - C α' * X) * (1 - C β' * X)).map r →
        (1 - C α * X) * (1 - C β * X) = (1 - C α' * X) * (1 - C β' * X))
    (hunr : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ ∈ 𝔭.inertia GQ, ρbar σ = 1)
    (hfrob : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (ρbar σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev = (frobPoly (a p) (e p)).map r)
    (hPY : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          ∃ α ∈ s, ∃ β ∈ s, frobPoly (a p) (e p) = (1 - C α * X) * (1 - C β * X)) :
    ∃ φ : GQ →* GL (Fin 2) (v.adicCompletion K), IsOpen (φ.ker : Set GQ) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ ∈ 𝔭.inertia GQ, φ σ = 1) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
            (φ σ : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).charpolyRev =
              (frobPoly (a p) (e p)).map
                ((algebraMap K (v.adicCompletion K)).comp (algebraMap (𝓞 K) K))) := by
  obtain ⟨ρ, hopen', hunr', hfrob', -⟩ := exists_lift_adicCompletionIntegers finiteGroupRepLift v r
    hker a e ρbar hopen hA hAℓ hs hY hunr hfrob hPY
  let f := (v.adicCompletionIntegers K).subtype
  have hf : f.comp (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) =
      (algebraMap K (v.adicCompletion K)).comp (algebraMap (𝓞 K) K) :=
    RingHom.ext fun x => coe_algebraMap_adicCompletionIntegers v x
  refine ⟨(Matrix.GeneralLinearGroup.map f).comp ρ, Subgroup.isOpen_mono (fun g hg => ?_) hopen',
    fun p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ => ?_, fun p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ => ?_⟩
  · rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.comp_apply, hg, map_one]
  · rw [MonoidHom.comp_apply, hunr' p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ, map_one]
  · rw [MonoidHom.comp_apply, coe_map_apply, charpolyRev_map_fin_two,
      hfrob' p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ, Polynomial.map_map, hf]

/-- **The Galois representation attached to the representations modulo `ℓ` (Deligne–Serre, §8.6).**
Assume that every element of a finite quotient of `Gal(ℚ̄/ℚ)` is the image of an arithmetic
Frobenius element at a prime outside any given finite set (`FrobeniusFillsImage.ChebotarevFrob`, a
consequence of the Chebotarev density theorem). Let `K` be a number field with an embedding
`σ_K : K → ℂ`, `N ≥ 1`, and `a, e : ℕ → 𝒪_K`. Let `L` be an infinite set of primes, and for `ℓ ∈ L`
let `v_ℓ` be a place of `K` with a surjection `r_ℓ : 𝒪_K → 𝔽_ℓ` of kernel `v_ℓ` and
`ρ_ℓ : Gal(ℚ̄/ℚ) → GL₂(𝔽_ℓ)` a representation with open kernel and image of order at most `A`,
unramified outside `Nℓ`, with `det (1 - ρ_ℓ(σ) T) ≡ 1 - a_p T + e_p T²` modulo `r_ℓ` at the
arithmetic Frobenius elements `σ` at the primes `p ∤ Nℓ`. Suppose that `X ^ A! - 1` splits over
`𝒪_K`. Then there is a representation `ρ : Gal(ℚ̄/ℚ) → GL₂(ℂ)` with open kernel (so finite image),
unramified outside `N`, with `det (1 - ρ(σ) T) = 1 - σ_K(a_p) T + σ_K(e_p) T²` at the arithmetic
Frobenius elements at every prime `p ∤ N`.

For a weight-one cuspidal eigenform `f` with eigenvalues `a_p` and character `ε`, `e_p = ε(p)`, and
the `ρ_ℓ` are its representations modulo `ℓ`, of bounded image by Lemme 8.4; this is §8.6 of the
proof of the page *Galois representation of a weight-one cuspidal eigenform*. The proof lifts `ρ_ℓ`
over the completion at `v_ℓ` for two large primes `ℓ ≠ ℓ'`, compares the two lifts by Chebotarev's
theorem, so that when `ℓ ∤ N` comparison with the second lift shows that the first is unramified at
`ℓ`, and embeds the completion into `ℂ` over `K`. Deligne–Serre instead identify the two lifts by
their Lemme 3.2.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §§8.5–8.6, pp. 525–526. -/
theorem exists_galoisRep_complex (hCheb : FrobeniusFillsImage.ChebotarevFrob) {K : Type} [Field K]
    [NumberField K]
    (σK : K →+* ℂ) {N : ℕ} (hN : N ≠ 0) (a e : ℕ → 𝓞 K) {L : Set ℕ} (hL : L.Infinite)
    (hLp : ∀ ℓ ∈ L, ℓ.Prime) (v : ℕ → HeightOneSpectrum (𝓞 K)) (r : ∀ ℓ ∈ L, 𝓞 K →+* ZMod ℓ)
    (hker : ∀ ℓ (hℓ : ℓ ∈ L), RingHom.ker (r ℓ hℓ) = (v ℓ).asIdeal)
    (ρ : ∀ ℓ : ℕ, GQ →* GL (Fin 2) (ZMod ℓ))
    (hopen : ∀ ℓ ∈ L, IsOpen ((ρ ℓ).ker : Set GQ)) {A : ℕ}
    (hA : ∀ ℓ ∈ L, Nat.card (ρ ℓ).range ≤ A) {s : Multiset (𝓞 K)}
    (hs : (X ^ A.factorial - 1 : (𝓞 K)[X]) = (s.map fun ζ => X - C ζ).prod)
    (hunr : ∀ ℓ ∈ L, ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ ∈ 𝔭.inertia GQ, ρ ℓ σ = 1)
    (hfrob : ∀ ℓ (hℓ : ℓ ∈ L), ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (ρ ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev =
            (frobPoly (a p) (e p)).map (r ℓ hℓ)) :
    ∃ ρC : GQ →* GL (Fin 2) ℂ, IsOpen (ρC.ker : Set GQ) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ ∈ 𝔭.inertia GQ, ρC σ = 1) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
            (ρC σ : Matrix (Fin 2) (Fin 2) ℂ).charpolyRev =
              (frobPoly (a p) (e p)).map (σK.comp (algebraMap (𝓞 K) K))) := by
  classical
  -- the finite set `Y` of the products `(1 - α T)(1 - β T)`, and the primes `ℓ` keeping it distinct
  let Yf : Finset (𝓞 K)[X] :=
    ((s ×ˢ s).map fun x => (1 - C x.1 * X) * (1 - C x.2 * X)).toFinset
  have hmemY : ∀ α ∈ s, ∀ β ∈ s, (1 - C α * X) * (1 - C β * X) ∈ Yf := fun α hα β hβ =>
    Multiset.mem_toFinset.mpr
      (Multiset.mem_map.mpr ⟨(α, β), Multiset.mem_product.mpr ⟨hα, hβ⟩, rfl⟩)
  let B : Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧
    ¬Set.InjOn (Polynomial.map (Ideal.Quotient.mk 𝔭)) (Yf : Set (𝓞 K)[X])}
  have hB : B.Finite := Polynomial.finite_setOf_isPrime_not_injOn_map Yf
  have hinj : Set.InjOn (fun ℓ => (v ℓ).asIdeal) L := fun ℓ hℓ ℓ' hℓ' h => by
    by_contra hne
    refine Polynomial.ker_ne_ker_of_prime (hLp ℓ' hℓ') (hLp ℓ hℓ) hne (r ℓ hℓ) (r ℓ' hℓ') ?_
    rw [hker, hker]
    exact h
  let L' : Set ℕ :=
    (L \ {ℓ | ℓ ≤ A}) \ (L ∩ (fun ℓ => (v ℓ).asIdeal) ⁻¹' B)
  have hfin : (L ∩ (fun ℓ => (v ℓ).asIdeal) ⁻¹' B).Finite := by
    refine Set.Finite.of_finite_image (f := fun ℓ => (v ℓ).asIdeal) (hB.subset ?_)
      (hinj.mono Set.inter_subset_left)
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hL' : L'.Infinite := (hL.sdiff (Set.finite_le_nat A)).sdiff hfin
  have hL'L : ∀ ℓ ∈ L', ℓ ∈ L := fun ℓ hℓ => hℓ.1.1
  have hL'A : ∀ ℓ ∈ L', A < ℓ := fun ℓ hℓ => Nat.lt_of_not_le hℓ.1.2
  have hYℓ : ∀ ℓ (hℓ : ℓ ∈ L'), ∀ α ∈ s, ∀ β ∈ s, ∀ α' ∈ s, ∀ β' ∈ s,
      ((1 - C α * X) * (1 - C β * X)).map (r ℓ (hL'L ℓ hℓ)) =
          ((1 - C α' * X) * (1 - C β' * X)).map (r ℓ (hL'L ℓ hℓ)) →
        (1 - C α * X) * (1 - C β * X) = (1 - C α' * X) * (1 - C β' * X) := by
    intro ℓ hℓ α hα β hβ α' hα' β' hβ' h
    have : Fact ℓ.Prime := ⟨hLp ℓ (hL'L ℓ hℓ)⟩
    have hinjℓ : Set.InjOn (Polynomial.map (Ideal.Quotient.mk (v ℓ).asIdeal))
        (Yf : Set (𝓞 K)[X]) := by
      by_contra hc
      refine hℓ.2 ⟨hL'L ℓ hℓ, ?_, hc⟩
      change (v ℓ).asIdeal.IsPrime
      rw [← hker ℓ (hL'L ℓ hℓ)]
      exact RingHom.ker_isPrime _
    have h' := Polynomial.map_mk_ker_eq_of_map_eq _ h
    rw [hker] at h'
    exact hinjℓ (hmemY α hα β hβ) (hmemY α' hα' β' hβ') h'
  -- the Frobenius polynomials lie in `Y` (§8.5)
  have hPY : ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          ∃ α ∈ s, ∃ β ∈ s, frobPoly (a p) (e p) = (1 - C α * X) * (1 - C β * X) := by
    intro p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ
    refine Polynomial.exists_roots_of_unity_of_forall_charpolyRev_mem hs
      (hL.sdiff (Set.finite_singleton p)) (fun ℓ hℓ => hLp ℓ hℓ.1) (fun ℓ hℓ => r ℓ hℓ.1)
      (fun ℓ => (ρ ℓ).range) (fun ℓ hℓ => hA ℓ hℓ.1) fun ℓ hℓ => ⟨ρ ℓ σ, ⟨σ, rfl⟩, ?_⟩
    exact hfrob ℓ hℓ.1 p hp (not_dvd_mul_of_ne hp (hLp ℓ hℓ.1) hpN fun h => hℓ.2 h.symm) 𝔭 h𝔭
      hp𝔭 σ hσ
  -- two primes `ℓ₀ ≠ ℓ₁` in `L'`
  obtain ⟨ℓ₀, hℓ₀⟩ := hL'.nonempty
  obtain ⟨ℓ₁, hℓ₁, hne⟩ := (hL'.sdiff (Set.finite_singleton ℓ₀)).nonempty
  have hne : ℓ₁ ≠ ℓ₀ := hne
  have hp₀ := hLp ℓ₀ (hL'L ℓ₀ hℓ₀)
  have hp₁ := hLp ℓ₁ (hL'L ℓ₁ hℓ₁)
  have hlift : ∀ ℓ ∈ L', ∃ φ : GQ →* GL (Fin 2) ((v ℓ).adicCompletion K),
      IsOpen (φ.ker : Set GQ) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ ∈ 𝔭.inertia GQ, φ σ = 1) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
            (φ σ : Matrix (Fin 2) (Fin 2) ((v ℓ).adicCompletion K)).charpolyRev =
              (frobPoly (a p) (e p)).map
                ((algebraMap K ((v ℓ).adicCompletion K)).comp (algebraMap (𝓞 K) K))) := by
    intro ℓ hℓ
    have : Fact ℓ.Prime := ⟨hLp ℓ (hL'L ℓ hℓ)⟩
    exact exists_lift_adicCompletion (v ℓ) (r ℓ (hL'L ℓ hℓ)) (hker ℓ (hL'L ℓ hℓ)) a e (ρ ℓ)
      (hopen ℓ (hL'L ℓ hℓ)) (hA ℓ (hL'L ℓ hℓ)) (hL'A ℓ hℓ) hs (hYℓ ℓ hℓ) (hunr ℓ (hL'L ℓ hℓ))
      (hfrob ℓ (hL'L ℓ hℓ)) fun p hp hpN =>
        hPY p hp fun h => hpN (dvd_mul_of_dvd_left h ℓ)
  obtain ⟨φ₀, hopen₀, hunr₀, hfrob₀⟩ := hlift ℓ₀ hℓ₀
  obtain ⟨φ₁, hopen₁, hunr₁, hfrob₁⟩ := hlift ℓ₁ hℓ₁
  -- compare the two lifts
  have : CharZero ((v ℓ₀).adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K ((v ℓ₀).adicCompletion K)).injective
  have hι₁ : Function.Injective
      ((algebraMap K ((v ℓ₁).adicCompletion K)).comp (algebraMap (𝓞 K) K)) :=
    (algebraMap K ((v ℓ₁).adicCompletion K)).injective.comp (IsFractionRing.injective (𝓞 K) K)
  let S : Finset ℕ := (N * ℓ₀ * ℓ₁).primeFactors
  have hS : ∀ p : ℕ, p.Prime → p ∉ S → ¬p ∣ N * ℓ₀ ∧ ¬p ∣ N * ℓ₁ := by
    intro p hp hpS
    have hn : N * ℓ₀ * ℓ₁ ≠ 0 := mul_ne_zero (mul_ne_zero hN hp₀.ne_zero) hp₁.ne_zero
    have hnd : ¬p ∣ N * ℓ₀ * ℓ₁ := fun h => hpS (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)
    refine ⟨fun h => hnd (dvd_mul_of_dvd_left h ℓ₁), fun h => hnd ?_⟩
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left h ℓ₀
  have hcmp := eq_one_and_charpolyRev_eq_of_chebotarev hCheb _ _ hι₁ φ₀ φ₁ hopen₀ hopen₁ S
    (fun p => frobPoly (a p) (e p))
    (fun p hp hpS => hfrob₀ p hp (hS p hp hpS).1) (fun p hp hpS => hfrob₁ p hp (hS p hp hpS).2)
  -- embed the completion at `v ℓ₀` into `ℂ` over `K`
  obtain ⟨ιC, hιC⟩ := NumberField.exists_ringHom_adicCompletion_complex K (v ℓ₀) σK
  refine ⟨(Matrix.GeneralLinearGroup.map ιC).comp φ₀, Subgroup.isOpen_mono (fun g hg => ?_)
    hopen₀, fun p hp hpN 𝔭 h𝔭 hp𝔭 τ hτ => ?_, fun p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ => ?_⟩
  · rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.comp_apply, hg, map_one]
  · rw [MonoidHom.comp_apply]
    by_cases hpℓ : p = ℓ₀
    · subst hpℓ
      have h1 := hunr₁ p hp (not_dvd_mul_of_ne hp hp₁ hpN hne.symm) 𝔭 h𝔭 hp𝔭 τ hτ
      rw [(hcmp τ).1 h1, map_one]
    · rw [hunr₀ p hp (not_dvd_mul_of_ne hp hp₀ hpN hpℓ) 𝔭 h𝔭 hp𝔭 τ hτ, map_one]
  · have h₀ : (φ₀ σ : Matrix (Fin 2) (Fin 2) ((v ℓ₀).adicCompletion K)).charpolyRev =
        (frobPoly (a p) (e p)).map
          ((algebraMap K ((v ℓ₀).adicCompletion K)).comp (algebraMap (𝓞 K) K)) := by
      by_cases hpℓ : p = ℓ₀
      · subst hpℓ
        exact (hcmp σ).2 _
          (hfrob₁ p hp (not_dvd_mul_of_ne hp hp₁ hpN hne.symm) 𝔭 h𝔭 hp𝔭 σ hσ)
      · exact hfrob₀ p hp (not_dvd_mul_of_ne hp hp₀ hpN hpℓ) 𝔭 h𝔭 hp𝔭 σ hσ
    rw [MonoidHom.comp_apply, coe_map_apply, charpolyRev_map_fin_two, h₀, Polynomial.map_map,
      ← RingHom.comp_assoc, hιC]

end MetaMathlibExt.WeightOneCuspidalAssembly
