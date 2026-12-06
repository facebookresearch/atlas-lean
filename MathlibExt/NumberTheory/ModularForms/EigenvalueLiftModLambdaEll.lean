/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EigenvalueLiftModLambda

/-!
# Eigenvalues modulo `λ` are reductions of the eigenvalues of a true eigenform

`MetaMathlibExt.DeligneSerre67.exists_true_eigenform_of_isDatum`: a datum of Deligne–Serre's
Théorème 6.7, an eigenform modulo `λ` of the `T_p`, `p ∤ Nℓ`, lifts to a form of type `(k, ε)`
with coefficients in a discrete valuation ring `O' ⊆ ℂ` over `O`, not `≡ 0` modulo `𝔪'`, that is an
eigenvector of every `T_p`, `p ∤ N`, with eigenvalues in `O'` lifting the `a_p` for `p ∤ Nℓ`; the
residue field of `O'` is finite when that of `O` is. Lemme 6.11
(`IsDiscreteValuationRing.exists_eigenvector_baseChange_residue_eq`) is applied once, to the
`T_p`, `p ∤ Nℓ`, and to `π T_q` for the primes `q ∤ N` dividing `ℓ`, `π` a uniformizer of `O`:
`π T_q f ≡ 0` modulo `𝔪`, and the eigenvalue of `T_q` lies in `O'` because `T_q` preserves
integrality and some coefficient of the lifted form is a unit.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass

namespace MetaMathlibExt.DeligneSerre67

open CongruentForms

variable {O : Subring ℂ} [IsDiscreteValuationRing O] {N ℓ k : ℕ} [NeZero N]
  {ε : DirichletCharacter ℂ N}

/-- Deligne–Serre §6.10, with §6.12's eigenvector of `T_ℓ`, for an abstract Hecke family. Let
`O ⊆ ℂ` be a discrete valuation ring, `N ≠ 0`, `T` a family satisfying `IsHeckeFamily ε T`, and
`f` a datum `IsDatum O N ℓ k ε f a`. Then there are a discrete valuation ring `O' ⊆ ℂ` containing
`O` whose maximal ideal meets `O` in the maximal ideal of `O`, whose residue field is finite when
that of `O` is, and a form `f'` of nebentypus `ε` with every `q`-coefficient in `O'`, some
`q`-coefficient not in the maximal ideal of `O'`, and `a' : ℕ → O'` such that
`heckeCoeff N ε f' p n = a' p * qCoeff f' n` for every prime `p ∤ N` and every `n`, and `a' p`
reduces to `a p` modulo the maximal ideal of `O'` for every prime `p ∤ Nℓ`. -/
theorem exists_true_eigenform_of_isDatum
    (T : ℕ → ModularForm (Gamma1 N) (k : ℤ) →ₗ[ℂ] ModularForm (Gamma1 N) (k : ℤ))
    (hT : IsHeckeFamily ε T) {f : ModularForm (Gamma1 N) (k : ℤ)}
    {a : ℕ → IsLocalRing.ResidueField O} (hf : IsDatum O N ℓ k ε f a) :
    ∃ (O' : Subring ℂ) (_ : IsDiscreteValuationRing O') (hO : O ≤ O'),
      (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) = IsLocalRing.maximalIdeal O ∧
      (Finite (IsLocalRing.ResidueField O) → Finite (IsLocalRing.ResidueField O')) ∧
      ∃ f' : ModularForm (Gamma1 N) (k : ℤ), ModularForm.HasNebentypus ε f' ∧
        (∀ n, qCoeff f' n ∈ O') ∧ (∃ n, ¬InMax O' (qCoeff f' n)) ∧
        ∃ a' : ℕ → O', (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n,
          heckeCoeff N ε f' p n = a' p * qCoeff f' n) ∧
          ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ → ∃ y : O, IsLocalRing.residue O y = a p ∧
            a' p - Subring.inclusion hO y ∈ IsLocalRing.maximalIdeal O' := by
  classical
  have hfM : f ∈ lambdaIntegral O N (k : ℤ) ε := mem_lambdaIntegral.mpr ⟨hf.2.2.1, hf.2.2.2.1⟩
  let f₀ : lambdaIntegral O N (k : ℤ) ε := ⟨f, hfM⟩
  have hf₀ : f₀ ∉
      IsLocalRing.maximalIdeal O • (⊤ : Submodule O (lambdaIntegral O N (k : ℤ) ε)) := by
    intro h
    obtain ⟨n, hn⟩ := hf.2.2.2.2.1
    exact hn ((mem_maximalIdeal_smul_top_iff f₀).mp h n)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hπm : π ∈ IsLocalRing.maximalIdeal O := hπ.not_isUnit
  -- the scalar `π` at the primes dividing `ℓ`, where no eigenvalue modulo `λ` is given
  let s : ℕ → O := fun p => if p ∣ ℓ then π else 1
  let Lp : ∀ p : ℕ, p.Prime → ¬p ∣ N → Module.End O (lambdaIntegral O N (k : ℤ) ε) :=
    fun p hp hpN => s p • lambdaIntegralHeckeT hf.2.1 hT hp hpN
  let 𝒯 : Set (Module.End O (lambdaIntegral O N (k : ℤ) ε)) :=
    {L | ∃ p, ∃ hp : p.Prime, ∃ hpN : ¬p ∣ N, L = Lp p hp hpN}
  have h𝒯 : ∀ S ∈ 𝒯, ∀ L ∈ 𝒯, Commute S L := by
    rintro _ ⟨p, hp, hpN, rfl⟩ _ ⟨q, hq, hqN, rfl⟩
    exact ((commute_lambdaIntegralHeckeT _ _ _ _ _ _).smul_left _).smul_right _
  let rep : IsLocalRing.ResidueField O → O := fun x => (IsLocalRing.residue_surjective x).choose
  have hrep : ∀ x, IsLocalRing.residue O (rep x) = x := fun x =>
    (IsLocalRing.residue_surjective x).choose_spec
  let c : Module.End O (lambdaIntegral O N (k : ℤ) ε) → O := fun L =>
    if h : ∃ p, ∃ hp : p.Prime, ∃ hpN : ¬p ∣ N, L = Lp p hp hpN then
      (if h.choose ∣ ℓ then 0 else rep (a h.choose)) else 0
  -- the congruence at `p ∤ Nℓ`
  have hcongr : ∀ p (hp : p.Prime) (hpN : ¬p ∣ N), ¬p ∣ ℓ →
      Lp p hp hpN f₀ - rep (a p) • f₀ ∈
        IsLocalRing.maximalIdeal O • (⊤ : Submodule O (lambdaIntegral O N (k : ℤ) ε)) := by
    intro p hp hpN hpℓ
    have hpNℓ : ¬p ∣ N * ℓ := fun h => (hp.dvd_mul.mp h).elim hpN hpℓ
    have := heckeT_sub_smul_mem hT hf hfM hp hpNℓ (hrep (a p))
    have hsp : s p = 1 := by simp [s, hpℓ]
    change (s p • lambdaIntegralHeckeT hf.2.1 hT hp hpN) f₀ - _ ∈ _
    rw [hsp, one_smul]
    exact this
  have hc : ∀ L ∈ 𝒯, L f₀ - c L • f₀ ∈
      IsLocalRing.maximalIdeal O • (⊤ : Submodule O (lambdaIntegral O N (k : ℤ) ε)) := by
    intro L hL
    have hcL : c L = if hL.choose ∣ ℓ then 0 else rep (a hL.choose) :=
      dite_eq_left_of_eq_true (eq_true hL)
    obtain ⟨hp, hpN, hL'⟩ := hL.choose_spec
    rw [hcL, show L f₀ = Lp _ hp hpN f₀ from congrArg (fun F => F f₀) hL']
    by_cases hℓ : hL.choose ∣ ℓ
    · simp only [hℓ, ↓reduceIte, zero_smul, sub_zero]
      change (s _ • lambdaIntegralHeckeT hf.2.1 hT hp hpN) f₀ ∈ _
      rw [show s hL.choose = π by simp [s, hℓ], LinearMap.smul_apply]
      exact Submodule.smul_mem_smul hπm trivial
    · simp only [hℓ, ↓reduceIte]
      exact hcongr _ hp hpN hℓ
  obtain ⟨O', _, hO, hcomap, hfin, g, htype, hgR, hgnz, heig⟩ :=
    exists_eigenform_lift_of_family 𝒯 h𝒯 f₀ hf₀ c hc
  obtain ⟨n₀, hn₀⟩ := hgnz
  have hunit : IsUnit (⟨qCoeff g n₀, hgR n₀⟩ : O') := by
    by_contra h
    exact hn₀ ⟨_, h, rfl⟩
  have hg0 : qCoeff g n₀ ≠ 0 := fun h => hn₀ ⟨0, Ideal.zero_mem _, h.symm⟩
  -- every `T_p`, `p ∤ N`, has `g` as an eigenvector with eigenvalue in `O'`
  have heig' : ∀ p (hp : p.Prime) (hpN : ¬p ∣ N), ∃ μ : O', T p g = (μ : ℂ) • g := by
    intro p hp hpN
    obtain ⟨b, hb, -⟩ := heig (Lp p hp hpN) ⟨p, hp, hpN, rfl⟩
    have hsT := hb ((s p : ℂ) • T p) (fun m => rfl)
    have hs0 : (s p : ℂ) ≠ 0 := by
      intro h
      have : s p = 0 := Subtype.ext h
      by_cases hℓ : p ∣ ℓ
      · exact hπ.ne_zero (by simpa [s, hℓ] using this)
      · simp [s, hℓ] at this
    have hTg : T p g = ((b : ℂ) / s p) • g := by
      rw [LinearMap.smul_apply] at hsT
      rw [div_eq_inv_mul, mul_smul, ← hsT, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    have hcoef : qCoeff (T p g) n₀ ∈ O' := by
      rw [(hT p hp hpN g htype).2 n₀]
      refine O'.add_mem (hgR _) (O'.mul_mem (hO (mem_e (k := k) hf.2.1 p)) ?_)
      split_ifs
      · exact hgR _
      · exact O'.zero_mem
    obtain ⟨u, hu⟩ := hunit
    refine ⟨⟨qCoeff (T p g) n₀, hcoef⟩ * ↑u⁻¹, ?_⟩
    have hμ : ((⟨qCoeff (T p g) n₀, hcoef⟩ * ↑u⁻¹ : O') : ℂ) = (b : ℂ) / s p := by
      have h1 : ((u : O') : ℂ) = qCoeff g n₀ := by rw [hu]
      have h2 : (((u⁻¹ : O'ˣ) : O') : ℂ) * qCoeff g n₀ = 1 := by
        rw [← h1, ← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
      have h3 : qCoeff (T p g) n₀ = (b : ℂ) / s p * qCoeff g n₀ := by
        rw [hTg, qCoeff_smul]
      rw [Subring.coe_mul]
      change qCoeff (T p g) n₀ * _ = _
      rw [h3, mul_assoc, mul_comm (qCoeff g n₀), h2, mul_one]
    rw [hμ, hTg]
  choose! a' ha' using heig'
  refine ⟨O', inferInstance, hO, hcomap, hfin, g, htype, hgR, ⟨n₀, hn₀⟩, a', ?_, ?_⟩
  · intro p hp hpN n
    rw [← (hT p hp hpN g htype).2 n, ha' p hp hpN, qCoeff_smul]
  · intro p hp hpNℓ
    have hpN : ¬p ∣ N := mt (fun hd => dvd_mul_of_dvd_left hd ℓ) hpNℓ
    have hpℓ : ¬p ∣ ℓ := fun h => hpNℓ (dvd_mul_of_dvd_right h N)
    have hL : Lp p hp hpN ∈ 𝒯 := ⟨p, hp, hpN, rfl⟩
    obtain ⟨b, hb, hbc⟩ := heig _ hL
    have hsp : s p = 1 := by simp [s, hpℓ]
    have hbT : T p g = (b : ℂ) • g := by
      have := hb (T p) (fun m => by
        change (s p : ℂ) • T p m = T p m
        rw [hsp, Subring.coe_one, one_smul])
      exact this
    -- the eigenvalue is unique, since `g ≠ 0`
    have hab : a' p = b := by
      apply Subtype.ext
      have h1 := congrArg (fun F : ModularForm (Gamma1 N) (k : ℤ) => qCoeff F n₀)
        ((ha' p hp hpN).symm.trans hbT)
      simp only [qCoeff_smul] at h1
      exact mul_right_cancel₀ hg0 h1
    refine ⟨rep (a p), hrep _, ?_⟩
    have hsub := LiftEigenvalues.sub_mem_of_eigen hf₀ (Lp p hp hpN)
      (hcongr p hp hpN hpℓ) (hc _ hL)
    have h1 : Subring.inclusion hO (rep (a p) - c (Lp p hp hpN)) ∈ IsLocalRing.maximalIdeal O' := by
      rw [← Ideal.mem_comap, hcomap]
      exact hsub
    have h2 := sub_mem hbc h1
    rw [map_sub, sub_sub_sub_cancel_right] at h2
    rw [hab]
    exact h2

/-- **Lifting eigenvalues modulo `λ` to a true eigenform over a discrete valuation ring.** Let
`O ⊆ ℂ` be a discrete valuation ring with maximal ideal `𝔪` and residue field `k_λ`, let `N ≥ 1`,
`k ≥ 1`, `ε` a Dirichlet character mod `N` with values in `O`, and `f` a modular form of type
`(k, ε)` on `Γ₀(N)` with coefficients in `O`, `f ≢ 0 (mod 𝔪)`, that is an eigenvector of `T_p`
modulo `𝔪` with eigenvalue `a_p ∈ k_λ` for every prime `p ∤ Nℓ`
(`MetaMathlibExt.DeligneSerre67.IsDatum`). Then there are a discrete valuation ring `O' ⊆ ℂ`
containing `O` with `𝔪' ∩ O = 𝔪` (so that `k_λ` is contained in the residue field of `O'`, which is
finite when `k_λ` is) and a modular form `f'` of type `(k, ε)` on `Γ₀(N)` such that

* the coefficients of `f'` lie in `O'` and `f' ≢ 0 (mod 𝔪')`;
* `f'` is an eigenvector of `T_p` for every prime `p ∤ N`, with an eigenvalue `a'_p ∈ O'`:
  `c_{pn}(f') + ε(p) p^{k-1} c_{n/p}(f') = a'_p c_n(f')` for all `n` (Deligne–Serre's (1.6.1));
* `a'_p ≡ a_p (mod 𝔪')` for every prime `p ∤ Nℓ`.

That the fraction field of `O'` is a finite extension of that of `O` is not stated here.

The Hecke operators are `ModularForm.heckeTGamma1` (`heckeFamily`), and the proof is
`exists_true_eigenform_of_isDatum`: Lemme 6.11 applied once to the `T_p`, `p ∤ Nℓ`, and to
`π T_q` for the primes `q ∤ N` dividing `ℓ`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §6.10, Lemme 6.11, p. 522, and §6.12, p. 523 ("comme $T_l$ commute aux $T_p$,
on peut aussi supposer que f est vecteur propre de $T_l$ si l ∤ N"). -/
theorem exists_eigenform_of_isDatum {f : ModularForm (Gamma1 N) (k : ℤ)}
    {a : ℕ → IsLocalRing.ResidueField O} (hf : IsDatum O N ℓ k ε f a) :
    ∃ (O' : Subring ℂ) (_ : IsDiscreteValuationRing O') (hO : O ≤ O'),
      (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) = IsLocalRing.maximalIdeal O ∧
      (Finite (IsLocalRing.ResidueField O) → Finite (IsLocalRing.ResidueField O')) ∧
      ∃ f' : ModularForm (Gamma1 N) (k : ℤ), ModularForm.HasNebentypus ε f' ∧
        (∀ n, qCoeff f' n ∈ O') ∧ (∃ n, ¬InMax O' (qCoeff f' n)) ∧
        ∃ a' : ℕ → O', (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n,
          heckeCoeff N ε f' p n = a' p * qCoeff f' n) ∧
          ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ → ∃ y : O, IsLocalRing.residue O y = a p ∧
            a' p - Subring.inclusion hO y ∈ IsLocalRing.maximalIdeal O' :=
  exists_true_eigenform_of_isDatum (heckeFamily N k ε) (isHeckeFamily_heckeFamily hf.1 ε) hf


end MetaMathlibExt.DeligneSerre67
