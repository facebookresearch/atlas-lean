/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleParameterChange
public import MathlibExt.NumberTheory.LSeries.OesterleClosingRatio
public import MathlibExt.NumberTheory.LSeries.OesterleLemmeOne
public import MathlibExt.NumberTheory.LSeries.OesterleUpperBoundJUStar
public import MathlibExt.NumberTheory.LSeries.OesterlePathBound
public import MathlibExt.NumberTheory.LSeries.OesterleSumInverseFirstCoefficients

/-!
# The closing inequalities of Oesterlé's proof

Oesterlé's (3.5.2)–(3.5.6) and the existence of `λ₀` and `c₇(λ) → 0` with `α₆ > 0` and
`α₅/α₆ ≤ 1 + c₇(λ)` for `d ≥ e^{λh}`, `λ ≥ λ₀`
(`MetaMathlibExt.OesterleFundamentalIdentity.oesterle_closing_inequalities`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex Set Filter Topology
open scoped LSeries.notation

-- The Kronecker symbol at a prime: `χ_D(p) = 0 ↔ p ∣ D`, and `χ_D(p) ∈ {0, -1, 1}`.
private lemma kroneckerSym_prime_facts {D : ℤ} {p : ℕ} (hp : p.Prime) :
    (kroneckerSym D p = 0 ↔ (p : ℤ) ∣ D) ∧
      (kroneckerSym D p ≠ 0 → kroneckerSym D p ≠ -1 → kroneckerSym D p = 1) := by
  rw [kroneckerSym_prime D p hp]
  by_cases h2 : p = 2
  · subst h2
    rw [kroneckerAtPrime_two]
    unfold kroneckerAtTwo
    have hdvd : ((2 : ℕ) : ℤ) ∣ D ↔ D % 2 = 0 := by
      rw [Int.dvd_iff_emod_eq_zero]; norm_num
    split_ifs with he h8
    · exact ⟨⟨fun _ => hdvd.2 he, fun _ => rfl⟩, fun h => absurd rfl h⟩
    · exact ⟨⟨fun h => absurd h one_ne_zero, fun h => absurd (hdvd.1 h) he⟩, fun _ _ => rfl⟩
    · exact ⟨⟨fun h => absurd h (by norm_num), fun h => absurd (hdvd.1 h) he⟩,
        fun _ h => absurd rfl h⟩
  · have := Fact.mk hp
    have hk : kroneckerAtPrime D p = legendreSym p D := by simp [kroneckerAtPrime, h2, hp]
    rw [hk]
    refine ⟨by rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd], fun h0 hm => ?_⟩
    rcases legendreSym.eq_one_or_neg_one p (a := D)
        (fun h => h0 ((legendreSym.eq_zero_iff p D).2 h)) with h | h
    · exact h
    · exact absurd h hm


-- Parameters with the same Euler factors on `Re s > 1/2` give the same values, derivatives at `1`,
-- `α₆` and integrals `J(U)`.
private lemma transfer_params {α β α' β' α₁ β₁ α₁' β₁' : ℕ → ℂ}
    (hagree : ∀ p : ℕ, p.Prime → ∀ s : ℂ, 1 / 2 < s.re →
      eulerFactor α₁ β₁ α₁' β₁' p s = eulerFactor α β α' β' p s)
    (hpart : ∀ U' : ℝ, ∀ s : ℂ, 1 / 2 < s.re →
      partialEuler α₁ β₁ α₁' β₁' U' s = partialEuler α β α' β' U' s) :
    (∀ p : ℕ, p.Prime → eulerFactor α₁ β₁ α₁' β₁' p 1 = eulerFactor α β α' β' p 1) ∧
      (∀ p : ℕ, p.Prime →
        deriv (eulerFactor α₁ β₁ α₁' β₁' p) 1 = deriv (eulerFactor α β α' β' p) 1) ∧
      (∀ U' : ℝ, deriv (partialEuler α₁ β₁ α₁' β₁' U') 1 = deriv (partialEuler α β α' β' U') 1) ∧
      (∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (V d : ℝ) (c₁ c₂ : ℂ) (c₃ : ℝ),
        closingAlphaSix α₁ β₁ α₁' β₁' P V d c₁ c₂ c₃ = closingAlphaSix α β α' β' P V d c₁ c₂ c₃) ∧
      (∀ (U' d M σ : ℝ) (ψ : ℕ → ℂ), 1 / 2 < σ →
        oesterleIntegral d M ψ (partialEuler α₁ β₁ α₁' β₁' U') σ =
          oesterleIntegral d M ψ (partialEuler α β α' β' U') σ) := by
  have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have h1 : (1 : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by simp only [mem_ofPred_eq, one_re]; norm_num
  have hval : ∀ p : ℕ, p.Prime → eulerFactor α₁ β₁ α₁' β₁' p 1 = eulerFactor α β α' β' p 1 :=
    fun p hp => hagree p hp 1 (by simp only [one_re]; norm_num)
  have hder : ∀ p : ℕ, p.Prime →
      deriv (eulerFactor α₁ β₁ α₁' β₁' p) 1 = deriv (eulerFactor α β α' β' p) 1 := fun p hp =>
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hopen.mem_nhds h1)
      fun s hs => hagree p hp s hs)
  refine ⟨hval, hder, fun U' => Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (hopen.mem_nhds h1) fun s hs => hpart U' s hs), ?_, ?_⟩
  · intro P hP V d c₁ c₂ c₃
    have hsum : ∑ p ∈ P, (deriv (eulerFactor α₁ β₁ α₁' β₁' p) 1 /
        eulerFactor α₁ β₁ α₁' β₁' p 1).re =
        ∑ p ∈ P, (deriv (eulerFactor α β α' β' p) 1 / eulerFactor α β α' β' p 1).re :=
      Finset.sum_congr rfl fun p hp => by rw [hval p (hP p hp), hder p (hP p hp)]
    unfold closingAlphaSix
    rw [hsum]
  · intro U' d M σ ψ hσ
    have hfun : oesterleIntegrand d M ψ (partialEuler α₁ β₁ α₁' β₁' U') σ =
        oesterleIntegrand d M ψ (partialEuler α β α' β' U') σ := by
      funext t
      have hre : 1 / 2 < ((σ : ℂ) + t * I).re := by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        exact hσ
      simp only [oesterleIntegrand, hpart U' _ hre]
    simp only [oesterleIntegral, hfun]


/-- **The closing inequalities of Oesterlé's proof.** Let `M > 0`, `γ(s) = M^s Γ(s)²` and
`Ψ = L(ψ, ·)` satisfy the hypotheses of the evaluation of `J(U)` (`Ψ'` its holomorphic extension to
an open `W ⊇ {Re s ≥ 1}` with `γΨ'` of rapid decay, `Ψ' = (s - 1) Ψ₁`, `Ψ₁(1) ≠ 0`, `σ > 3/2`,
`0 < η ≤ 1/4`, `η' > 0`) and Oesterlé's condition (C1) on `ψ`; let `c₁ = M Ψ₁(1)`,
`c₂ = φ'(1)/φ(1)` for `φ(s) = M^s Γ(s)² Ψ₁(s)`, and `c₃` the constant of (3.2.2), and let
`σ' > 1`. There are `λ₀` and `c₇` with `c₇(λ) → 0` such that the following holds for `λ ≥ λ₀`.
Let `-d` be a fundamental discriminant, `h = h(-d)`, `d ≥ e^{λh}`, `U = (√d/2)^{1/m}`,
`V = (d/4)^{1/h}`, `P(d)` the primes dividing `d` other than the largest, `P_U(d)` those below
`U`, `α₁ = (1 + h/U)(1 + V^{-1})/(1 - V^{-1})`, and let `G = ∑ g_n n^{-s} = ∏_p G_p` satisfy
(C1) and (C2). Then Oesterlé's (3.5.1)–(3.5.6) hold, with `P_U(d)` in (3.5.2)–(3.5.4) and `α₆`
and `Re c₂` in `α₆`; and `V ≥ e²`, `α₆ > 0`,
`α₅/α₆ ≤ 1 + c₇(λ)`, and `α₅ ∏_{p ∈ P(d), p ≥ U} (1 + 1/p) ≤ (1 + c₇(λ)) α₆`. The statement is
existential; the proof gives `λ₀` and `c₇` explicitly.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, `V`, `P(d)`, (3.5.1)–(3.5.6), `α₁`–`α₆`,
`λ₀` and `c₇(λ)` (pp. 318–319), with `P(d)` restricted to the primes below `U` in (3.5.2)–(3.5.4)
and `α₆`. -/
theorem oesterle_closing_inequalities {M : ℝ} (hM : 0 < M) {W : Set ℂ} {Ψ' Ψ₁ : ℂ → ℂ}
    {ψ : ℕ → ℂ} (hWo : IsOpen W) (hsub : {s : ℂ | 1 ≤ s.re} ⊆ W)
    (hΨ'eq : ∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s)
    (hdec : RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1))
    (hΨ₁ : DifferentiableOn ℂ Ψ₁ W) (hΨfac : ∀ s ∈ W, Ψ' s = (s - 1) * Ψ₁ s) (hΨ₁1 : Ψ₁ 1 ≠ 0)
    (hψ : ∀ n ≠ 0, ‖ψ n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ zetaTwoSqCoeffs n)
    {σ : ℝ} (hσ : 3 / 2 < σ) {η η' : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hη' : 0 < η')
    (hR : Icc (1 - η) σ ×ℂ Icc (-η') η' ⊆ W) {σ' : ℝ} (hσ' : 1 < σ') :
    ∃ lam₀ : ℝ, ∃ c₇ : ℝ → ℝ, Tendsto c₇ atTop (𝓝 0) ∧ ∀ lam : ℝ, lam₀ ≤ lam → ∀ d : ℕ,
      ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)) →
      ∀ g α β α' β' : ℕ → ℂ, (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s) →
      (∀ s : ℂ, 3 / 2 < s.re →
        HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s)) →
      (∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p) →
      (∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
        (reducedFormsCoeffs (reducedFormsOfDiscriminant (-(d : ℤ))) ⍟
          reducedFormsCoeffs (reducedFormsOfDiscriminant (-(d : ℤ)))) n) →
      let h : ℕ := gaussClassNumber (-(d : ℤ))
      let U : ℝ := oesterleU d h
      let V : ℝ := ((d : ℝ) / 4) ^ (1 / (h : ℝ))
      let Pd : Finset ℕ := d.primeFactors.erase (d.primeFactors.sup id)
      let PU : Finset ℕ := Pd.filter fun p : ℕ => (p : ℝ) < U
      let G : ℂ → ℂ := partialEuler α β α' β' U
      let c₁ : ℂ := M * Ψ₁ 1
      let c₂ : ℂ := deriv (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) 1 / (M * Ψ₁ 1)
      let c₃ : ℝ := residueRemainderConst M Ψ' η η'
      let α₁ : ℝ := (1 + h / U) * (1 + V⁻¹) / (1 - V⁻¹)
      let α₅ : ℝ := α₁ + M / 72 / (2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ)) * (h / √U) *
          (|Real.log (d * M / U)| + 3) ^ 4 +
        4 * Real.pi ^ 2 * Real.exp 1 * M ^ (3 / 2 : ℝ) * max 2 (Real.log (4 * M)) /
          (2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ)) * (h / √(d : ℝ))
      let α₆ : ℝ := closingAlphaSix α β α' β' PU V d c₁ c₂ c₃
      Real.exp (lam * h) ≤ d →
      (1 ≤ ∑ q ∈ reducedFormsOfDiscriminant (-(d : ℤ)), ((q.1 : ℝ))⁻¹ ∧
        ∑ q ∈ reducedFormsOfDiscriminant (-(d : ℤ)), ((q.1 : ℝ))⁻¹ ≤
          α₁ * ∏ p ∈ Pd, (1 + 1 / (p : ℝ))) ∧
      ((1 - V ^ (-(1 / 2 : ℝ))) / (1 + V ^ (-(1 / 2 : ℝ)))) ^ 2 *
          ∏ p ∈ PU, ‖eulerFactor α β α' β' p 1‖ ≤ ‖G 1‖ ∧
        (∑ p ∈ PU, (deriv (eulerFactor α β α' β' p) 1 / eulerFactor α β α' β' p 1).re) -
            4 * V ^ (-(1 / 2 : ℝ)) / (1 - V⁻¹) * Real.log V ≤ (deriv G 1 / G 1).re ∧
        (∀ s : ℂ, 3 / 4 ≤ s.re → ‖G s‖ ≤
          (1 + V ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - V ^ (-(1 / 4 : ℝ))) ^ 4 *
            (∏ p ∈ PU, ((1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)⁻¹) * ‖G 1‖) ∧
        ‖oesterleIntegral (d : ℝ) M ψ
            (L fun n => if n ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g n) (σ' + 1 / 2)‖ ≤
          2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) * α₅ * h * ∏ p ∈ Pd, (1 + 1 / (p : ℝ)) ∧
        ‖c₁‖ * α₆ * Real.log d * ∏ p ∈ PU, ‖eulerFactor α β α' β' p 1‖ ≤
          ‖oesterleIntegral d M ψ G σ‖ ∧
        Real.exp 2 ≤ V ∧ 0 < α₆ ∧ α₅ / α₆ ≤ 1 + c₇ lam ∧
        α₅ * ∏ p ∈ Pd.filter (fun p : ℕ => U ≤ p), (1 + 1 / (p : ℝ)) ≤ (1 + c₇ lam) * α₆ := by
  have hc₁ : (M : ℂ) * Ψ₁ 1 ≠ 0 := mul_ne_zero (by exact_mod_cast hM.ne') hΨ₁1
  obtain ⟨lam₀, c₇, hc₇, H7⟩ := exists_closingConstants_ratio_le hM hc₁
    (deriv (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) 1 / (M * Ψ₁ 1))
    (residueRemainderConst M Ψ' η η')
  obtain ⟨C, -, HC⟩ := exists_closingPrimes_bounds
  refine ⟨max lam₀ 2, c₇, hc₇, ?_⟩
  intro lam hlam d hD g α β α' β' hg hprod hC2 hgC1 h U V Pd PU G c₁ c₂ c₃ α₁ α₅ α₆ hdl
  have hlam0 : lam₀ ≤ lam := le_trans (le_max_left _ _) hlam
  have hlam2 : 2 ≤ lam := le_trans (le_max_right _ _) hlam
  obtain ⟨hh, -, -, -, -⟩ := HC d hD
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  -- `d > 4`
  have hd7 : (7 : ℝ) < d := by
    have he : (7 : ℝ) < Real.exp 2 := by
      have := Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    exact he.trans_le ((Real.exp_le_exp.2 (by nlinarith)).trans hdl)
  have hd4 : 4 < d := by exact_mod_cast (show (4 : ℝ) < d by linarith)
  have hnat : (-(d : ℤ)).natAbs = d := by simp
  -- Oesterlé's (1.3.2) and (3.5.1)
  have h132 : ∀ n : ℕ, reducedFormsCoeffs (reducedFormsOfDiscriminant (-(d : ℤ))) n =
      (AbsMoebiusKronecker.nu (-(d : ℤ)) n : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [reducedFormsCoeffs_zero]; simp
    · exact reducedFormsCoeffs_eq_nu hD.2 (by omega) hn
  have hC1 : ∑ q ∈ reducedFormsOfDiscriminant (-(d : ℤ)), ((q.1 : ℝ))⁻¹ ≤
      α₁ * ∏ p ∈ Pd, (1 + 1 / (p : ℝ)) := (sum_inv_reducedForms_first_le hD hd4).2
  -- Lemme 1
  obtain ⟨L1, L2, L3⟩ := oesterle_lemme_one hD (by rw [hnat]; exact hd4) fun n _ => h132 n
  rw [hnat] at L1 L2 L3
  have hdvd : ∀ p : ℕ, p.Prime → (kroneckerSym (-(d : ℤ)) p = 0 ↔ p ∣ d) := fun p hp => by
    rw [(kroneckerSym_prime_facts hp).1, Int.dvd_neg, Int.natCast_dvd_natCast]
  have hP : ∀ p, p ∈ PU ↔ p.Prime ∧ (p : ℝ) < U ∧ kroneckerSym (-(d : ℤ)) p = 0 := by
    intro p
    simp only [PU, Pd, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨-, hp, hpd, -⟩, hpU⟩
      exact ⟨hp, hpU, (hdvd p hp).2 hpd⟩
    · rintro ⟨hp, hpU, h0⟩
      refine ⟨⟨fun he => ?_, hp, (hdvd p hp).1 h0, by omega⟩, hpU⟩
      rw [← he] at L3
      linarith
  have hV : ∀ p : ℕ, p.Prime → (p : ℝ) < U → kroneckerSym (-(d : ℤ)) p ≠ 0 →
      kroneckerSym (-(d : ℤ)) p ≠ -1 → V ≤ p := fun p hp _ h0 hm =>
    L2 p hp ((kroneckerSym_prime_facts hp).2 h0 hm)
  have hone : ∀ p q : ℕ, p.Prime → q.Prime → (p : ℝ) < U → (q : ℝ) < U →
      kroneckerSym (-(d : ℤ)) p ≠ 0 → kroneckerSym (-(d : ℤ)) p ≠ -1 →
      kroneckerSym (-(d : ℤ)) q ≠ 0 → kroneckerSym (-(d : ℤ)) q ≠ -1 → p = q :=
    fun p q hp hq hpU hqU hp0 hpm hq0 hqm => L1 p q hp hq hpU.le hqU.le
      ((kroneckerSym_prime_facts hp).2 hp0 hpm) ((kroneckerSym_prime_facts hq).2 hq0 hqm)
  -- the change of parameters
  obtain ⟨A, B, A', B', hC2', hagree, hpart, hshape⟩ := exists_params_localShapeBelow hD.2 hg
    hprod hC2 hgC1 (fun p _ i => h132 (p ^ i)) hP hV hone
  obtain ⟨tv, -, td, tα6, tJ⟩ := transfer_params hagree hpart
  have hPUp : ∀ p ∈ PU, p.Prime := fun p hp => ((hP p).1 hp).1
  have hprod1 : ∏ p ∈ PU, ‖eulerFactor A B A' B' p 1‖ = ∏ p ∈ PU, ‖eulerFactor α β α' β' p 1‖ :=
    Finset.prod_congr rfl fun p hp => by rw [tv p (hPUp p hp)]
  have hG1 : partialEuler A B A' B' U 1 = G 1 := hpart U 1 (by simp only [one_re]; norm_num)
  -- the ratio of the closing constants
  obtain ⟨hVe, h6pos, hratio, habs⟩ := H7 lam hlam0 d hD A B A' B' hC2' PU
    (Finset.filter_subset _ _) hdl
  rw [tα6 PU hPUp] at h6pos hratio habs
  have hV1 : 1 < V := lt_of_lt_of_le (by have := Real.add_one_le_exp (2 : ℝ); linarith) hVe
  refine ⟨sum_inv_reducedForms_first_le hD hd4, ?_, ?_, fun s hs => ?_, ?_, ?_, hVe, h6pos,
    hratio, habs⟩
  · -- (3.5.2)
    have := norm_partialEuler_one_ge hC2' hV1 hshape
    rwa [hprod1, hG1] at this
  · -- (3.5.3)
    have := re_logDeriv_partialEuler_one_ge hC2' hVe hshape
    have hsum : ∑ p ∈ PU, (deriv (eulerFactor A B A' B' p) 1 / eulerFactor A B A' B' p 1).re =
        ∑ p ∈ PU, (deriv (eulerFactor α β α' β' p) 1 / eulerFactor α β α' β' p 1).re :=
      Finset.sum_congr rfl fun p hp => by
        rw [tv p (hPUp p hp), (transfer_params hagree hpart).2.1 p (hPUp p hp)]
    rwa [hsum, td U, hG1] at this
  · -- (3.5.4)
    have := norm_partialEuler_le_of_three_quarters_le hC2' hV1 hshape hs
    rwa [hpart U s (by linarith), hG1] at this
  · -- (3.5.5)
    have hU1 : 1 ≤ U := ((oesterleM_spec hh).2.2.1 d hd4).1.le
    have hC1' : ∑ q ∈ reducedFormsOfDiscriminant (-(d : ℤ)), ((q.1 : ℝ))⁻¹ ≤
        α₁ * ∏ p ∈ (d : ℤ).natAbs.primeFactors.erase ((d : ℤ).natAbs.primeFactors.sup id),
          (1 + 1 / (p : ℝ)) := by
      simpa only [Int.natAbs_natCast] using hC1
    have := norm_oesterleIntegral_le_closingAlphaFive (d := (d : ℤ)) hD hM hU1 hσ' ψ g hψ hgC1 hC1'
    simp only [Int.cast_natCast, Int.natAbs_natCast] at this
    exact this.trans_eq (by ring)
  · -- (3.5.6)
    have h6A : 0 ≤ closingAlphaSix A B A' B' PU V d c₁ c₂ c₃ := by
      rw [tα6 PU hPUp]; exact h6pos.le
    have := closingAlphaSix_mul_le_norm_oesterleIntegral (d := (d : ℝ)) (α := A) (β := B)
      (α' := A') (β' := B') (P := PU) (U := U) (V := V) (by linarith) hM hC2' hWo
      hsub hΨ'eq hdec hΨ₁ hΨfac hΨ₁1 hσ hη hη4 hη' hR hVe hshape h6A
    rwa [tα6 PU hPUp, hprod1, tJ U d M σ ψ (by linarith)] at this

end OesterleFundamentalIdentity
end MetaMathlibExt
