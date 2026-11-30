/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.ReducibleFiniteImage
public import MathlibExt.NumberTheory.PrimeCounting.DirichletDensityArithmeticProgression
public import MathlibExt.NumberTheory.NumberField.ArithFrobAlgebraicClosure
public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon

/-!
# Irreducibility of the Galois representation of a weight-one cusp form

* `MetaMathlibExt.IrreducibilityWeightOne.not_stable_line_of_weight_one`: Deligne–Serre §8.7,
  conditional on `DirichletCharOfGalois` and `Rankin511`.
-/

@[expose] public section

open Matrix CongruenceSubgroup ModularFormClass MetaMathlibExt.NumberTheory.PrimeCounting

namespace MetaMathlibExt.IrreducibilityWeightOne

local notation "GQ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- **Finite-order characters of `Gal(ℚ̄/ℚ)` unramified outside `N` are Dirichlet characters**, as
an explicit hypothesis: a character `χ : Gal(ℚ̄/ℚ) → ℂˣ` with open kernel, trivial on the inertia
groups at the primes `p ∤ N`, agrees at every arithmetic Frobenius element at `p ∤ N` with `ψ(p)`
for a Dirichlet character `ψ` mod some `M` whose prime factors divide `N`.

This is the part of the identification of Deligne–Serre, Remarques 4.4 and 4.5, that their §8.7
uses; it is class field theory over `ℚ` (the Kronecker–Weber theorem), which is not in Lean. The
value at complex conjugation, also part of Remarque 4.5, is not stated, as the proof here does not
need it.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Remarques 4.4 and 4.5, p. 514; §8.7, p. 526. -/
def DirichletCharOfGalois : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : GQ →* ℂˣ), IsOpen (χ.ker : Set GQ) →
    (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)),
      𝔭.IsMaximal → 𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ ∈ 𝔭.inertia GQ, χ σ = 1) →
    ∃ (M : ℕ) (_ : NeZero M) (ψ : DirichletCharacter ℂ M), (∀ q : ℕ, q.Prime → q ∣ M → q ∣ N) ∧
      ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)),
        𝔭.IsMaximal → 𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (χ σ : ℂ) = ψ (p : ZMod M)

/-- **Rankin's bound (5.1.1) in weight one**, as an explicit hypothesis: for a nonzero cusp form `f`
of weight one on `Γ₁(N)` with Nebentypus `ε` that is an eigenvector of the `T_p`, `p ∤ N`, with
eigenvalues `a p` (written through the action of `T_p` on `q`-expansions), the series
`∑_{p ∤ N} |a_p|² p^{-s}` converges for `s > 1` and there is `C` with
`∑_{p ∤ N} |a_p|² p^{-s} ≤ log (1/(s-1)) + C` for `s` near `1`, `s > 1`.

This is (5.1.1) of Deligne–Serre for `k = 1`, deduced there from the analytic properties of the
Rankin–Selberg series; it is not in Lean.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Proposition 5.1 and (5.1.1), pp. 514–515. -/
def Rankin511 : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : DirichletCharacter ℂ N) (f : ModularForm (Gamma1 N) 1),
    (∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) → f ≠ 0 → ModularForm.HasNebentypus ε f →
    ∀ a : ℕ → ℂ, (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) →
    (∀ x : ℝ, 1 < x →
      Summable fun p : {p : ℕ // p.Prime ∧ ¬p ∣ N} ↦ ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-x)) ∧
    ∃ C : ℝ, ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Ioi 1),
      ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-x) ≤ -Real.log (x - 1) + C

-- `|u + v|² = 2 + 2 Re (u / v)` for `|u| = |v| = 1`.
theorem norm_add_sq_of_norm_eq_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u + v‖ ^ 2 = 2 + 2 * (u / v).re := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hnu : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  have hnv : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, hv, one_pow]
  have hconj : (starRingEnd ℂ) v = v⁻¹ := by
    rw [Complex.inv_def, hnv, inv_one, Complex.ofReal_one, mul_one]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, hnu, hnv, hconj, div_eq_mul_inv]
  ring

-- `n ↦ n^{-x}` is summable for `x > 1`.
private theorem summable_rpow_neg'' {x : ℝ} (hx : 1 < x) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ (-x) := by
  simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.2 hx

-- Removing the primes dividing `N` changes `∑_p c(p) p^{-x}`, `|c| ≤ 1`, by at most `d(N)`.
theorem abs_tsum_primes_sub_le (N : ℕ) [NeZero N] (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) {x : ℝ}
    (hx : 1 < x) :
    |(∑' p : {p : ℕ // p.Prime}, c p * ((p : ℕ) : ℝ) ^ (-x)) -
      ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, c p * ((p : ℕ) : ℝ) ^ (-x)| ≤ N.divisors.card := by
  classical
  set g : ℕ → ℝ := fun n ↦ c n * (n : ℝ) ^ (-x)
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-x) := fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hg : Summable g := by
    refine Summable.of_norm_bounded (summable_rpow_neg'' hx) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn n)]
    exact mul_le_of_le_one_left (hnn n) (hc n)
  change |(∑' p : ({p : ℕ | p.Prime} : Set ℕ), g p) -
    ∑' p : ({p : ℕ | p.Prime ∧ ¬p ∣ N} : Set ℕ), g p| ≤ _
  rw [tsum_subtype, tsum_subtype, ← Summable.tsum_sub (hg.indicator _) (hg.indicator _)]
  have hdiff : ∀ n, ({p : ℕ | p.Prime} : Set ℕ).indicator g n -
      ({p : ℕ | p.Prime ∧ ¬p ∣ N} : Set ℕ).indicator g n =
      ({p : ℕ | p.Prime ∧ p ∣ N} : Set ℕ).indicator g n := fun n ↦ by
    by_cases hp : n.Prime <;> by_cases hd : n ∣ N <;> simp [Set.indicator, hp, hd]
  simp_rw [hdiff]
  rw [tsum_eq_sum (s := N.divisors) fun n hn ↦ Set.indicator_of_notMem
    (fun h : n ∈ ({p : ℕ | p.Prime ∧ p ∣ N} : Set ℕ) ↦
      hn (Nat.mem_divisors.2 ⟨h.2, NeZero.ne N⟩)) _]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ n ∈ N.divisors, |({p : ℕ | p.Prime ∧ p ∣ N} : Set ℕ).indicator g n|
      ≤ ∑ _n ∈ N.divisors, (1 : ℝ) := Finset.sum_le_sum fun n hn ↦ by
        rw [Set.indicator_apply]
        split_ifs
        · have hn1 : (1 : ℝ) ≤ n := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ne_of_gt (Nat.pos_of_mem_divisors hn))
          rw [abs_mul, abs_of_nonneg (hnn n)]
          calc |c n| * (n : ℝ) ^ (-x) ≤ 1 * 1 := mul_le_mul (hc n)
                (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)) (hnn n) zero_le_one
            _ = 1 := one_mul 1
        · simp
    _ = N.divisors.card := by simp

/-- **Irreducibility of the Galois representation of a weight-one cusp form.** Let `N ≥ 1`, `ε` a
Dirichlet character mod `N`, and `f ≠ 0` a cusp form of weight one on `Γ₁(N)` with Nebentypus `ε`,
an eigenvector of the Hecke operators `T_p`, `p ∤ N`, with eigenvalues `a p`. Let
`ρ : Gal(ℚ̄/ℚ) → GL₂(ℂ)` be a homomorphism with open kernel, unramified outside `N`, with
`Tr ρ(σ) = a p` for every arithmetic Frobenius element `σ` at a prime `p ∤ N`. Then no line `L` of
`ℂ²` is stable under every `ρ(σ)`.

This is conditional on two explicit hypotheses: `DirichletCharOfGalois`, the part of
Deligne–Serre's Remarques 4.4–4.5 (class field theory over `ℚ`) the proof uses, and `Rankin511`,
Rankin's bound (5.1.1) for `k = 1`. The proof follows §8.7 of Deligne–Serre: a reducible `ρ` is
`χ₁ ⊕ χ₂` (`ReducibleFiniteImage.exists_chars_of_reducible`), `χ₁χ₂⁻¹` comes from a Dirichlet
character `ψ`, and `|a_p|² = 2 + 2 Re ψ(p)`; whether or not `ψ = 1`, the prime sums
(`prime_sums_near_one`) give `∑_{p ∤ N} |a_p|² p^{-s} ≥ 2 log (1/(s-1)) - O(1)`, contradicting
Rankin's bound. The case split replaces Deligne–Serre's use of `ε(-1) = -1`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.7, pp. 526–527; Remarques 4.4 and 4.5, p. 514; (5.1.1), p. 515. -/
theorem not_stable_line_of_weight_one (hKW : DirichletCharOfGalois) (hR : Rankin511) {N : ℕ}
    [NeZero N] {ε : DirichletCharacter ℂ N} (f : ModularForm (Gamma1 N) 1)
    (hcusp : ∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) (hf0 : f ≠ 0)
    (hfε : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n)
    (ρ : GQ →* GL (Fin 2) ℂ) (hopen : IsOpen (ρ.ker : Set GQ))
    (hunr : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)),
      𝔭.IsMaximal → 𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ ∈ 𝔭.inertia GQ, ρ σ = 1)
    (htr : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)),
      𝔭.IsMaximal → 𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
        (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).trace = a p)
    (L : Submodule ℂ (Fin 2 → ℂ)) (hL1 : Module.finrank ℂ L = 1) :
    ¬∀ σ, ∀ v ∈ L, (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ L := by
  classical
  intro hst
  have : Finite ρ.range := by
    have := Subgroup.quotient_finite_of_isOpen ρ.ker hopen
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv
  obtain ⟨χ₁, χ₂, P, hP⟩ := ReducibleFiniteImage.exists_chars_of_reducible ρ L hL1 hst
  -- the characters are trivial on the kernel of `ρ`
  have e1 : ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ) =
      1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hker : ∀ g, ρ g = 1 → χ₁ g = 1 ∧ χ₂ g = 1 := by
    intro g hg
    have h := (hP g).1
    rw [hg, Units.val_one] at h
    have hD : Matrix.diagonal ![(χ₁ g : ℂ), χ₂ g] = 1 := by
      have h' := congrArg (fun X ↦ ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * X *
        (P : Matrix (Fin 2) (Fin 2) ℂ)) h
      simp only [Matrix.mul_one, e1] at h'
      rw [Matrix.mul_assoc, Matrix.mul_assoc, e1, Matrix.mul_one, ← Matrix.mul_assoc, e1,
        Matrix.one_mul] at h'
      exact h'.symm
    have h0 := congrFun (congrFun hD 0) 0
    have h1 := congrFun (congrFun hD 1) 1
    exact ⟨by simpa using h0, by simpa using h1⟩
  -- their values are roots of unity
  have hnorm : ∀ g, ‖(χ₁ g : ℂ)‖ = 1 ∧ ‖(χ₂ g : ℂ)‖ = 1 := by
    intro g
    obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite (⟨ρ g, g, rfl⟩ : ρ.range)).exists_pow_eq_one
    have h1 : ρ (g ^ n) = 1 := by
      rw [map_pow]; simpa using congrArg Subtype.val hpow
    obtain ⟨h₁, h₂⟩ := hker _ h1
    rw [map_pow] at h₁ h₂
    exact ⟨Complex.norm_eq_one_of_pow_eq_one (by rw [← Units.val_pow_eq_pow_val, h₁,
      Units.val_one]) hn.ne', Complex.norm_eq_one_of_pow_eq_one (by rw [← Units.val_pow_eq_pow_val,
      h₂, Units.val_one]) hn.ne'⟩
  -- `χ = χ₁ χ₂⁻¹` is a Dirichlet character `ψ`
  set χ : GQ →* ℂˣ := χ₁ * χ₂⁻¹ with hχ
  have hχv : ∀ g, (χ g : ℂ) = χ₁ g / χ₂ g := fun g ↦ by simp [χ, div_eq_mul_inv]
  have hχker : ∀ g, ρ g = 1 → χ g = 1 := fun g hg ↦ by
    obtain ⟨h1, h2⟩ := hker g hg; simp [χ, h1, h2]
  have hχopen : IsOpen (χ.ker : Set GQ) :=
    Subgroup.isOpen_mono (fun g hg ↦ MonoidHom.mem_ker.2 (hχker g (MonoidHom.mem_ker.1 hg))) hopen
  obtain ⟨M, _, ψ, hMN, hψ⟩ := hKW N χ hχopen fun p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ ↦
    hχker σ (hunr p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ)
  have hap : ∀ p : ℕ, p.Prime → ¬p ∣ N → ‖a p‖ ^ 2 = 2 + 2 * (ψ (p : ZMod M)).re := by
    intro p hp hpN
    obtain ⟨𝔭, h𝔭, hp𝔭, σ, hσ⟩ := AlgebraicClosure.existsArithFrob p hp
    rw [← htr p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ, (hP σ).2.1, ← hψ p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ, hχv]
    exact norm_add_sq_of_norm_eq_one (hnorm σ).1 (hnorm σ).2
  have hre : ∀ n : ℕ, |(ψ (n : ZMod M)).re| ≤ 1 := fun n ↦
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one ψ _)
  -- the analytic estimates, eventually as `x → 1⁺`
  obtain ⟨hS₀, hchar⟩ := prime_sums_near_one
  obtain ⟨C₀, hC₀⟩ := hS₀.bound
  obtain ⟨-, CR, hCR⟩ := hR N ε f hcusp hf0 hfε a ha
  -- a lower bound for the real parts of `∑_{p ∤ N} ψ(p) p^{-x}`
  have hRe : ∃ C₁ : ℝ, ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Ioi 1), -C₁ ≤
      ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, (ψ (p : ZMod M)).re * ((p : ℕ) : ℝ) ^ (-x) := by
    by_cases hψ1 : ψ = 1
    · refine ⟨0, Filter.Eventually.of_forall fun x ↦ ?_⟩
      rw [neg_zero]
      refine tsum_nonneg fun p ↦ ?_
      have hu : IsUnit (((p : ℕ) : ZMod M)) := (ZMod.isUnit_iff_coprime _ M).2
        ((Nat.Prime.coprime_iff_not_dvd p.2.1).2 fun h ↦ p.2.2 (hMN _ p.2.1 h))
      rw [hψ1, MulChar.one_apply hu, Complex.one_re, one_mul]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · obtain ⟨Cψ, hCψ⟩ := (hchar M ψ hψ1).bound
      refine ⟨Cψ + N.divisors.card, ?_⟩
      filter_upwards [hCψ, self_mem_nhdsWithin] with x hx hx1
      have hx1 : 1 < x := hx1
      have hsum : Summable fun p : {p : ℕ // p.Prime} ↦
          ψ (p : ZMod M) * ((((p : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ) := by
        refine Summable.of_norm_bounded ((summable_rpow_neg'' hx1).subtype _) fun p ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (DirichletCharacter.norm_le_one ψ _)
      have hreT : (∑' p : {p : ℕ // p.Prime},
          ψ (p : ZMod M) * ((((p : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ)).re =
          ∑' p : {p : ℕ // p.Prime}, (ψ (p : ZMod M)).re * ((p : ℕ) : ℝ) ^ (-x) := by
        rw [Complex.re_tsum hsum]
        exact tsum_congr fun p ↦ by simp
      have h1 := abs_tsum_primes_sub_le N (fun n ↦ (ψ (n : ZMod M)).re) hre hx1
      have h2 : -Cψ ≤ (∑' p : {p : ℕ // p.Prime}, ψ (p : ZMod M) *
          ((((p : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ)).re := by
        have := (Complex.abs_re_le_norm _).trans (hx.trans_eq (by rw [norm_one, mul_one]))
        exact neg_le_of_abs_le this
      rw [hreT] at h2
      have := (abs_le.1 h1).2
      linarith
  obtain ⟨C₁, hC₁⟩ := hRe
  -- `-log (x - 1) → ∞` as `x → 1⁺`
  have h0 : Filter.Tendsto (fun x : ℝ ↦ x - 1) (nhdsWithin 1 (Set.Ioi 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 1))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.2 (show (1 : ℝ) < x from hx)
  have hlog : Filter.Tendsto (fun x : ℝ ↦ -Real.log (x - 1)) (nhdsWithin 1 (Set.Ioi 1))
      Filter.atTop := Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h0)
  obtain ⟨x, hxD, hC₀x, hCRx, hC₁x, hx1⟩ := ((hlog.eventually (Filter.eventually_gt_atTop
    (CR + 2 * C₀ + 2 * N.divisors.card + 2 * C₁))).and (hC₀.and (hCR.and (hC₁.and
    self_mem_nhdsWithin)))).exists
  have hx1 : 1 < x := hx1
  -- the three sums at `x`
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-x) := fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hsN : Summable fun p : {p : ℕ // p.Prime ∧ ¬p ∣ N} ↦ ((p : ℕ) : ℝ) ^ (-x) :=
    (summable_rpow_neg'' hx1).subtype _
  have hsR : Summable fun p : {p : ℕ // p.Prime ∧ ¬p ∣ N} ↦
      (ψ (p : ZMod M)).re * ((p : ℕ) : ℝ) ^ (-x) := by
    refine Summable.of_norm_bounded hsN fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn _)]
    exact mul_le_of_le_one_left (hnn _) (hre _)
  have hrank : ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-x) =
      2 * ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, ((p : ℕ) : ℝ) ^ (-x) +
        2 * ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, (ψ (p : ZMod M)).re * ((p : ℕ) : ℝ) ^ (-x) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (hsN.mul_left 2) (hsR.mul_left 2)]
    refine tsum_congr fun p ↦ ?_
    rw [hap p p.2.1 p.2.2]
    ring
  have hS := abs_tsum_primes_sub_le N (fun _ ↦ 1) (fun _ ↦ by simp) hx1
  simp only [one_mul] at hS
  have hS0 := hC₀x
  rw [Real.norm_eq_abs, norm_one, mul_one, one_div, Real.log_inv] at hS0
  have h₁ := (abs_le.1 hS).2
  have h₂ := (abs_le.1 hS0).1
  rw [hrank] at hCRx
  set S := ∑' p : {p : ℕ // p.Prime}, ((p : ℕ) : ℝ) ^ (-x)
  set SN := ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, ((p : ℕ) : ℝ) ^ (-x)
  linarith

end MetaMathlibExt.IrreducibilityWeightOne
