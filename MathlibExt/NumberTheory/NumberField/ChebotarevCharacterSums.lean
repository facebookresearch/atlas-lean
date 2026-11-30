/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.UniformBoundModL
public import MathlibExt.NumberTheory.NumberField.ArithFrobAlgebraicClosure
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.Invariant.Profinite

/-!
# Prime sums of a Galois character, from the Chebotarev density theorem

* `MetaMathlibExt.ChebotarevCharacterSums.norm_tsum_le_of_chebotarev`: assuming the Chebotarev
  density theorem, the sum `∑_{p ∤ N} χ(Frob_p) p^{-x}` of a nontrivial finite-order character `χ`
  of `Gal(ℚ̄/ℚ)` is `o(∑_p p^{-x})` as `x → 1⁺`.
* `MetaMathlibExt.ChebotarevCharacterSums.exists_frobValue`: an unramified character takes one
  value at all arithmetic Frobenius elements at `p`.
-/

@[expose] public section
open Filter Topology MetaMathlibExt.UniformBoundModL
open scoped Pointwise

namespace MetaMathlibExt.ChebotarevCharacterSums

local notation "GQ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

local notation "ℤ̄" => integralClosure ℤ (AlgebraicClosure ℚ)

-- `Gal(ℚ̄/ℚ)` acts transitively on the primes of `ℤ̄` over a given prime of `ℤ`.
theorem exists_smul_eq (P Q : Ideal ℤ̄) [P.IsPrime] [Q.IsPrime] (h : P.under ℤ = Q.under ℤ) :
    ∃ g : GQ, Q = g • P := by
  have : IsGalois ℚ (AlgebraicClosure ℚ) := by
    have h : @IsGalois ℚ _ (AlgebraicClosure ℚ) _ (AlgebraicClosure.instAlgebra ℚ) :=
      inferInstance
    exact h
  have : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) := by
    have h : @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _
        (AlgebraicClosure.instAlgebra ℚ) := inferInstance
    exact Algebra.isAlgebraic_iff_isIntegral.mp h
  let _ : TopologicalSpace ℤ̄ := ⊥
  have : DiscreteTopology ℤ̄ := ⟨rfl⟩
  have : ContinuousSMul GQ ℤ̄ := by
    refine continuousSMul_iff_stabilizer_isOpen.mpr fun b => ?_
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(b : AlgebraicClosure ℚ)}) :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsIntegral.isIntegral (b : AlgebraicClosure ℚ))
    refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen
      (IntermediateField.adjoin ℚ {(b : AlgebraicClosure ℚ)}))
    intro g hg
    rw [MulAction.mem_stabilizer_iff]
    apply Subtype.ext
    change g • (b : AlgebraicClosure ℚ) = b
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    exact hg _ (IntermediateField.mem_adjoin_simple_self ℚ (b : AlgebraicClosure ℚ))
  have : Algebra.IsInvariant ℤ ℤ̄ GQ := ⟨fun b hb => by
    have hb' : (b : AlgebraicClosure ℚ) ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro g
      exact congrArg (fun z : ℤ̄ => (z : AlgebraicClosure ℚ)) (hb g)
    obtain ⟨r, hr⟩ := hb'
    have hrint : IsIntegral ℤ r := by
      have h := b.2
      rw [mem_integralClosure_iff, ← hr] at h
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ (AlgebraicClosure ℚ))
        (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mp h
    obtain ⟨n, hn⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hrint
    refine ⟨n, Subtype.ext ?_⟩
    change ((algebraMap ℤ ℤ̄ n : ℤ̄) : AlgebraicClosure ℚ) = b
    rw [← hr, ← hn]
    simp⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite P Q h

variable {N : ℕ} {χ : GQ →* ℂˣ}

-- A character unramified at `p` takes the same value at all arithmetic Frobenius elements at
-- the primes over `p`.
theorem eq_of_isArithFrobAt
    (hunr : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ 𝔭 : Ideal ℤ̄, 𝔭.IsMaximal →
      𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ ∈ 𝔭.inertia GQ, χ σ = 1)
    {p : ℕ} (hp : p.Prime) (hpN : ¬p ∣ N) {𝔭 𝔭' : Ideal ℤ̄} (h𝔭 : 𝔭.IsMaximal)
    (h𝔭' : 𝔭'.IsMaximal) (hu : 𝔭.under ℤ = Ideal.span {(p : ℤ)})
    (hu' : 𝔭'.under ℤ = Ideal.span {(p : ℤ)}) {σ σ' : GQ} (hσ : IsArithFrobAt ℤ σ 𝔭)
    (hσ' : IsArithFrobAt ℤ σ' 𝔭') : χ σ' = χ σ := by
  have := h𝔭.isPrime
  have := h𝔭'.isPrime
  obtain ⟨g, hg⟩ := exists_smul_eq 𝔭 𝔭' (hu.trans hu'.symm)
  have h1 := hσ.conj g
  rw [← hg] at h1
  have h3 := hunr p hp hpN 𝔭' h𝔭' hu' _ (hσ'.mul_inv_mem_inertia h1)
  rw [map_mul, map_inv, map_mul, map_mul, map_inv, mul_inv_eq_one] at h3
  rw [h3, mul_comm (χ g), mul_assoc, mul_inv_cancel, mul_one]

-- The value of an unramified character at the arithmetic Frobenius elements at `p ∤ N`.
theorem exists_frobValue
    (hunr : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ 𝔭 : Ideal ℤ̄, 𝔭.IsMaximal →
      𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ ∈ 𝔭.inertia GQ, χ σ = 1) :
    ∃ c : ℕ → ℂ, ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ 𝔭 : Ideal ℤ̄, 𝔭.IsMaximal →
      𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 → (χ σ : ℂ) = c p := by
  have : ∀ p : ℕ, ∃ z : ℂ, p.Prime → ¬p ∣ N → ∀ 𝔭 : Ideal ℤ̄, 𝔭.IsMaximal →
      𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 → (χ σ : ℂ) = z := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨𝔭₀, h₀, hu₀, σ₀, hσ₀⟩ := AlgebraicClosure.existsArithFrob p hp
      exact ⟨χ σ₀, fun _ hpN 𝔭 h𝔭 hu σ hσ => by
        rw [eq_of_isArithFrobAt hunr hp hpN h₀ h𝔭 hu₀ hu hσ₀ hσ]⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose c hc using this
  exact ⟨c, hc⟩

-- The elements of a nontrivial finite subgroup of `ℂˣ` sum to zero.
private theorem sum_range_eq_zero (hfin : (Set.range χ).Finite) (hχ : χ ≠ 1) :
    ∑ u ∈ hfin.toFinset, (u : ℂ) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ 1 := by
    by_contra h
    push Not at h
    exact hχ (MonoidHom.ext fun g => h g)
  set v := χ g
  have hmem : ∀ u, u ∈ hfin.toFinset ↔ u ∈ Set.range χ := fun u => Set.Finite.mem_toFinset hfin
  have hsum : ∑ u ∈ hfin.toFinset, ((v * u : ℂˣ) : ℂ) = ∑ u ∈ hfin.toFinset, (u : ℂ) := by
    refine Finset.sum_bij' (fun u _ => v * u) (fun u _ => v⁻¹ * u) (fun u hu => ?_)
      (fun u hu => ?_) (fun u _ => by simp) (fun u _ => by simp) (fun u _ => rfl)
    · obtain ⟨h, rfl⟩ := (hmem _).1 hu
      exact (hmem _).2 ⟨g * h, by simp [v]⟩
    · obtain ⟨h, rfl⟩ := (hmem _).1 hu
      exact (hmem _).2 ⟨g⁻¹ * h, by simp [v]⟩
  simp only [Units.val_mul, ← Finset.mul_sum] at hsum
  have hv : (v : ℂ) - 1 ≠ 0 := fun h => hg (Units.ext (by simpa [sub_eq_zero] using h))
  have : ((v : ℂ) - 1) * ∑ u ∈ hfin.toFinset, (u : ℂ) = 0 := by
    rw [sub_mul, hsum, one_mul, sub_self]
  exact (mul_eq_zero.1 this).resolve_left hv

/-- **Prime sums of a Galois character, from the Chebotarev density theorem.** Let `N ≥ 1` and let
`χ : Gal(ℚ̄/ℚ) → ℂˣ` be a nontrivial character with open kernel, with value `c(p)` at the arithmetic
Frobenius elements at every prime `p ∤ N` (for `χ` unramified at `p`, see `exists_frobValue`).
Assuming the Chebotarev density theorem (`ChebotarevDensity`), for every `δ > 0`,
$$\Bigl|\sum_{p \nmid N} c(p)\, p^{-x}\Bigr| \le \delta \sum_p p^{-x}$$
for all real `x > 1` close enough to `1`.

The bound is a consequence of Chebotarev density, not of a bound on Dirichlet `L`-functions: for
each value `u` of `χ`, the primes `p ∤ N` with `c(p) = u` have Dirichlet density `1/n`, where `n` is
the order of the image of `χ`, so `∑_{p ∤ N} c(p) p^{-x} / ∑_p p^{-x}` tends to
`(1/n) ∑_u u = 0`. Deligne–Serre use it in this form in their proof of Lemme 8.3; it replaces the
appeal to class field theory in their §8.7.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.3, p. 525, and §8.7, pp. 526–527; for the density theorem, J.-P. Serre,
*Linear representations of finite groups*, §8. -/
theorem norm_tsum_le_of_chebotarev (hCheb : ChebotarevDensity) [NeZero N]
    (hopen : IsOpen (χ.ker : Set GQ)) (hχ : χ ≠ 1) (c : ℕ → ℂ)
    (hc : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ 𝔭 : Ideal ℤ̄, 𝔭.IsMaximal →
      𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 → (χ σ : ℂ) = c p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝[>] (1 : ℝ), ‖∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N},
      c p * ((((p : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ)‖ ≤
        δ * ∑' p : {p : ℕ // p.Prime}, ((p : ℕ) : ℝ) ^ (-x) := by
  classical
  have hfin : (Set.range χ).Finite := by
    have := Subgroup.quotient_finite_of_isOpen χ.ker hopen
    have : Finite χ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange χ).toEquiv
    have : Finite (Set.range χ) := by rw [← MonoidHom.coe_range]; exact this
    exact Set.toFinite _
  set F := hfin.toFinset with hF
  have hmem : ∀ u, u ∈ F ↔ u ∈ Set.range χ := fun u => Set.Finite.mem_toFinset hfin
  set S : Finset ℕ := N.primeFactors
  set X : ℂˣ → Set ℕ := fun u => frobPrimes χ {u} S
  -- the densities
  have hcard : Nat.card χ.range = F.card := by
    rw [hF, ← Nat.card_eq_card_finite_toFinset hfin]; rfl
  have hdens : ∀ u ∈ F, Tendsto (primeRatio (X u)) (𝓝[>] 1) (𝓝 (1 / F.card)) := by
    intro u hu
    have h := hCheb χ hopen {u} (fun c hc g => by
      rw [Set.mem_singleton_iff] at hc ⊢; rw [hc, mul_inv_cancel_comm]) S
    have h1 : Nat.card (({u} : Set ℂˣ) ∩ Set.range χ : Set ℂˣ) = 1 := by
      rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 ((hmem u).1 hu))]
      exact Nat.card_unique
    rwa [h1, hcard, Nat.cast_one] at h
  -- membership in the fibres
  have hX : ∀ u : ℂˣ, ∀ p : ℕ, p.Prime → ¬p ∣ N → (p ∈ X u ↔ (u : ℂ) = c p) := by
    intro u p hp hpN
    constructor
    · rintro ⟨-, 𝔭, h𝔭, hu, σ, hσ, hσu⟩
      rw [Set.mem_singleton_iff] at hσu
      rw [← hσu, hc p hp hpN 𝔭 h𝔭 hu σ hσ]
    · intro h
      obtain ⟨𝔭, h𝔭, hu, σ, hσ⟩ := AlgebraicClosure.existsArithFrob p hp
      refine ⟨fun h' => hpN (Nat.dvd_of_mem_primeFactors h'), 𝔭, h𝔭, hu, σ, hσ, ?_⟩
      rw [Set.mem_singleton_iff]
      exact Units.ext ((hc p hp hpN 𝔭 h𝔭 hu σ hσ).trans h.symm)
  have hXN : ∀ u : ℂˣ, ∀ p : ℕ, p.Prime → p ∣ N → p ∉ X u := fun u p hp hpN h =>
    h.1 (Nat.mem_primeFactors.2 ⟨hp, hpN, NeZero.ne N⟩)
  have hcF : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ u ∈ F, (u : ℂ) = c p := by
    intro p hp hpN
    obtain ⟨𝔭, h𝔭, hu, σ, hσ⟩ := AlgebraicClosure.existsArithFrob p hp
    exact ⟨χ σ, (hmem _).2 ⟨σ, rfl⟩, hc p hp hpN 𝔭 h𝔭 hu σ hσ⟩
  -- the decomposition of the sum over the fibres
  set A : Set ℕ := {p | p.Prime ∧ ¬p ∣ N}
  set B : ℂˣ → Set ℕ := fun u => {p | p.Prime ∧ p ∈ X u}
  have hpt : ∀ (w : ℕ → ℂ) (n : ℕ), A.indicator (fun n => c n * w n) n =
      ∑ u ∈ F, (u : ℂ) * (B u).indicator w n := by
    intro w n
    by_cases hn : n ∈ A
    · obtain ⟨u₀, hu₀, hcu⟩ := hcF n hn.1 hn.2
      rw [Set.indicator_of_mem hn, Finset.sum_eq_single u₀]
      · rw [Set.indicator_of_mem (s := B u₀)
          (show n ∈ B u₀ from ⟨hn.1, (hX u₀ n hn.1 hn.2).2 hcu⟩), hcu]
      · intro u _ hne
        rw [Set.indicator_of_notMem, mul_zero]
        intro h
        exact hne (Units.ext (((hX u n hn.1 hn.2).1 h.2).trans hcu.symm))
      · intro h; exact absurd hu₀ h
    · rw [Set.indicator_of_notMem hn]
      refine (Finset.sum_eq_zero fun u _ => ?_).symm
      have hnB : n ∉ B u := fun h => by
        by_cases hpN : n ∣ N
        · exact hXN u n h.1 hpN h.2
        · exact hn ⟨h.1, hpN⟩
      rw [Set.indicator_of_notMem hnB, mul_zero]
  -- the ratio
  set T : ℝ → ℝ := fun x => ∑' p : {p : ℕ // p.Prime}, ((p : ℕ) : ℝ) ^ (-x)
  set g : ℝ → ℂ := fun x => ∑ u ∈ F, (u : ℂ) * (primeRatio (X u) x : ℂ)
  have hg : Tendsto g (𝓝[>] 1) (𝓝 0) := by
    have : Tendsto g (𝓝[>] 1) (𝓝 (∑ u ∈ F, (u : ℂ) * ((1 / F.card : ℝ) : ℂ))) :=
      tendsto_finsetSum _ fun u hu =>
        tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (hdens u hu))
    rwa [← Finset.sum_mul, hF, sum_range_eq_zero hfin hχ, zero_mul] at this
  have heq : ∀ x : ℝ, 1 < x → ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N},
      c p * ((((p : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ) = (T x : ℂ) * g x := by
    intro x hx
    set w : ℕ → ℂ := fun n => (((n : ℝ) ^ (-x) : ℝ) : ℂ)
    have hws : ∀ C : Set ℕ, Summable (C.indicator w) := fun C =>
      Summable.of_norm_bounded (Real.summable_nat_rpow.2 (by linarith : -x < -1)) fun n => by
        by_cases hn : n ∈ C
        · rw [Set.indicator_of_mem hn, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        · rw [Set.indicator_of_notMem hn, norm_zero]
          exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h1 : ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, c p * w p =
        ∑' n, A.indicator (fun n => c n * w n) n := tsum_subtype A (fun n => c n * w n)
    rw [show (fun p : {p : ℕ // p.Prime ∧ ¬p ∣ N} => c p * ((((p : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ)) =
      fun p : {p : ℕ // p.Prime ∧ ¬p ∣ N} => c p * w p from rfl, h1, tsum_congr (hpt w),
      Summable.tsum_finsetSum fun u _ => (hws (B u)).mul_left _]
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tsum_mul_left, ← tsum_subtype (B u) w, primeRatio]
    have hT : T x ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-x)) ?_)
      exact ((Real.summable_nat_rpow.2 (by linarith : -x < -1)).subtype _).le_tsum
        (⟨2, Nat.prime_two⟩ : {p : ℕ // p.Prime})
        (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hT' : (T x : ℂ) ≠ 0 := by exact_mod_cast hT
    calc (u : ℂ) * ∑' n : B u, w n = (u : ℂ) * (((∑' p : {p : ℕ // p.Prime ∧ p ∈ X u},
          ((p : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ) / (T x : ℂ)) * (T x : ℂ) := by
          rw [mul_assoc, div_mul_cancel₀ _ hT', Complex.ofReal_tsum]; rfl
      _ = _ := by rw [Complex.ofReal_div]; exact mul_comm _ _
  filter_upwards [(Metric.tendsto_nhds.1 hg) δ hδ, self_mem_nhdsWithin] with x hx hx1
  rw [heq x hx1, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _), mul_comm]
  rw [dist_zero_right] at hx
  exact mul_le_mul_of_nonneg_right hx.le
    (tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

end MetaMathlibExt.ChebotarevCharacterSums
