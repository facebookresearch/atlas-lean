/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Corner

/-!
# Large batteries exist

Roch–Sly's Proposition 3: batteries of size comparable to the blow-up distance exist. The proof
here follows the outline of the source's Section 5. The blow-up distance is at most a constant
times the number of red vertices plus the number of overlap pairs (the counterpart of the source's
Claim 5.4, which counts overlap edges). When the red vertices dominate, most of them are good and
Case I (the source's many-R case, §5.5) gives a battery; otherwise Case II (the source's
large-overlap case, §5.6) gives one from the overlap pairs; with neither, the trees have the same
splits.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

/- A depth `C` at which full vertices are rare. -/
theorem exists_depth (ℓ A : ℕ) (hℓ : 2 ≤ ℓ) :
    ∃ C, ℓ ≤ C ∧ 2 * A * C ≤ (2 ^ ℓ - 1) ^ (C / ℓ - 1) - 1 := by
  set m := 4 * A * ℓ + 4
  refine ⟨ℓ * (2 * m + 1), by nlinarith, ?_⟩
  have hdiv : ℓ * (2 * m + 1) / ℓ = 2 * m + 1 := by
    rw [Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv, Nat.add_sub_cancel]
  have h2 : 2 ≤ 2 ^ ℓ - 1 := by
    have : 2 ^ 2 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
    omega
  have h3 : 2 ^ (2 * m) ≤ (2 ^ ℓ - 1) ^ (2 * m) := Nat.pow_le_pow_left h2 _
  have h4 : m < 2 ^ m := Nat.lt_two_pow_self
  have h5 : m * m < 2 ^ (2 * m) := by
    rw [pow_mul', sq]; exact Nat.mul_lt_mul'' h4 h4
  have h6 : 2 * A * (ℓ * (2 * m + 1)) + 1 ≤ m * m := by
    have e : 2 * A * (ℓ * (2 * m + 1)) = 4 * A * ℓ * m + 2 * A * ℓ := by ring
    rw [e]
    have hm : m = 4 * (A * ℓ) + 4 := by simp only [m]; ring
    have k : 2 * A * ℓ + 1 ≤ 4 * m := by
      have : 2 * A * ℓ = 2 * (A * ℓ) := by ring
      omega
    have : m * m = 4 * A * ℓ * m + 4 * m := by
      calc m * m = (4 * (A * ℓ) + 4) * m := by rw [← hm]
        _ = 4 * A * ℓ * m + 4 * m := by ring
    omega
  omega

/-- **Large batteries exist.** For `0 < Δ < f ≤ g`, `BatteriesExist f g Δ` holds: Roch–Sly,
Proposition 3, for the batteries of this formalization. The proof follows the outline of the
source's Section 5: the colouring, the blow-up bound of Claim 5.4, the split into the many-R and
large-overlap cases, and sparsification. Derived here are the explicit constant in the blow-up
bound, the counting of overlap pairs and the proof that the kept edges embed; the route to each
panel in the many-R case; the pull-back of cut points in sparsification; the forest count of full
vertices, the bound on realizing edges per pair, the cyclic pairing and the clean witnesses in the
large-overlap case; and the case with no red vertex and no overlap pair.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (Proposition 3)][roch2017phase]. -/
theorem batteriesExist_of_pos {f g Δ : ℝ} (hΔ : 0 < Δ) (hf : Δ < f) (hfg : f ≤ g) :
    BatteriesExist f g Δ := by
  classical
  have hf0 : 0 < f := hΔ.trans hf
  have hg0 : 0 < g := hf0.trans_le hfg
  refine ⟨4, fun ℓ hℓ => ?_⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, (g + 2 * ℓ * g) / f < K₀ + 1 :=
    ⟨⌈(g + 2 * ℓ * g) / f⌉₊, by have := Nat.le_ceil ((g + 2 * ℓ * g) / f); linarith⟩
  obtain ⟨L₀, hL₀'⟩ : ∃ L₀ : ℕ, g * (2 * ℓ + 1) < f * (L₀ + 1) := by
    refine ⟨⌈g * (2 * ℓ + 1) / f⌉₊, ?_⟩
    have h1 := Nat.le_ceil (g * (2 * ℓ + 1) / f)
    have h2 : f * (g * (2 * ℓ + 1) / f) = g * (2 * ℓ + 1) := by field_simp
    nlinarith
  obtain ⟨C, hC, hCF⟩ := exists_depth ℓ ((1 + 2 * L₀) * (1 + 2 ^ (ℓ + 1))) (by omega)
  obtain ⟨Γ, hΓ1, hΓ2⟩ : ∃ Γ : ℕ, 2 * (K₀ + 3 * ℓ + 3) < Γ ∧
      g * (4 * C + 16 * ℓ + 10) < f * Γ := by
    refine ⟨2 * (K₀ + 3 * ℓ + 3) + 1 + ⌈g * (4 * C + 16 * ℓ + 10) / f⌉₊, by omega, ?_⟩
    have h1 := Nat.le_ceil (g * (4 * C + 16 * ℓ + 10) / f)
    have h2 : f * (g * (4 * C + 16 * ℓ + 10) / f) = g * (4 * C + 16 * ℓ + 10) := by field_simp
    push_cast
    nlinarith
  refine ⟨Γ, fun γt _ _ => ?_⟩
  obtain ⟨D, hD1, hD2, hD3⟩ : ∃ D : ℕ, 2 * γt + 4 * ℓ + 6 ≤ D ∧
      g * ℓ < f * (D - γt - 2 : ℕ) ∧ f * (2 * (γt + 2) : ℕ) + 4 * ℓ * g < f * D := by
    set E := ⌈5 * ℓ * g / f⌉₊ + 1
    have hE : 5 * ℓ * g < f * E := by
      have h1 := Nat.le_ceil (5 * ℓ * g / f)
      have h2 : f * (5 * ℓ * g / f) = 5 * ℓ * g := by field_simp
      simp only [E]; push_cast; nlinarith
    have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    refine ⟨2 * γt + 4 * ℓ + 6 + E, by omega, ?_, ?_⟩
    · have : (2 * γt + 4 * ℓ + 6 + E - γt - 2 : ℕ) = γt + 4 * ℓ + 4 + E := by omega
      rw [this]; push_cast
      have : 0 ≤ f * (γt + 4 * ℓ + 4 : ℝ) := by positivity
      nlinarith
    · push_cast
      have : 0 ≤ f * (2 + 4 * ℓ : ℝ) := by positivity
      nlinarith
  set K := 2 ^ (2 * ℓ + 1) + 2 * (ℓ + 3) + 2
  set C₁ := 4 * ((D + 2) * 2 ^ (D + 2)) * (K₀ + 3 * ℓ + 3 + 1)
  set C₂ := 2 * (4 * ((D + 2) * 2 ^ (D + 2)) *
    (3 * L₀ * ((C + 5 * ℓ + 3 + 2) * 2 ^ (C + 5 * ℓ + 3 + 2))))
  set Den : ℕ := (18 * K + 2) * C₂ + 2 * (6 * K + 1) * C₁ + 1
  have hDen : (0 : ℝ) < Den := by positivity
  refine ⟨1 / Den, by positivity, ?_⟩
  intro n _ T₀ hT₀ T₁ hT₁ hne
  -- the matching predicate
  let M : Finset (Fin n) → Prop := fun S => ∀ y ∈ S, ∀ z ∈ S,
    edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z)
  have hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z) := fun _ h => h
  have hMM' : ∀ S : Finset (Fin n), (∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z)) → M S :=
    fun _ h => h
  have hL₀ := hT₀.1.2
  have hL₁ := hT₁.1.2
  have hnd₀ := hT₀.1.1
  have hnd₁ := hT₁.1.1
  have hfg₀ : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w ∧ w ≤ g := fun w hw =>
    ⟨(hT₀.2 w hw).1, (hT₀.2 w hw).2.1⟩
  have hfg₁ : ∀ w ∈ utreeEdgeLengths T₁, f ≤ w ∧ w ≤ g := fun w hw =>
    ⟨(hT₁.2 w hw).1, (hT₁.2 w hw).2.1⟩
  have hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w := fun w hw => hf0.trans_le (hfg₀ w hw).1
  have hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w := fun w hw => hf0.trans_le (hfg₁ w hw).1
  have hΔ₀ : ∀ w ∈ utreeEdgeLengths T₀, ∃ m : ℕ, w = m * Δ := fun w hw => (hT₀.2 w hw).2.2
  have hΔ₁ : ∀ w ∈ utreeEdgeLengths T₁, ∃ m : ℕ, w = m * Δ := fun w hw => (hT₁.2 w hw).2.2
  have hE : (uaddrs T₁).length ≤ (uaddrs T₀).length := by
    have e₀ := length_uEdgesG hnd₀
    have e₁ := length_uEdgesG hnd₁
    rw [uEdgesG_eq_map, List.length_map] at e₀ e₁
    rw [e₀, e₁, labels_length_eq hT₀.1, labels_length_eq hT₁.1]
  have hblow := blowupDist_le_red ℓ M hL₀ hL₁ hnd₀ hpos₀ hpos₁ (by omega) hMM hE
  have hbad := card_bad_le ℓ M hL₀ hnd₀ hpos₀ hpos₁ hL₁ (by omega) hMM
  have hsplit := Finset.card_filter_add_card_filter_not (s := RedSet ℓ M T₀)
    (fun u => GoodRed ℓ M T₀ T₁ u)
  set R := (RedSet ℓ M T₀).card
  set O := (Opairs ℓ M T₀ T₁).card
  set GR := ((RedSet ℓ M T₀).filter fun u => GoodRed ℓ M T₀ T₁ u).card
  -- a battery of size `I` with `blowupDist ≤ X * I` and `X ≤ Den` suffices
  have finish : ∀ (I X : ℕ), Nonempty (Battery T₀ T₁ ℓ 5 Γ γt Δ I) → X ≤ Den →
      blowupDist T₀ T₁ ≤ X * I →
      ∃ (I : ℕ) (_ : Battery T₀ T₁ ℓ 5 Γ γt Δ I), 1 / (Den : ℝ) * blowupDist T₀ T₁ ≤ I := by
    intro I X ⟨B⟩ hX hb
    refine ⟨I, B, ?_⟩
    have h1 : (blowupDist T₀ T₁ : ℝ) ≤ Den * I := by
      have : blowupDist T₀ T₁ ≤ Den * I := hb.trans (Nat.mul_le_mul_right _ hX)
      exact_mod_cast this
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDen]
    linarith
  by_cases hcase : R ≤ 4 * O
  · -- Case II
    rcases Nat.eq_zero_or_pos O with hO | hO
    · exact absurd (splitSet_eq_of_noRed ℓ M (by omega) hT₀.1 hT₁.1 hpos₀ hpos₁ hMM
        (by omega)) hne
    obtain ⟨I, hB, hI⟩ := caseTwo_battery ℓ M hL₀ hL₁ hpos₀ hpos₁ hnd₀ hnd₁ hMM hf0 hfg₀ hfg₁
      hΔ hΔ₀ hΔ₁ hℓ hL₀' hC hCF hΓ2 hD1 hD2 hD3
    refine finish I ((18 * K + 2) * C₂) hB (by simp only [Den]; omega) ?_
    have h1 : blowupDist T₀ T₁ ≤ (18 * K + 2) * O := by
      have : 2 * (K * (1 + 2 * R)) + 2 * O ≤ (18 * K + 2) * O := by
        have e1 : 2 * (K * (1 + 2 * R)) = 2 * K + 4 * (K * R) := by ring
        have e2 : (18 * K + 2) * O = 18 * (K * O) + 2 * O := by ring
        have k1 : K * R ≤ K * (4 * O) := Nat.mul_le_mul_left _ hcase
        have k2 : K ≤ K * O := Nat.le_mul_of_pos_right _ hO
        have e3 : K * (4 * O) = 4 * (K * O) := by ring
        omega
      exact hblow.trans this
    calc blowupDist T₀ T₁ ≤ (18 * K + 2) * O := h1
      _ ≤ (18 * K + 2) * (C₂ * I) := Nat.mul_le_mul_left _ (by
          have : C₂ * I = 2 * (4 * ((D + 2) * 2 ^ (D + 2)) *
            (3 * L₀ * ((C + 5 * ℓ + 3 + 2) * 2 ^ (C + 5 * ℓ + 3 + 2))) * I) := by
            simp only [C₂]; ring
          rw [this]; exact hI)
      _ = (18 * K + 2) * C₂ * I := by ring
  · -- Case I
    push Not at hcase
    obtain ⟨I, hB, hI⟩ := caseOne_battery ℓ M hL₀ hL₁ hpos₀ hpos₁ hnd₀ hnd₁ hMM hMM' hf0 hfg₀
      hfg₁ hΔ hΔ₀ hΔ₁ hℓ hK₀ hΓ1 hD1 hD2 hD3
    refine finish I (2 * (6 * K + 1) * C₁) hB (by simp only [Den]; omega) ?_
    have hR2 : R ≤ 2 * GR := by omega
    have hR1 : 1 ≤ R := by omega
    have h1 : blowupDist T₀ T₁ ≤ (6 * K + 1) * R := by
      have : 2 * (K * (1 + 2 * R)) + 2 * O ≤ (6 * K + 1) * R := by
        have e1 : 2 * (K * (1 + 2 * R)) = 2 * K + 4 * (K * R) := by ring
        have e2 : (6 * K + 1) * R = 6 * (K * R) + R := by ring
        have k2 : K ≤ K * R := Nat.le_mul_of_pos_right _ hR1
        omega
      exact hblow.trans this
    calc blowupDist T₀ T₁ ≤ (6 * K + 1) * R := h1
      _ ≤ (6 * K + 1) * (2 * GR) := Nat.mul_le_mul_left _ hR2
      _ ≤ (6 * K + 1) * (2 * (C₁ * I)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hI)
      _ = 2 * (6 * K + 1) * C₁ * I := by ring

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
