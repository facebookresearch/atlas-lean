/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.MutSplit
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.RiemannConv
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Chain

/-!
# Windowed offset sums as Riemann sums

Draft. Windowed sums over grid offsets of `w ℓ a ℓ e^{q y_ℓ}` compare with Riemann sums
`∑ h G(h ℓ') e^{q h ℓ'}` over integer windows: from above for amplitudes at most `A⁺`, and from
below for amplitudes at least `A⁻` when the window fits in the grid.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Fin.NatCast

namespace WindowSum

variable {m : ℕ+}

/-- **Upper comparison.** -/
theorem le_riemann {K : ℕ} (hK : 1 < K) {G : ℝ → ℝ} (hG0 : ∀ y, 0 ≤ G y) {R q A : ℝ}
    (hA : 0 ≤ A) (a : Fin (m : ℕ) → ℝ)
    (haA : ∀ ℓ, |MutSplit.ycoord K m ℓ| ≤ R → a ℓ ≤ A) :
    ∑ ℓ, (if |MutSplit.ycoord K m ℓ| ≤ R then
        Slopes.wt K m G ℓ * a ℓ * Real.exp (q * MutSplit.ycoord K m ℓ) else 0) ≤
      A * ∑ ℓ' ∈ RiemannConv.window (spacing m * Real.log K) (R + 1),
        spacing m * Real.log K * (G (spacing m * Real.log K * ℓ') *
          Real.exp (q * (spacing m * Real.log K * ℓ'))) := by
  set h := spacing m * Real.log K
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hδ : 0 < spacing m := by unfold spacing; positivity
  have hh : 0 < h := mul_pos hδ hlogK
  set F : ℝ → ℝ := fun r => if |r * Real.log K| ≤ R then
    h * (G (r * Real.log K) * Real.exp (q * (r * Real.log K))) else 0
  have hF0 : ∀ r, 0 ≤ F r := fun r => by
    simp only [F]; split_ifs
    · exact mul_nonneg hh.le (mul_nonneg (hG0 _) (Real.exp_pos _).le)
    · exact le_rfl
  have hstep1 : ∑ ℓ, (if |MutSplit.ycoord K m ℓ| ≤ R then
      Slopes.wt K m G ℓ * a ℓ * Real.exp (q * MutSplit.ycoord K m ℓ) else 0) ≤
      A * ∑ ℓ, F (Grid.rep (trait m ℓ - trait m 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have h0 : trait m ℓ - trait m 0 = trait m ℓ := by
      simp [trait]
    rw [h0]
    simp only [F, MutSplit.ycoord, Slopes.wt, h]
    by_cases hR : |Grid.rep (trait m ℓ) * Real.log K| ≤ R
    · simp only [hR, ↓reduceIte]
      have := haA ℓ hR
      have hw : 0 ≤ spacing m * Real.log K * G (Grid.rep (trait m ℓ) * Real.log K) :=
        mul_nonneg (mul_nonneg hδ.le hlogK.le) (hG0 _)
      calc spacing m * Real.log K * G (Grid.rep (trait m ℓ) * Real.log K) * a ℓ *
            Real.exp (q * (Grid.rep (trait m ℓ) * Real.log K))
          ≤ spacing m * Real.log K * G (Grid.rep (trait m ℓ) * Real.log K) * A *
            Real.exp (q * (Grid.rep (trait m ℓ) * Real.log K)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hw) (Real.exp_pos _).le
        _ = _ := by ring
    · simp only [hR, ↓reduceIte, mul_zero, le_refl]
  obtain ⟨s, hs⟩ := Grid.exists_sum_eq m 0 F
  rw [hs] at hstep1
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ hA)
  -- Terms of `s` outside the window vanish; inside, they are window terms.
  have hle : ∑ ℓ' ∈ s, F (ℓ' * spacing m) ≤ ∑ ℓ' ∈ s.filter
      (fun ℓ' : ℤ => |(ℓ' : ℝ) * spacing m * Real.log K| ≤ R), F (ℓ' * spacing m) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun ℓ' _ => ?_
    split_ifs with h1
    · exact le_rfl
    · simp only [F]; rw [ite_eq_right_iff.2 (fun h2 => absurd (by simpa [mul_assoc] using h2) h1)]
  refine hle.trans ?_
  have hsub : s.filter (fun ℓ' : ℤ => |(ℓ' : ℝ) * spacing m * Real.log K| ≤ R) ⊆
      RiemannConv.window h (R + 1) := by
    intro ℓ' hℓ'
    have h1 := (Finset.mem_filter.1 hℓ').2
    rw [RiemannConv.mem_window hh]
    have : h * ℓ' = (ℓ' : ℝ) * spacing m * Real.log K := by simp only [h]; ring
    rw [this]
    constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hF0 _).trans ?_
  refine Finset.sum_le_sum fun ℓ' _ => ?_
  simp only [F]
  split_ifs
  · have : (ℓ' : ℝ) * spacing m * Real.log K = h * ℓ' := by simp only [h]; ring
    rw [show ((ℓ' : ℝ) * spacing m) * Real.log K = h * ℓ' by simp only [h]; ring]
  · exact mul_nonneg hh.le (mul_nonneg (hG0 _) (Real.exp_pos _).le)

theorem rep_coe_of_mem {x : ℝ} (hx : x ∈ Ico (-(1 / 2 : ℝ)) (1 / 2)) :
    Grid.rep (x : Trait) = x := by
  have h := Grid.coe_rep (x : Trait)
  have hm := Grid.rep_mem (x : Trait)
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := -(1 / 2 : ℝ)) (p := (1 : ℝ))] at h
  · exact h
  · constructor <;> norm_num at hm ⊢ <;> linarith [hm.1, hm.2]
  · constructor <;> norm_num at hx ⊢ <;> linarith [hx.1, hx.2]

/-- The grid offset of an integer. -/
def ofInt (m : ℕ+) (ℓ' : ℤ) : Fin (m : ℕ) := ((ℓ' % (m : ℤ)).toNat : Fin (m : ℕ))

theorem trait_ofInt (ℓ' : ℤ) : trait m (ofInt m ℓ') = ((ℓ' * spacing m : ℝ) : Trait) := by
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  have hmod := Int.emod_nonneg ℓ' hm.ne'
  have hlt := Int.emod_lt_of_pos ℓ' hm
  have hval : ((ofInt m ℓ' : Fin (m : ℕ)) : ℕ) = (ℓ' % (m : ℤ)).toNat := by
    unfold ofInt
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  unfold trait
  rw [hval]
  have hc : (((ℓ' % (m : ℤ)).toNat : ℕ) : ℝ) = (ℓ' : ℝ) - (ℓ' / (m : ℤ) : ℤ) * (m : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hmod, Int.emod_def]; push_cast; ring
  rw [hc]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [show ((ℓ' : ℝ) - (ℓ' / (m : ℤ) : ℤ) * (m : ℝ)) * spacing m =
    ℓ' * spacing m - ((ℓ' / (m : ℤ) : ℤ) : ℝ) by unfold spacing; field_simp]
  rw [AddCircle.coe_sub]
  have : (((ℓ' / (m : ℤ) : ℤ) : ℝ) : Trait) = 0 := by
    rw [← zsmul_one, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [this, sub_zero]

/-- **Lower comparison.** -/
theorem ge_riemann {K : ℕ} (hK : 1 < K) {G : ℝ → ℝ} (hG0 : ∀ y, 0 ≤ G y) {R q A : ℝ}
    (a : Fin (m : ℕ) → ℝ) (ha0 : ∀ ℓ, 0 ≤ a ℓ)
    (haA : ∀ ℓ, |MutSplit.ycoord K m ℓ| ≤ R → A ≤ a ℓ)
    (hfit : R < Real.log K / 2) :
    A * ∑ ℓ' ∈ RiemannConv.window (spacing m * Real.log K) R,
        spacing m * Real.log K * (G (spacing m * Real.log K * ℓ') *
          Real.exp (q * (spacing m * Real.log K * ℓ'))) ≤
      ∑ ℓ, (if |MutSplit.ycoord K m ℓ| ≤ R then
        Slopes.wt K m G ℓ * a ℓ * Real.exp (q * MutSplit.ycoord K m ℓ) else 0) := by
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hδ : 0 < spacing m := by unfold spacing; positivity
  have hh : 0 < spacing m * Real.log K := mul_pos hδ hlogK
  have hrep : ∀ ℓ' ∈ RiemannConv.window (spacing m * Real.log K) R,
      Grid.rep (trait m (ofInt m ℓ')) = ℓ' * spacing m := fun ℓ' hℓ' => by
    rw [trait_ofInt]
    obtain ⟨h1, h2⟩ := (RiemannConv.mem_window hh).1 hℓ'
    refine rep_coe_of_mem ⟨?_, ?_⟩
    · have : -R / Real.log K ≤ ℓ' * spacing m := by
        rw [div_le_iff₀ hlogK]; linarith [mul_comm (ℓ' : ℝ) (spacing m)]
      have : -(1 / 2 : ℝ) < -R / Real.log K := by
        rw [lt_div_iff₀ hlogK]; linarith
      linarith
    · have : ℓ' * spacing m < R / Real.log K := by
        rw [lt_div_iff₀ hlogK]; nlinarith [mul_comm (ℓ' : ℝ) (spacing m)]
      have : R / Real.log K < 1 / 2 := by
        rw [div_lt_iff₀ hlogK]; linarith
      linarith
  have hinj : Set.InjOn (ofInt m) (RiemannConv.window (spacing m * Real.log K) R) := by
    intro ℓ₁ h1 ℓ₂ h2 he
    have := (hrep ℓ₁ h1).symm.trans ((congrArg (fun ℓ => Grid.rep (trait m ℓ)) he).trans
      (hrep ℓ₂ h2))
    exact_mod_cast mul_right_cancel₀ hδ.ne' this
  have hnn : ∀ ℓ, 0 ≤ (if |MutSplit.ycoord K m ℓ| ≤ R then
      Slopes.wt K m G ℓ * a ℓ * Real.exp (q * MutSplit.ycoord K m ℓ) else 0) := fun ℓ => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (Slopes.wt_nonneg hK.le hG0 ℓ) (ha0 ℓ)) (Real.exp_pos _).le
    · exact le_rfl
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ((RiemannConv.window (spacing m * Real.log K) R).image (ofInt m)))
    fun ℓ _ _ => hnn ℓ)
  rw [Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ' hℓ' => ?_
  have hy : MutSplit.ycoord K m (ofInt m ℓ') = spacing m * Real.log K * ℓ' := by
    unfold MutSplit.ycoord; rw [hrep ℓ' hℓ']; ring
  obtain ⟨h1, h2⟩ := (RiemannConv.mem_window hh).1 hℓ'
  have hin : |MutSplit.ycoord K m (ofInt m ℓ')| ≤ R := by
    rw [hy, abs_le]; constructor <;> linarith
  simp only [hin, ↓reduceIte]
  have hw : Slopes.wt K m G (ofInt m ℓ') = spacing m * Real.log K *
      G (spacing m * Real.log K * ℓ') := by
    unfold Slopes.wt; rw [show Grid.rep (trait m (ofInt m ℓ')) * Real.log K =
      spacing m * Real.log K * ℓ' by rw [hrep ℓ' hℓ']; ring]
  rw [hw, hy]
  have := haA (ofInt m ℓ') hin
  have hpos : 0 ≤ spacing m * Real.log K * G (spacing m * Real.log K * ℓ') *
      Real.exp (q * (spacing m * Real.log K * ℓ')) :=
    mul_nonneg (mul_nonneg hh.le (hG0 _)) (Real.exp_pos _).le
  nlinarith

end WindowSum

end WantedExt.Biology.HamiltonJacobiLimitWanted
