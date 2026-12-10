/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import MathlibExt.GroupTheory.PolynomialGrowth.Harmonic

/-!
# The random walk operator on `ℓ²` of a finitely generated group

test
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Group Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {G ι : Type*} [Group G]

/-- The space `ℓ²(G)` of square-summable real functions on `G`. -/
abbrev L2 (G : Type*) := lp (fun _ : G => ℝ) 2

private theorem two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

theorem memℓp_comp_mul_right (f : L2 G) (g : G) : Memℓp (fun y => f (y * g)) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  exact (Equiv.mulRight g).summable_iff.mpr ((lp.memℓp f).summable two_toReal_pos)

/-- Right translation `(R_g f)(y) = f (y * g)` as a linear isometry of `ℓ²(G)`. -/
noncomputable def rightTranslate (g : G) : L2 G →ₗᵢ[ℝ] L2 G where
  toFun f := ⟨fun y => f (y * g), memℓp_comp_mul_right f g⟩
  map_add' f f' := rfl
  map_smul' c f := rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
    congr 1
    exact (Equiv.mulRight g).tsum_eq (fun y => ‖f y‖ ^ (2 : ℝ≥0∞).toReal)

@[simp]
theorem rightTranslate_apply (g : G) (f : L2 G) (y : G) : rightTranslate g f y = f (y * g) :=
  rfl

theorem rightTranslate_mul (g h : G) (f : L2 G) :
    rightTranslate (g * h) f = rightTranslate g (rightTranslate h f) := by
  ext y
  simp [mul_assoc]

@[simp]
theorem rightTranslate_one (f : L2 G) : rightTranslate 1 f = f := by
  ext y
  simp

theorem inner_eq_tsum_mul (u v : L2 G) : ⟪u, v⟫ = ∑' y, u y * v y := by
  rw [lp.inner_eq_tsum]
  congr 1
  funext y
  simp [mul_comm]

theorem inner_rightTranslate_left (g : G) (u v : L2 G) :
    ⟪rightTranslate g u, v⟫ = ⟪u, rightTranslate g⁻¹ v⟫ := by
  rw [inner_eq_tsum_mul, inner_eq_tsum_mul]
  rw [← (Equiv.mulRight g).tsum_eq (fun z => u z * rightTranslate g⁻¹ v z)]
  congr 1
  funext y
  simp


section Avg

variable [Fintype ι] (P : Generators G ι)

/-- The averaging operator of the simple random walk on `ℓ²(G)`:
`(M u)(x) = (1 / k) ∑ₛ u (x * s)`, the sum over the `k = 2 |ι|` signed letters `s` of `P`. -/
noncomputable def avgOp : L2 G →L[ℝ] L2 G :=
  (Fintype.card (ι × Bool) : ℝ)⁻¹ •
    ∑ s : ι × Bool, (rightTranslate (letter P s)).toContinuousLinearMap

theorem avgOp_apply' (u : L2 G) :
    avgOp P u =
      (Fintype.card (ι × Bool) : ℝ)⁻¹ • ∑ s : ι × Bool, rightTranslate (letter P s) u := by
  simp [avgOp]

theorem avgOp_apply (u : L2 G) (x : G) :
    avgOp P u x = (Fintype.card (ι × Bool) : ℝ)⁻¹ * ∑ s : ι × Bool, u (x * letter P s) := by
  rw [avgOp_apply', lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply, smul_eq_mul]
  rfl

theorem norm_avgOp_apply_le (u : L2 G) : ‖avgOp P u‖ ≤ ‖u‖ := by
  rw [avgOp_apply', norm_smul]
  have h : ‖∑ s : ι × Bool, rightTranslate (letter P s) u‖ ≤ Fintype.card (ι × Bool) * ‖u‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp
  rcases Nat.eq_zero_or_pos (Fintype.card (ι × Bool)) with hk | hk
  · simp [hk]
  · have hk' : (0 : ℝ) < Fintype.card (ι × Bool) := by exact_mod_cast hk
    rw [norm_inv, Real.norm_natCast]
    calc (Fintype.card (ι × Bool) : ℝ)⁻¹ * ‖∑ s : ι × Bool, rightTranslate (letter P s) u‖
        ≤ (Fintype.card (ι × Bool) : ℝ)⁻¹ * (Fintype.card (ι × Bool) * ‖u‖) := by gcongr
      _ = ‖u‖ := by field_simp

/-- The involution `(i, b) ↦ (i, !b)` of the signed letters. -/
def letterInvEquiv : ι × Bool ≃ ι × Bool where
  toFun s := (s.1, !s.2)
  invFun s := (s.1, !s.2)
  left_inv s := by simp
  right_inv s := by simp

theorem inner_avgOp_left (u v : L2 G) : ⟪avgOp P u, v⟫ = ⟪u, avgOp P v⟫ := by
  rw [avgOp_apply', avgOp_apply', real_inner_smul_left, real_inner_smul_right, sum_inner,
    inner_sum]
  congr 1
  refine Fintype.sum_equiv letterInvEquiv _ _ fun s => ?_
  obtain ⟨i, b⟩ := s
  rw [inner_rightTranslate_left, letter_inv]
  rfl


/-- Maximum principle: a function that equals its average over the signed letters at every point
and attains its maximum is constant. -/
theorem eq_of_forall_le_of_eq_avg (hk : 0 < Fintype.card (ι × Bool)) {v : G → ℝ}
    (hv : ∀ x, v x = (Fintype.card (ι × Bool) : ℝ)⁻¹ * ∑ s : ι × Bool, v (x * letter P s))
    {x₁ : G} (hmax : ∀ y, v y ≤ v x₁) (y : G) : v y = v x₁ := by
  have hk' : (0 : ℝ) < Fintype.card (ι × Bool) := by exact_mod_cast hk
  have step : ∀ z, v z = v x₁ → ∀ s, v (z * letter P s) = v x₁ := by
    intro z hz s
    have hsum : ∑ t : ι × Bool, (v z - v (z * letter P t)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have := hv z
      field_simp at this
      linarith
    have hnn : ∀ t ∈ Finset.univ, 0 ≤ v z - v (z * letter P t) := fun t _ => by
      rw [hz]; linarith [hmax (z * letter P t)]
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum s (Finset.mem_univ s)
    linarith
  have hword : ∀ l : List (ι × Bool), ∀ z, v z = v x₁ → v (z * P.wordProd l) = v x₁ := by
    intro l
    induction l with
    | nil => intro z hz; simpa [Generators.wordProd_nil] using hz
    | cons s l ih =>
      intro z hz
      obtain ⟨i, b⟩ := s
      rw [Generators.wordProd_cons, ← mul_assoc]
      exact ih _ (step z hz (i, b))
  obtain ⟨l, -, hl⟩ := P.exists_isGeodesic (x₁⁻¹ * y)
  have := hword l x₁ rfl
  rwa [hl, mul_inv_cancel_left] at this

/-- On an infinite group, the only square-summable function fixed by the averaging operator is
zero. -/
theorem eq_zero_of_avgOp_eq [Infinite G] {w : L2 G} (hw : avgOp P w = w) : w = 0 := by
  by_contra hne
  have hk : 0 < Fintype.card (ι × Bool) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (ι × Bool)) with hk | hk
    · exfalso
      apply hne
      rw [← hw]
      ext x
      simp [avgOp_apply, hk]
    · exact hk
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, w x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (lp.ext (funext h))
  have hpos : 0 < |w x₀| := abs_pos.mpr hx₀
  -- the set where `|w|` is at least `|w x₀|` is finite
  have hfin : {x | |w x₀| ≤ |w x|}.Finite := by
    have hsum : Summable fun x => ‖w x‖ ^ (2 : ℝ≥0∞).toReal :=
      (lp.memℓp w).summable two_toReal_pos
    have ht := hsum.tendsto_cofinite_zero
    have hev := ht.eventually (gt_mem_nhds (pow_pos hpos 2))
    refine (Filter.eventually_cofinite.mp hev).subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hx ⊢
    have : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast, Real.norm_eq_abs]
    exact pow_le_pow_left₀ hpos.le hx 2
  obtain ⟨x₁, hx₁S, hx₁⟩ := Set.exists_max_image _ (fun x => |w x|) hfin ⟨x₀, show |w x₀| ≤ |w x₀| from le_rfl⟩
  have hmax : ∀ y, |w y| ≤ |w x₁| := by
    intro y
    by_cases hy : |w x₀| ≤ |w y|
    · exact hx₁ y hy
    · exact (lt_of_not_ge hy).le.trans hx₁S
  have hwx : ∀ x, w x = (Fintype.card (ι × Bool) : ℝ)⁻¹ * ∑ s : ι × Bool, w (x * letter P s) := by
    intro x
    conv_lhs => rw [← hw]
    exact avgOp_apply P w x
  have hconst : ∀ y, |w y| = |w x₁| := by
    intro y
    rcases le_total 0 (w x₁) with h0 | h0
    · have := eq_of_forall_le_of_eq_avg P hk hwx (x₁ := x₁)
        (fun y => (le_abs_self _).trans ((hmax y).trans (abs_of_nonneg h0).le)) y
      rw [this]
    · have := eq_of_forall_le_of_eq_avg P hk (v := fun x => -w x)
        (fun x => by rw [hwx x]; simp [Finset.sum_neg_distrib]) (x₁ := x₁)
        (fun y => (neg_le_abs _).trans ((hmax y).trans (abs_of_nonpos h0).le)) y
      simp only [neg_inj] at this
      rw [this]
  apply Set.infinite_univ (α := G)
  refine hfin.subset fun y _ => ?_
  simp only [Set.mem_ofPred_eq, hconst y]
  exact hx₁S

end Avg

end MathlibExt.GroupTheory.PolynomialGrowth
