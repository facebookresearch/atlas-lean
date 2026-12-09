/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Strong

/-!
# Minimum attainment for uniformly convex functions

`UniformConvexOn.exists_isMinOn` gives a minimizer for a continuous uniformly convex function
on a nonempty closed subset of a real Banach space when its modulus is positive at every
positive distance. The proof derives a uniform midpoint gap and uses it to bound the function
below and show that a minimizing sequence is Cauchy.

The minimum-attainment argument is adapted from the formalization of
Srebro, Sridharan and Tewari, *On the Universality of Online Mirror Descent* (2011).
-/

open scoped Topology

/-- For each positive separation, the midpoint Jensen gap of `f` on `s` has a positive
lower bound uniform over pairs at least that far apart. -/
private def UniformMidpointGap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (f : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ s, ∀ y ∈ s, ε ≤ ‖x - y‖ →
      f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (f x + f y) / 2 - c

/-- A continuous, bounded-below function with a uniform midpoint gap attains its minimum on a
nonempty closed convex subset of a real Banach space. -/
private theorem UniformMidpointGap.exists_isMinOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set E} {f : E → ℝ} (hgap : UniformMidpointGap s f)
    (hconv : Convex ℝ s) (hclosed : IsClosed s) (hne : s.Nonempty)
    (hcont : ContinuousOn f s) (hb : BddBelow (f '' s)) :
    ∃ x ∈ s, IsMinOn f s x := by
  let a := sInf (f '' s)
  obtain ⟨values, _, hvalues, hmem⟩ := exists_seq_tendsto_sInf (hne.image f) hb
  have hchoices : ∀ n, ∃ x ∈ s, f x = values n := hmem
  choose x hxs hvalue using hchoices
  have hxval : Filter.Tendsto (fun n ↦ f (x n)) Filter.atTop (𝓝 a) := by
    simpa only [hvalue] using hvalues
  have hlower : ∀ y ∈ s, a ≤ f y := fun y hy ↦ csInf_le hb ⟨y, hy, rfl⟩
  have hcauchy : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨c, hc, hmid⟩ := hgap ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hxval.eventually_lt_const (lt_add_of_pos_right a hc))
    refine ⟨N, ?_⟩
    intro i hi j hj
    by_contra! hdist
    have hsep : ε ≤ ‖x i - x j‖ := by simpa only [dist_eq_norm] using hdist
    have hgapij := hmid (x i) (hxs i) (x j) (hxs j) hsep
    have hmidmem : (1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • x j ∈ s :=
      hconv (hxs i) (hxs j) (by positivity) (by positivity) (by norm_num)
    linarith [hlower _ hmidmem, hN i hi, hN j hj]
  obtain ⟨w, hwlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hw : w ∈ s := hclosed.mem_of_tendsto hwlim (Filter.Eventually.of_forall hxs)
  have hlim : Filter.Tendsto (fun n ↦ f (x n)) Filter.atTop (𝓝 (f w)) :=
    (hcont w hw).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hwlim, Filter.Eventually.of_forall hxs⟩)
  have heq : f w = a := tendsto_nhds_unique hlim hxval
  exact ⟨w, hw, fun y hy ↦ heq ▸ hlower y hy⟩

/-- A positive modulus at separation `ε` gives a uniform midpoint gap of `φ ε / 4`. -/
private theorem UniformConvexOn.uniformMidpointGap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {φ : ℝ → ℝ} {f : E → ℝ}
    (hf : UniformConvexOn s φ f) (hpos : ∀ r > 0, 0 < φ r) : UniformMidpointGap s f := by
  intro ε hε
  refine ⟨φ ε / 4, div_pos (hpos ε hε) (by norm_num), ?_⟩
  intro x hx y hy hxy
  set R := ‖x - y‖
  have hRpos : 0 < R := lt_of_lt_of_le hε hxy
  set δ := ε / (2 * R)
  have hδpos : 0 < δ := div_pos hε (by positivity)
  have hδle : δ ≤ 1 / 2 := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have ha₁ : 0 ≤ 1 / 2 + δ := by linarith
  have hb₁ : 0 ≤ 1 / 2 - δ := by linarith
  have hab₁ : (1 / 2 + δ) + (1 / 2 - δ) = 1 := by ring
  have hab₂ : (1 / 2 - δ) + (1 / 2 + δ) = 1 := by ring
  -- Shrink the segment about its midpoint until the endpoints are exactly ε apart.
  set x' := (1 / 2 + δ) • x + (1 / 2 - δ) • y
  set y' := (1 / 2 - δ) • x + (1 / 2 + δ) • y
  have hx' : x' ∈ s := hf.1 hx hy ha₁ hb₁ hab₁
  have hy' : y' ∈ s := hf.1 hx hy hb₁ ha₁ hab₂
  have hmid_eq : (1 / 2 : ℝ) • x' + (1 / 2 : ℝ) • y' = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
    dsimp [x', y']
    module
  have hdiff_eq : x' - y' = (ε / R) • (x - y) := by
    have h2δ : 2 * δ = ε / R := by
      dsimp [δ]
      field_simp
    dsimp [x', y']
    calc
      ((1 / 2 + δ) • x + (1 / 2 - δ) • y) - ((1 / 2 - δ) • x + (1 / 2 + δ) • y)
          = (2 * δ) • (x - y) := by module
      _ = (ε / R) • (x - y) := by rw [h2δ]
  have hnorm_eq : ‖x' - y'‖ = ε := by
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε hRpos)]
    change ε / R * R = ε
    field_simp
  have hmid := hf.2 hx' hy' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [hmid_eq, hnorm_eq] at hmid
  simp only [smul_eq_mul] at hmid
  have hfx' : f x' ≤ (1 / 2 + δ) * f x + (1 / 2 - δ) * f y -
      (1 / 2 + δ) * (1 / 2 - δ) * φ ‖x - y‖ := by
    simpa only [smul_eq_mul] using hf.2 hx hy ha₁ hb₁ hab₁
  have hfy' : f y' ≤ (1 / 2 - δ) * f x + (1 / 2 + δ) * f y -
      (1 / 2 - δ) * (1 / 2 + δ) * φ ‖x - y‖ := by
    simpa only [smul_eq_mul] using hf.2 hx hy hb₁ ha₁ hab₂
  have hφR : 0 < φ R := hpos R hRpos
  have hterm : 0 ≤ (1 / 2 + δ) * (1 / 2 - δ) * φ ‖x - y‖ :=
    mul_nonneg (mul_nonneg ha₁ hb₁) hφR.le
  have hterm' : 0 ≤ (1 / 2 - δ) * (1 / 2 + δ) * φ ‖x - y‖ :=
    mul_nonneg (mul_nonneg hb₁ ha₁) hφR.le
  linarith

/-- Continuity at a feasible point and a uniform midpoint gap give a global lower bound on a convex
feasible set. -/
private theorem UniformMidpointGap.bddBelow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} (hgap : UniformMidpointGap s f)
    (hconv : Convex ℝ s) (hne : s.Nonempty) (hcont : ContinuousOn f s) : BddBelow (f '' s) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont x₀ hx₀) 1 zero_lt_one
  -- Continuity bounds the function below near x₀.
  set δ' := δ / 2
  have hδ'pos : 0 < δ' := half_pos hδpos
  have hδ'lt : δ' < δ := half_lt_self hδpos
  obtain ⟨c, hcpos, hmid⟩ := hgap δ' hδ'pos
  refine ⟨min (f x₀ - 1) (f x₀ - (1 + c) ^ 2 / (4 * c)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  set R := ‖y - x₀‖
  by_cases hR : R ≤ δ'
  · have hdist : dist y x₀ < δ := by
      rw [dist_eq_norm]
      change R < δ
      linarith
    have hfy := hδ hy hdist
    rw [Real.dist_eq, abs_lt] at hfy
    exact (min_le_left _ _).trans (by linarith)
  · push Not at hR
    -- Subdivide the segment into steps of length at most δ', with two steps spanning at least δ'.
    set N : ℕ := Nat.ceil (R / δ')
    have hRdiv : 1 < R / δ' := (one_lt_div hδ'pos).mpr hR
    have hN_ge : R / δ' ≤ (N : ℝ) := Nat.le_ceil _
    have hN_pos_real : (0 : ℝ) < (N : ℝ) := by linarith
    have hN_pos : 0 < N := Nat.cast_pos.mp hN_pos_real
    have hN_lt : (N : ℝ) < R / δ' + 1 := Nat.ceil_lt_add_one (by linarith)
    have hstep_le : R / (N : ℝ) ≤ δ' := by
      rw [div_le_iff₀ hN_pos_real]
      have := (div_le_iff₀ hδ'pos).mp hN_ge
      linarith
    have h2step_ge : δ' ≤ 2 * R / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos_real]
      have h1 : (N : ℝ) * δ' < R + δ' := by
        have := mul_lt_mul_of_pos_right hN_lt hδ'pos
        rw [add_mul, one_mul, div_mul_cancel₀ _ hδ'pos.ne'] at this
        exact this
      linarith
    let x : ℕ → E := fun k ↦ (1 - (k : ℝ) / (N : ℝ)) • x₀ + ((k : ℝ) / (N : ℝ)) • y
    have hx_mem : ∀ k ≤ N, x k ∈ s := by
      intro k hk
      have hk_le : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos_real).mpr (Nat.cast_le.mpr hk)
      exact hconv hx₀ hy (by linarith) (by positivity) (by ring)
    have hx0 : x 0 = x₀ := by simp [x]
    have hxN : x N = y := by
      simp [x, div_self hN_pos_real.ne']
    have hΔ0 : -1 ≤ f (x 1) - f (x 0) := by
      have hsub : x 1 - x₀ = (1 / (N : ℝ)) • (y - x₀) := by
        dsimp [x]
        simp only [Nat.cast_one]
        module
      have hdist : dist (x 1) x₀ < δ := by
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        change 1 / (N : ℝ) * R < δ
        have : 1 / (N : ℝ) * R = R / (N : ℝ) := by ring
        rw [this]
        linarith
      have h1 := hδ (hx_mem 1 hN_pos) hdist
      rw [Real.dist_eq, abs_lt] at h1
      rw [hx0]
      linarith
    -- Each midpoint inequality bounds the second difference along the subdivision.
    have hΔstep : ∀ k, k + 2 ≤ N →
        f (x (k + 1)) - f (x k) + 2 * c ≤ f (x (k + 2)) - f (x (k + 1)) := by
      intro k hk
      have hmid_eq : (1 / 2 : ℝ) • x k + (1 / 2 : ℝ) • x (k + 2) = x (k + 1) := by
        dsimp [x]
        push_cast
        have h1 : (1 / 2 : ℝ) * (1 - (k : ℝ) / (N : ℝ)) +
            (1 / 2 : ℝ) * (1 - ((k : ℝ) + 2) / (N : ℝ)) = 1 - ((k : ℝ) + 1) / (N : ℝ) := by
          field_simp; ring
        have h2 : (1 / 2 : ℝ) * ((k : ℝ) / (N : ℝ)) +
            (1 / 2 : ℝ) * (((k : ℝ) + 2) / (N : ℝ)) = ((k : ℝ) + 1) / (N : ℝ) := by
          field_simp; ring
        calc
          (1 / 2 : ℝ) • ((1 - (k : ℝ) / (N : ℝ)) • x₀ + ((k : ℝ) / (N : ℝ)) • y) +
              (1 / 2 : ℝ) • ((1 - ((k : ℝ) + 2) / (N : ℝ)) • x₀ + (((k : ℝ) + 2) / (N : ℝ)) • y)
              = ((1 / 2 : ℝ) * (1 - (k : ℝ) / (N : ℝ)) +
                  (1 / 2 : ℝ) * (1 - ((k : ℝ) + 2) / (N : ℝ))) • x₀ +
                ((1 / 2 : ℝ) * ((k : ℝ) / (N : ℝ)) +
                  (1 / 2 : ℝ) * (((k : ℝ) + 2) / (N : ℝ))) • y := by module
          _ = (1 - ((k : ℝ) + 1) / (N : ℝ)) • x₀ + (((k : ℝ) + 1) / (N : ℝ)) • y := by rw [h1, h2]
      have hdiff_eq : x k - x (k + 2) = (-(2 / (N : ℝ))) • (y - x₀) := by
        dsimp [x]
        push_cast
        have h1 : (1 - (k : ℝ) / (N : ℝ)) - (1 - ((k : ℝ) + 2) / (N : ℝ)) = 2 / (N : ℝ) := by
          field_simp; ring
        have h2 : (k : ℝ) / (N : ℝ) - ((k : ℝ) + 2) / (N : ℝ) = -(2 / (N : ℝ)) := by
          field_simp; ring
        calc
          ((1 - (k : ℝ) / (N : ℝ)) • x₀ + ((k : ℝ) / (N : ℝ)) • y) -
              ((1 - ((k : ℝ) + 2) / (N : ℝ)) • x₀ + (((k : ℝ) + 2) / (N : ℝ)) • y)
              = ((1 - (k : ℝ) / (N : ℝ)) - (1 - ((k : ℝ) + 2) / (N : ℝ))) • x₀ +
                ((k : ℝ) / (N : ℝ) - ((k : ℝ) + 2) / (N : ℝ)) • y := by module
          _ = (2 / (N : ℝ)) • x₀ + (-(2 / (N : ℝ))) • y := by rw [h1, h2]
          _ = (-(2 / (N : ℝ))) • (y - x₀) := by module
      have hsep : δ' ≤ ‖x k - x (k + 2)‖ := by
        rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
        change δ' ≤ 2 / (N : ℝ) * R
        have : 2 / (N : ℝ) * R = 2 * R / (N : ℝ) := by ring
        rw [this]
        exact h2step_ge
      have hg := hmid (x k) (hx_mem k (by omega)) (x (k + 2)) (hx_mem (k + 2) hk) hsep
      rw [hmid_eq] at hg
      linarith
    have hΔ : ∀ k, k + 1 ≤ N → -1 + 2 * c * (k : ℝ) ≤ f (x (k + 1)) - f (x k) := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa using hΔ0
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hΔstep k hk
        push_cast
        linarith
    -- Summing the first differences gives a quadratic lower bound in the step count.
    have hsum : ∀ k ≤ N, -(k : ℝ) + c * (k : ℝ) * ((k : ℝ) - 1) ≤ f (x k) - f (x 0) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hΔ k hk
        push_cast
        nlinarith
    have hfinal := hsum N le_rfl
    rw [hxN, hx0] at hfinal
    have hquad : -((1 + c) ^ 2 / (4 * c)) ≤ -(N : ℝ) + c * (N : ℝ) * ((N : ℝ) - 1) := by
      have hsq : 0 ≤ (2 * c * (N : ℝ) - (1 + c)) ^ 2 / (4 * c) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : -(N : ℝ) + c * (N : ℝ) * ((N : ℝ) - 1) + (1 + c) ^ 2 / (4 * c) =
          (2 * c * (N : ℝ) - (1 + c)) ^ 2 / (4 * c) := by
        field_simp
        ring
      linarith
    exact (min_le_right _ _).trans (by linarith)

/-- A continuous uniformly convex function on a nonempty closed subset of a real Banach space
attains its minimum if the modulus is positive at every positive distance. -/
public theorem UniformConvexOn.exists_isMinOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set E} {φ : ℝ → ℝ} {f : E → ℝ} (hf : UniformConvexOn s φ f)
    (hpos : ∀ r > 0, 0 < φ r) (hclosed : IsClosed s) (hne : s.Nonempty)
    (hcont : ContinuousOn f s) : ∃ x ∈ s, IsMinOn f s x :=
  let hgap := hf.uniformMidpointGap hpos
  hgap.exists_isMinOn hf.1 hclosed hne hcont (hgap.bddBelow hf.1 hne hcont)
