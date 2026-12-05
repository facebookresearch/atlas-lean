/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ExponentialGrowth
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Renkin–Crone extraction with plasma protein binding

A solute passes once through a capillary of length `L` with plasma flow `F` and
permeability–surface area product `PS`, bound in plasma to a protein at concentration `A` with
`n` binding sites of dissociation constant `KD` per molecule (`CapillaryTransit`). Binding is in
rapid equilibrium, and the protein is in excess over the solute, so the unoccupied sites are taken
to be all `n A` sites; the free fraction is then `f = (KD / n) / (A + KD / n)`
(`freeFraction`). In plug flow only free solute crosses the wall, so the total concentration
solves `F C' = -(PS / L) f C` along the capillary. Its unique solution is an exponential path
(`ExponentialGrowth.expGrowthPath`), and the single-pass extraction fraction
`E = 1 - C_out / C_in` (`CapillaryTransit.extraction`) is `1 - exp (-(f PS / F))`, the
Renkin–Crone equation when `A = 0`. When `PS > 0`, `E` measured at two protein
concentrations determines `PS / F` and `KD / n`. In the brain uptake index method,
`brainUptakeIndex` gives the extraction of a test solute relative to that of a reference injected
with it.

`renkin_crone_extraction` collects the results. With the exact equilibrium, in which `b` of the
`n A` sites are occupied, the free fraction is `freeFraction` of the unoccupied protein
concentration `A - b / n` (`free_div_total_eq_freeFraction`).

## References

* W. M. Pardridge, "A historical review of brain drug delivery", Pharmaceutics 14 (2022) 1283,
  Sections 11.2 and 11.4.1.
-/

@[expose] public section

open Real Set Filter Topology

namespace Domains.Biology.Biophysics.BloodBrainBarrier

open MathlibExt.Analysis.ODE.ExponentialGrowth (expGrowthPath expGrowthPath_hasDerivAt
  expGrowthPath_zero)

universe u

/-- **Free fraction under plasma protein binding.** For a protein at concentration `A` with `n`
binding sites of dissociation constant `KD` per molecule,
`freeFraction n KD A = (KD / n) / (A + KD / n)`, with Lean's division (`x / 0 = 0`).

Source: W. M. Pardridge, Pharmaceutics 14 (2022) 1283, Equation (4). -/
noncomputable def freeFraction (n : ℕ) (KD A : ℝ) : ℝ :=
  KD / n / (A + KD / n)

/-- **Single-pass capillary transit with plasma protein binding.** A solute passes once through a
capillary of length `L` with plasma flow `F` and permeability–surface area product `PS`, bound in
plasma to a protein at concentration `A` with `n` binding sites of dissociation constant `KD` per
molecule. A transit is a pair of concentration profiles along the capillary, the free solute
`free x` and the protein-bound solute `bound x` at position `x`, such that:

* binding is in rapid equilibrium with the protein in excess over the solute, so that the
  unoccupied sites are taken to be all `n A` sites: `KD · bound x = n A · free x` for
  `x ∈ [0, L]`;
* in plug flow only free solute crosses the capillary wall, with no back-flux during the single
  pass: the total concentration `free + bound` is continuous on `[0, L]` and has derivative
  `-(PS / L) · free x / F` at every `x ∈ (0, L)`, which for `F ≠ 0` is the mass balance
  `F (free + bound)' = -(PS / L) · free`.

Source: W. M. Pardridge, Pharmaceutics 14 (2022) 1283, Section 11.2 and Equation (4), for the
binding parameters, the free fraction available for transport and the unoccupied protein
concentration approximated by the total one; the source does not write out the plug-flow mass
balance. -/
structure CapillaryTransit (F PS L : ℝ) (n : ℕ) (KD A : ℝ) where
  /-- The free solute concentration at each position along the capillary. -/
  free : ℝ → ℝ
  /-- The protein-bound solute concentration at each position along the capillary. -/
  bound : ℝ → ℝ
  /-- Rapid binding equilibrium, with all `n A` sites taken as unoccupied. -/
  binding_eq : ∀ x ∈ Icc 0 L, KD * bound x = n * A * free x
  /-- The total concentration is continuous along the closed capillary. -/
  continuousOn_total : ContinuousOn (fun x ↦ free x + bound x) (Icc 0 L)
  /-- Plug-flow mass balance without back-flux: `(free + bound)' = -(PS / L) · free / F`. -/
  hasDerivAt_total : ∀ x ∈ Ioo 0 L,
    HasDerivAt (fun y ↦ free y + bound y) (-(PS / L) * free x / F) x

namespace CapillaryTransit

variable {F PS L : ℝ} {n : ℕ} {KD A : ℝ}

/-- **Single-pass extraction fraction of a capillary transit.** With the total concentration
`C = free + bound`, the inflow concentration `C 0` and the outflow concentration `C L`, the
extraction fraction is `1 - C L / C 0`, with Lean's division (`x / 0 = 0`).

Source: W. M. Pardridge, Pharmaceutics 14 (2022) 1283, Section 11.2, which calls `E` in
Equation (4) the extraction of unidirectional influx; the source does not write it in terms of
the inflow and outflow concentrations. -/
noncomputable def extraction (T : CapillaryTransit F PS L n KD A) : ℝ :=
  1 - (T.free L + T.bound L) / (T.free 0 + T.bound 0)

end CapillaryTransit

/-- **Brain uptake index.** For a test solute injected together with a reference, the ratio of
test-to-reference radioactivity in brain, `brainTest / brainRef`, divided by the same ratio in the
injectate, `injTest / injRef`, with Lean's division (`x / 0 = 0`).

Source: W. M. Pardridge, Pharmaceutics 14 (2022) 1283, Section 11.4.1. -/
noncomputable def brainUptakeIndex (brainTest brainRef injTest injRef : ℝ) : ℝ :=
  brainTest / brainRef / (injTest / injRef)

/-! ### The free fraction -/

-- `f = KD / (n A + KD)` when `n ≠ 0`, for every `A`.
theorem freeFraction_eq {n : ℕ} (hn : n ≠ 0) (KD A : ℝ) :
    freeFraction n KD A = KD / (n * A + KD) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [freeFraction, show A + KD / n = (n * A + KD) / n by field_simp]
  rcases eq_or_ne (n * A + KD) 0 with h | h
  · simp [h]
  · field_simp

theorem freeFraction_pos {n : ℕ} (hn : 0 < n) {KD A : ℝ} (hKD : 0 < KD) (hA : 0 ≤ A) :
    0 < freeFraction n KD A := by
  rw [freeFraction_eq hn.ne']
  exact div_pos hKD (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) hA) hKD)

theorem freeFraction_le_one {n : ℕ} (hn : 0 < n) {KD A : ℝ} (hKD : 0 < KD) (hA : 0 ≤ A) :
    freeFraction n KD A ≤ 1 := by
  have hnA : (0 : ℝ) ≤ n * A := mul_nonneg (Nat.cast_nonneg n) hA
  rw [freeFraction_eq hn.ne', div_le_one (by linarith)]
  linarith

-- Without protein the solute is all free.
theorem freeFraction_zero_right {n : ℕ} (hn : 0 < n) {KD : ℝ} (hKD : 0 < KD) :
    freeFraction n KD 0 = 1 := by
  rw [freeFraction_eq hn.ne', mul_zero, zero_add, div_self hKD.ne']

-- With the exact mass-action equilibrium of the `n A` sites, `b` of them occupied by the solute
-- (`KD b = (n A - b) u`), the free fraction `u / (u + b)` is `freeFraction` of the unoccupied
-- protein concentration `A - b / n`. `CapillaryTransit` takes all `n A` sites as unoccupied,
-- which `b ≪ n A` (protein in excess over the solute) justifies.
theorem free_div_total_eq_freeFraction {n : ℕ} (hn : 0 < n) {KD A u b : ℝ} (hKD : 0 < KD)
    (hu : 0 < u) (hb : 0 ≤ b) (hbA : b ≤ n * A) (h : KD * b = (n * A - b) * u) :
    u / (u + b) = freeFraction n KD (A - b / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [freeFraction_eq hn.ne', show (n : ℝ) * (A - b / n) = n * A - b by field_simp,
    div_eq_div_iff (by linarith) (by linarith)]
  linear_combination -h

/-! ### The concentration profile along the capillary -/

-- Uniqueness for `C' = r C` on `[0, L]` with interior derivatives: `C` is the exponential path
-- through `C 0`. The product `C(x) e^{-r x}` has zero derivative, so the mean value theorem makes
-- it constant.
private theorem eq_expGrowthPath_of_hasDerivAt_Ioo {C : ℝ → ℝ} {r L : ℝ}
    (hc : ContinuousOn C (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt C (r * C x) x)
    {x : ℝ} (hx : x ∈ Icc 0 L) : C x = expGrowthPath (C 0) r x := by
  set D : ℝ → ℝ := fun y ↦ C y * exp (-(r * y)) with hD
  have hDc : ContinuousOn D (Icc 0 L) :=
    hc.mul (Continuous.continuousOn (by fun_prop))
  have hDd : ∀ y ∈ Ioo 0 L, HasDerivAt D 0 y := by
    intro y hy
    have h2 : HasDerivAt (fun y ↦ exp (-(r * y))) (exp (-(r * y)) * (-(r * 1))) y :=
      ((hasDerivAt_id y).const_mul r).neg.exp
    convert (hd y hy).mul h2 using 1
    ring
  rcases eq_or_lt_of_le hx.1 with h0 | hpos
  · subst h0
    exact (expGrowthPath_zero (C 0) r).symm
  · obtain ⟨c, -, hslope⟩ := exists_hasDerivAt_eq_slope D (fun _ ↦ 0) hpos
      (hDc.mono (Icc_subset_Icc le_rfl hx.2))
      (fun y hy ↦ hDd y ⟨hy.1, hy.2.trans_le hx.2⟩)
    rw [sub_zero, eq_div_iff hpos.ne', zero_mul, eq_comm, sub_eq_zero] at hslope
    simp only [hD, mul_zero, neg_zero, exp_zero, mul_one] at hslope
    rw [expGrowthPath, ← hslope, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

namespace CapillaryTransit

variable {F PS L : ℝ} {n : ℕ} {KD A : ℝ}

-- The free fraction is `f` all along the capillary.
theorem free_eq (T : CapillaryTransit F PS L n KD A) (hn : 0 < n) (hKD : 0 < KD) (hA : 0 ≤ A)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    T.free x = freeFraction n KD A * (T.free x + T.bound x) := by
  have h := T.binding_eq x hx
  have hnA : (0 : ℝ) ≤ n * A := mul_nonneg (Nat.cast_nonneg n) hA
  rw [freeFraction_eq hn.ne', div_mul_eq_mul_div, eq_div_iff (by linarith)]
  linear_combination -h

-- The total concentration decays exponentially along the capillary.
theorem total_eq (T : CapillaryTransit F PS L n KD A) (hF : 0 < F) (hL : 0 < L) (hn : 0 < n)
    (hKD : 0 < KD) (hA : 0 ≤ A) {x : ℝ} (hx : x ∈ Icc 0 L) :
    T.free x + T.bound x =
      (T.free 0 + T.bound 0) * exp (-(freeFraction n KD A * PS / F) * (x / L)) := by
  set r := -(freeFraction n KD A * PS / F) / L with hr
  have hd : ∀ y ∈ Ioo 0 L,
      HasDerivAt (fun y ↦ T.free y + T.bound y) (r * (T.free y + T.bound y)) y := by
    intro y hy
    have hfree := T.free_eq hn hKD hA (Ioo_subset_Icc_self hy)
    convert T.hasDerivAt_total y hy using 1
    calc r * (T.free y + T.bound y)
        = -(PS / L) * (freeFraction n KD A * (T.free y + T.bound y)) / F := by
          rw [hr]
          field_simp
      _ = -(PS / L) * T.free y / F := by rw [← hfree]
  have h := eq_expGrowthPath_of_hasDerivAt_Ioo T.continuousOn_total hd hx
  rw [h, expGrowthPath, hr]
  congr 2
  ring

-- The single-pass extraction fraction, from the unique profile.
theorem extraction_eq (T : CapillaryTransit F PS L n KD A) (hF : 0 < F) (hL : 0 < L)
    (hn : 0 < n) (hKD : 0 < KD) (hA : 0 ≤ A) (hin : T.free 0 + T.bound 0 ≠ 0) :
    T.extraction = 1 - exp (-(freeFraction n KD A * PS / F)) := by
  rw [extraction, T.total_eq hF hL hn hKD hA ⟨hL.le, le_rfl⟩, div_self hL.ne', mul_one,
    mul_div_cancel_left₀ _ hin]

-- A transit with any inflow concentration exists.
theorem exists_inflow_eq (hF : 0 < F) (hL : 0 < L) (hn : 0 < n) (hKD : 0 < KD) (hA : 0 ≤ A)
    (Cin : ℝ) : ∃ T : CapillaryTransit F PS L n KD A, T.free 0 + T.bound 0 = Cin := by
  set f := freeFraction n KD A with hf
  set r := -(f * PS / F) / L with hr
  have hnA : (0 : ℝ) ≤ n * A := mul_nonneg (Nat.cast_nonneg n) hA
  have hbind : KD * (1 - f) = n * A * f := by
    rw [hf, freeFraction_eq hn.ne']
    field_simp
    ring
  have htotal : (fun y ↦ f * expGrowthPath Cin r y + (1 - f) * expGrowthPath Cin r y) =
      expGrowthPath Cin r := by
    funext y
    ring
  refine ⟨⟨fun y ↦ f * expGrowthPath Cin r y, fun y ↦ (1 - f) * expGrowthPath Cin r y,
    fun y _ ↦ ?_, ?_, fun y _ ↦ ?_⟩, ?_⟩
  · rw [← mul_assoc, hbind]
    ring
  · rw [htotal]
    exact (continuous_iff_continuousAt.2 fun y ↦
      (expGrowthPath_hasDerivAt Cin r y).continuousAt).continuousOn
  · rw [htotal]
    convert expGrowthPath_hasDerivAt Cin r y using 1
    rw [hr]
    field_simp
  · simp only [expGrowthPath_zero]
    ring

end CapillaryTransit

/-! ### Limits, identifiability, transit time and the brain uptake index -/

-- `(1 - e^{-s}) / s → 1` as `s → 0⁺`: the slope of `1 - e^{-s}` at `0`.
private theorem tendsto_one_sub_exp_neg_div :
    Tendsto (fun s : ℝ ↦ (1 - exp (-s)) / s) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - exp (-s)) 1 0 := by
    convert ((hasDerivAt_neg' (0 : ℝ)).exp).const_sub 1 using 1
    simp
  refine hd.tendsto_slope_zero_right.congr' (Eventually.of_forall fun t ↦ ?_)
  simp [div_eq_inv_mul]

-- Item 3: `E / (f PS / F) → 1` as `PS / F → 0⁺`, the parameters varying along the filter.
theorem tendsto_extraction_div {ι : Type u} {l : Filter ι} {F PS L KD A : ι → ℝ} {n : ι → ℕ}
    (T : ∀ i, CapillaryTransit (F i) (PS i) (L i) (n i) (KD i) (A i))
    (hT : ∀ᶠ i in l, 0 < F i ∧ 0 < L i ∧ 0 < n i ∧ 0 < KD i ∧ 0 ≤ A i ∧
      (T i).free 0 + (T i).bound 0 ≠ 0)
    (hr : Tendsto (fun i ↦ PS i / F i) l (𝓝[>] 0)) :
    Tendsto (fun i ↦ (T i).extraction / (freeFraction (n i) (KD i) (A i) * PS i / F i)) l
      (𝓝 1) := by
  rw [tendsto_nhdsWithin_iff] at hr
  obtain ⟨hr0, hrpos⟩ := hr
  have hs : Tendsto (fun i ↦ freeFraction (n i) (KD i) (A i) * PS i / F i) l (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr0 ?_ ?_, ?_⟩
    · filter_upwards [hT, hrpos] with i ⟨_, _, hn, hKD, hA, _⟩ hri
      rw [mul_div_assoc]
      exact mul_nonneg (freeFraction_pos hn hKD hA).le (le_of_lt hri)
    · filter_upwards [hT, hrpos] with i ⟨_, _, hn, hKD, hA, _⟩ hri
      rw [mul_div_assoc]
      exact mul_le_of_le_one_left (le_of_lt hri) (freeFraction_le_one hn hKD hA)
    · filter_upwards [hT, hrpos] with i ⟨_, _, hn, hKD, hA, _⟩ hri
      rw [mul_div_assoc]
      exact mul_pos (freeFraction_pos hn hKD hA) hri
  refine (tendsto_one_sub_exp_neg_div.comp hs).congr' ?_
  filter_upwards [hT] with i ⟨hF, hL, hn, hKD, hA, hin⟩
  simp only [Function.comp_apply]
  rw [(T i).extraction_eq hF hL hn hKD hA hin]

-- Item 4: `E → 1` as `PS / F → ∞`, for fixed binding.
theorem tendsto_extraction_one {n : ℕ} {KD A : ℝ} (hn : 0 < n) (hKD : 0 < KD) (hA : 0 ≤ A)
    {ι : Type u} {l : Filter ι} {F PS L : ι → ℝ}
    (T : ∀ i, CapillaryTransit (F i) (PS i) (L i) n KD A)
    (hT : ∀ᶠ i in l, 0 < F i ∧ 0 < L i ∧ (T i).free 0 + (T i).bound 0 ≠ 0)
    (hr : Tendsto (fun i ↦ PS i / F i) l atTop) :
    Tendsto (fun i ↦ (T i).extraction) l (𝓝 1) := by
  have h1 : Tendsto (fun i ↦ freeFraction n KD A * (PS i / F i)) l atTop :=
    hr.const_mul_atTop (freeFraction_pos hn hKD hA)
  have h2 : Tendsto (fun i ↦ 1 - exp (-(freeFraction n KD A * (PS i / F i)))) l (𝓝 1) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp h1).const_sub 1
  refine h2.congr' ?_
  filter_upwards [hT] with i ⟨hF, hL, hin⟩
  rw [(T i).extraction_eq hF hL hn hKD hA hin, mul_div_assoc]

-- Item 5: the extraction fractions at two protein concentrations determine `PS / F` and
-- `KD / n`. Only the first parameter set needs `PS > 0`.
theorem ratios_eq_of_extraction_eq {F PS L KD F' PS' L' KD' A₁ A₂ : ℝ} {n n' : ℕ}
    (hF : 0 < F) (hPS : 0 < PS) (hL : 0 < L) (hn : 0 < n) (hKD : 0 < KD)
    (hF' : 0 < F') (hL' : 0 < L') (hn' : 0 < n') (hKD' : 0 < KD')
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA : A₁ ≠ A₂)
    (T₁ : CapillaryTransit F PS L n KD A₁) (T₂ : CapillaryTransit F PS L n KD A₂)
    (T₁' : CapillaryTransit F' PS' L' n' KD' A₁) (T₂' : CapillaryTransit F' PS' L' n' KD' A₂)
    (h₁ : T₁.free 0 + T₁.bound 0 ≠ 0) (h₂ : T₂.free 0 + T₂.bound 0 ≠ 0)
    (h₁' : T₁'.free 0 + T₁'.bound 0 ≠ 0) (h₂' : T₂'.free 0 + T₂'.bound 0 ≠ 0)
    (hE₁ : T₁.extraction = T₁'.extraction) (hE₂ : T₂.extraction = T₂'.extraction) :
    PS / F = PS' / F' ∧ KD / n = KD' / n' := by
  have hk0 : 0 < KD / (n : ℝ) := div_pos hKD (Nat.cast_pos.mpr hn)
  have hk0' : 0 < KD' / (n' : ℝ) := div_pos hKD' (Nat.cast_pos.mpr hn')
  have hr0 : 0 < PS / F := div_pos hPS hF
  have key (m : ℕ) (K P G B : ℝ) :
      freeFraction m K B * P / G = K / m * (P / G) / (B + K / m) := by
    rw [freeFraction]
    ring
  rw [T₁.extraction_eq hF hL hn hKD hA₁ h₁, T₁'.extraction_eq hF' hL' hn' hKD' hA₁ h₁',
    sub_right_inj, exp_eq_exp, neg_inj, key, key,
    div_eq_div_iff (add_pos_of_nonneg_of_pos hA₁ hk0).ne'
      (add_pos_of_nonneg_of_pos hA₁ hk0').ne'] at hE₁
  rw [T₂.extraction_eq hF hL hn hKD hA₂ h₂, T₂'.extraction_eq hF' hL' hn' hKD' hA₂ h₂',
    sub_right_inj, exp_eq_exp, neg_inj, key, key,
    div_eq_div_iff (add_pos_of_nonneg_of_pos hA₂ hk0).ne'
      (add_pos_of_nonneg_of_pos hA₂ hk0').ne'] at hE₂
  generalize KD / (n : ℝ) = k at hk0 hE₁ hE₂ ⊢
  generalize KD' / (n' : ℝ) = k' at hk0' hE₁ hE₂ ⊢
  generalize PS / F = r at hr0 hE₁ hE₂ ⊢
  generalize PS' / F' = r' at hE₁ hE₂ ⊢
  have hkr : k * r = k' * r' := by
    have h : (k * r - k' * r') * (A₁ - A₂) = 0 := by linear_combination hE₁ - hE₂
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd (sub_eq_zero.1 h) hA
  have hkk : k = k' := by
    have h : k * r * (k' - k) = 0 := by linear_combination hE₁ - (A₁ + k) * hkr
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (mul_pos hk0 hr0).ne'
    · linarith
  refine ⟨?_, hkk⟩
  rw [← hkk] at hkr
  exact mul_left_cancel₀ hk0.ne' hkr

-- Item 6: the brain uptake index relation `Etest = BUI · Eref`.
theorem eq_brainUptakeIndex_mul {Etest Eref q injTest injRef brainTest brainRef : ℝ}
    (hEref : Eref ≠ 0) (hq : q ≠ 0) (hit : injTest ≠ 0) (hir : injRef ≠ 0)
    (hbt : brainTest = Etest * (q * injTest)) (hbr : brainRef = Eref * (q * injRef)) :
    Etest = brainUptakeIndex brainTest brainRef injTest injRef * Eref := by
  subst hbt hbr
  rw [brainUptakeIndex]
  field_simp

-- Item 7: at fixed `PS` and capillary volume `V`, the extraction is a strictly increasing,
-- concave function of the transit time `τ = V / F`.
theorem exists_extraction_eq_transitTime {V PS L KD A : ℝ} {n : ℕ} (hV : 0 < V) (hPS : 0 < PS)
    (hL : 0 < L) (hn : 0 < n) (hKD : 0 < KD) (hA : 0 ≤ A) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (Ioi 0) ∧ ConcaveOn ℝ (Ioi 0) g ∧
      ∀ τ, 0 < τ → ∀ T : CapillaryTransit (V / τ) PS L n KD A,
        T.free 0 + T.bound 0 ≠ 0 → T.extraction = g τ := by
  set c := freeFraction n KD A * PS / V with hc
  have hc0 : 0 < c := div_pos (mul_pos (freeFraction_pos hn hKD hA) hPS) hV
  refine ⟨fun τ ↦ 1 - exp (-(c * τ)), fun a _ b _ hab ↦ ?_, ?_, fun τ hτ T hin ↦ ?_⟩
  · have : exp (-(c * b)) < exp (-(c * a)) := exp_lt_exp.2 (by nlinarith)
    simp only
    linarith
  · have hconv : ConvexOn ℝ univ (fun τ : ℝ ↦ exp (-(c * τ))) := by
      have h := convexOn_exp.comp_linearMap ((-c) • LinearMap.id (R := ℝ) (M := ℝ))
      simp only [preimage_univ] at h
      convert h using 1
      funext τ
      simp
    have hconc : ConcaveOn ℝ univ (fun τ : ℝ ↦ 1 - exp (-(c * τ))) := by
      have h := (neg_concaveOn_iff.2 hconv).add_const 1
      convert h using 1
      funext τ
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    exact hconc.subset (subset_univ _) (convex_Ioi 0)
  · rw [T.extraction_eq (div_pos hV hτ) hL hn hKD hA hin, hc]
    congr 3
    field_simp

/-- **Renkin–Crone extraction with plasma protein binding.** For a single-pass capillary transit
`T : CapillaryTransit F PS L n KD A` (plasma flow `F`, permeability–surface area product `PS`,
capillary length `L`, and a protein at concentration `A` with `n` binding sites of dissociation
constant `KD`, in rapid equilibrium with the protein in excess; plug flow without back-flux),
write `f = freeFraction n KD A = (KD / n) / (A + KD / n)`, `C = T.free + T.bound` for the total
concentration and `E = T.extraction = 1 - C L / C 0`. Then:

1. If `F, L, KD > 0`, `n ≥ 1` and `A ≥ 0`: the free fraction is `f` all along the capillary,
   `T.free x = f C x`, and `C x = C 0 exp (-(f PS / F) (x / L))` for `x ∈ [0, L]`; if
   `C 0 ≠ 0`, then `E = 1 - exp (-(f PS / F))`. A transit with any inflow concentration `C 0`
   exists.
2. Without binding, `A = 0` (with `F, L, KD > 0` and `n ≥ 1`): `f = 1`, and
   `E = 1 - exp (-(PS / F))` when `C 0 ≠ 0`, the Renkin–Crone equation.
3. Along any filter on which, eventually, the transits satisfy the hypotheses of item 1 with
   `C 0 ≠ 0`, all parameters varying, and on which `PS / F → 0` through positive values:
   `E / (f PS / F) → 1`. Without binding (`f = 1`) this says `E / (PS / F) → 1`.
4. For fixed `n ≥ 1`, `KD > 0` and `A ≥ 0`, along any filter on which, eventually, `F, L > 0`
   and `C 0 ≠ 0`, and on which `PS / F → ∞`: `E → 1`.
5. Two protein concentrations determine `PS / F` and `KD / n`. Let `A₁ ≠ A₂` be nonnegative,
   `F, PS, L, KD, F', L', KD' > 0` and `n, n' ≥ 1`. If transits with `C 0 ≠ 0` with the
   parameters `(F, PS, L, n, KD)` and `(F', PS', L', n', KD')` have equal extraction fractions
   at `A₁` and equal extraction fractions at `A₂`, then `PS / F = PS' / F'` and
   `KD / n = KD' / n'`.
6. Brain uptake index: if `brainTest = Etest (q injTest)` and `brainRef = Eref (q injRef)` with
   `Eref, q, injTest, injRef ≠ 0` (each tracer of the bolus reaches the brain as the same
   fraction `q` of its injectate radioactivity, and the brain takes up the fraction `Etest` or
   `Eref` of what reaches it), then `Etest = BUI · Eref` with
   `BUI = brainUptakeIndex brainTest brainRef injTest injRef`.
7. At fixed `PS > 0` and capillary volume `V > 0` (with `L, KD > 0`, `n ≥ 1` and `A ≥ 0`), `E`
   is a strictly increasing, concave function of the transit time `τ = V / F`: some `g`, strictly
   increasing and concave on `τ > 0`, has `E = g τ` for every transit with plasma flow `V / τ`,
   `τ > 0`, and `C 0 ≠ 0`.

Source: W. M. Pardridge, "A historical review of brain drug delivery", Pharmaceutics 14 (2022)
1283: Section 11.2 and Equation (4) for items 1, 2 and 5. The source states Equation (4), with
the unoccupied protein concentration approximated by the total one, without the plug-flow
derivation of item 1; its nonlinear-regression estimate of `PS / F` and `KD / n` is stated here
as identifiability (item 5). Section 11.4.1 for item 6, and for item 3 with `f = 1`
(`E ≈ PS / F` when `F` exceeds `PS`). Items 4 and 7 are elementary consequences of item 1 that
the source does not state. -/
theorem renkin_crone_extraction :
    -- 1. the plug-flow model: free fraction, profile, extraction fraction and existence
    (∀ (F PS L KD A : ℝ) (n : ℕ), 0 < F → 0 < L → 0 < n → 0 < KD → 0 ≤ A →
      (∀ T : CapillaryTransit F PS L n KD A,
        (∀ x ∈ Icc 0 L, T.free x = freeFraction n KD A * (T.free x + T.bound x)) ∧
        (∀ x ∈ Icc 0 L, T.free x + T.bound x =
          (T.free 0 + T.bound 0) * exp (-(freeFraction n KD A * PS / F) * (x / L))) ∧
        (T.free 0 + T.bound 0 ≠ 0 →
          T.extraction = 1 - exp (-(freeFraction n KD A * PS / F)))) ∧
      ∀ Cin : ℝ, ∃ T : CapillaryTransit F PS L n KD A, T.free 0 + T.bound 0 = Cin) ∧
    -- 2. without binding: the Renkin–Crone equation
    (∀ (F PS L KD : ℝ) (n : ℕ), 0 < F → 0 < L → 0 < n → 0 < KD →
      freeFraction n KD 0 = 1 ∧ ∀ T : CapillaryTransit F PS L n KD 0,
        T.free 0 + T.bound 0 ≠ 0 → T.extraction = 1 - exp (-(PS / F))) ∧
    -- 3. small `PS / F`
    (∀ {ι : Type u} (l : Filter ι) (F PS L KD A : ι → ℝ) (n : ι → ℕ)
        (T : ∀ i, CapillaryTransit (F i) (PS i) (L i) (n i) (KD i) (A i)),
      (∀ᶠ i in l, 0 < F i ∧ 0 < L i ∧ 0 < n i ∧ 0 < KD i ∧ 0 ≤ A i ∧
        (T i).free 0 + (T i).bound 0 ≠ 0) →
      Tendsto (fun i ↦ PS i / F i) l (𝓝[>] 0) →
      Tendsto (fun i ↦ (T i).extraction / (freeFraction (n i) (KD i) (A i) * PS i / F i)) l
        (𝓝 1)) ∧
    -- 4. large `PS / F`
    (∀ (KD A : ℝ) (n : ℕ), 0 < n → 0 < KD → 0 ≤ A →
      ∀ {ι : Type u} (l : Filter ι) (F PS L : ι → ℝ)
        (T : ∀ i, CapillaryTransit (F i) (PS i) (L i) n KD A),
      (∀ᶠ i in l, 0 < F i ∧ 0 < L i ∧ (T i).free 0 + (T i).bound 0 ≠ 0) →
      Tendsto (fun i ↦ PS i / F i) l atTop → Tendsto (fun i ↦ (T i).extraction) l (𝓝 1)) ∧
    -- 5. two protein concentrations determine `PS / F` and `KD / n`
    (∀ (F PS L KD F' PS' L' KD' A₁ A₂ : ℝ) (n n' : ℕ),
      0 < F → 0 < PS → 0 < L → 0 < n → 0 < KD →
      0 < F' → 0 < L' → 0 < n' → 0 < KD' → 0 ≤ A₁ → 0 ≤ A₂ → A₁ ≠ A₂ →
      ∀ (T₁ : CapillaryTransit F PS L n KD A₁) (T₂ : CapillaryTransit F PS L n KD A₂)
        (T₁' : CapillaryTransit F' PS' L' n' KD' A₁)
        (T₂' : CapillaryTransit F' PS' L' n' KD' A₂),
      T₁.free 0 + T₁.bound 0 ≠ 0 → T₂.free 0 + T₂.bound 0 ≠ 0 →
      T₁'.free 0 + T₁'.bound 0 ≠ 0 → T₂'.free 0 + T₂'.bound 0 ≠ 0 →
      T₁.extraction = T₁'.extraction → T₂.extraction = T₂'.extraction →
      PS / F = PS' / F' ∧ KD / n = KD' / n') ∧
    -- 6. the brain uptake index
    (∀ Etest Eref q injTest injRef brainTest brainRef : ℝ,
      Eref ≠ 0 → q ≠ 0 → injTest ≠ 0 → injRef ≠ 0 →
      brainTest = Etest * (q * injTest) → brainRef = Eref * (q * injRef) →
      Etest = brainUptakeIndex brainTest brainRef injTest injRef * Eref) ∧
    -- 7. the extraction against the transit time `V / F`
    (∀ (V PS L KD A : ℝ) (n : ℕ), 0 < V → 0 < PS → 0 < L → 0 < n → 0 < KD → 0 ≤ A →
      ∃ g : ℝ → ℝ, StrictMonoOn g (Ioi 0) ∧ ConcaveOn ℝ (Ioi 0) g ∧
        ∀ τ, 0 < τ → ∀ T : CapillaryTransit (V / τ) PS L n KD A,
          T.free 0 + T.bound 0 ≠ 0 → T.extraction = g τ) := by
  refine ⟨fun F PS L KD A n hF hL hn hKD hA ↦ ⟨fun T ↦ ⟨fun x hx ↦ T.free_eq hn hKD hA hx,
      fun x hx ↦ T.total_eq hF hL hn hKD hA hx, T.extraction_eq hF hL hn hKD hA⟩,
      CapillaryTransit.exists_inflow_eq hF hL hn hKD hA⟩,
    fun F PS L KD n hF hL hn hKD ↦ ⟨freeFraction_zero_right hn hKD, fun T hin ↦ ?_⟩,
    fun l F PS L KD A n T hT hr ↦ tendsto_extraction_div T hT hr,
    fun KD A n hn hKD hA {_} l F PS L T hT hr ↦ tendsto_extraction_one hn hKD hA T hT hr,
    fun F PS L KD F' PS' L' KD' A₁ A₂ n n' hF hPS hL hn hKD hF' hL' hn' hKD' hA₁ hA₂ hA
      T₁ T₂ T₁' T₂' h₁ h₂ h₁' h₂' hE₁ hE₂ ↦
      ratios_eq_of_extraction_eq hF hPS hL hn hKD hF' hL' hn' hKD' hA₁ hA₂ hA T₁ T₂ T₁' T₂' h₁ h₂
        h₁' h₂' hE₁ hE₂,
    fun _ _ _ _ _ _ _ hEref hq hit hir hbt hbr ↦ eq_brainUptakeIndex_mul hEref hq hit hir hbt hbr,
    fun V PS L KD A n hV hPS hL hn hKD hA ↦
      exists_extraction_eq_transitTime hV hPS hL hn hKD hA⟩
  rw [T.extraction_eq hF hL hn hKD le_rfl hin, freeFraction_zero_right hn hKD, one_mul]

end Domains.Biology.Biophysics.BloodBrainBarrier
