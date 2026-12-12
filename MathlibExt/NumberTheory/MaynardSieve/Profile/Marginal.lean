/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Profile.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Marginals of smooth Maynard profiles

For `F : ℝ^k → ℝ` and a coordinate `m`, the `m`-th marginal of `F` is the function of the
remaining `k - 1` coordinates
$$F_m(s) = \int_0^1 F(s_1, \dots, s_{m-1}, t, s_{m+1}, \dots, s_k)\,dt,$$
whose square integrates to Maynard's functional `J_k^{(m)}(F)`. For a smooth Maynard profile `F`
this file proves:

* `IsSmoothMaynardProfile.contDiff_maynardMarginal`: `F_m` is `Cⁿ` for every finite `n`;
* `IsSmoothMaynardProfile.maynardMarginal_eq_zero_of_one_le` and
  `IsSmoothMaynardProfile.maynardMarginal_eq_zero_of_nonpos`: `F_m` vanishes as soon as one
  coordinate is at least `1` or nonpositive;
* `setIntegral_maynardMarginal_sq`: `∫_{[0,1]^{k-1}} F_m(s)² ds = J_k^{(m)}(F)` (for any `F`);
* `IsSmoothMaynardProfile.exists_maynardMarginal_slice_variation_le`: the variation of `F_m` along
  coordinate lines is uniformly bounded.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Proposition 4.1 and Section 6.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Set MeasureTheory MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting

variable {k : ℕ} {F : (Fin k → ℝ) → ℝ}

/-- **Inserting a coordinate.** For `m : Fin k`, `s` a point of `ℝ^{k-1}` indexed by the
coordinates `i ≠ m` and `t : ℝ`, `insertCoord m s t` is the point of `ℝ^k` with `m`-th coordinate
`t` and `i`-th coordinate `s i` for `i ≠ m`. -/
def insertCoord (m : Fin k) (s : {i // i ≠ m} → ℝ) (t : ℝ) : Fin k → ℝ :=
  fun i => if h : i = m then t else s ⟨i, h⟩

/-- The `m`-th coordinate of `insertCoord m s t` is `t`. -/
@[simp] private theorem insertCoord_self (m : Fin k) (s : {i // i ≠ m} → ℝ) (t : ℝ) :
    insertCoord m s t m = t := by simp [insertCoord]

/-- The `i`-th coordinate of `insertCoord m s t` is `s i` for `i ≠ m`. -/
@[simp] private theorem insertCoord_val (m : Fin k) (s : {i // i ≠ m} → ℝ) (t : ℝ)
    (i : {i // i ≠ m}) :
    insertCoord m s t i = s i := by simp [insertCoord, i.2]

/-- Replacing the `m`-th coordinate of `x` by `t` is inserting `t` into the restriction of `x`
to the coordinates `i ≠ m`. -/
theorem update_eq_insertCoord (x : Fin k → ℝ) (m : Fin k) (t : ℝ) :
    Function.update x m t = insertCoord m (fun i => x i) t := by
  funext i
  by_cases h : i = m
  · subst h; simp
  · simp [insertCoord, h]

/-- `(s, t) ↦ insertCoord m s t` is smooth. -/
private theorem contDiff_insertCoord (m : Fin k) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ({i // i ≠ m} → ℝ) × ℝ => insertCoord m p.1 p.2) := by
  refine contDiff_pi.2 fun i => ?_
  by_cases h : i = m
  · subst h; simpa [insertCoord] using contDiff_snd
  · simp only [insertCoord, h, ↓reduceDIte]
    exact (contDiff_pi.1 (contDiff_id (E := {i // i ≠ m} → ℝ)) ⟨i, h⟩).comp contDiff_fst

/-- **The `m`-th marginal of a profile.** For `F : ℝ^k → ℝ`, `m : Fin k` and `s` a point of
`ℝ^{k-1}` indexed by the coordinates `i ≠ m`,
`maynardMarginal m F s = ∫₀¹ F(s₁, …, s_{m-1}, t, s_{m+1}, …, s_k) dt`, the inner integral of
Maynard's `J_k^{(m)}(F)` (Maynard, *Small gaps between primes*, arXiv:1311.4600v3,
Proposition 4.1). -/
noncomputable def maynardMarginal (m : Fin k) (F : (Fin k → ℝ) → ℝ) (s : {i // i ≠ m} → ℝ) :
    ℝ :=
  ∫ t in (0 : ℝ)..1, F (insertCoord m s t)

/-- **Integrating out one coordinate of the unit cube.** For a function `g` of the coordinates
`i ≠ m`, `∫_{[0,1]^k} g(x restricted to i ≠ m) dx = ∫_{[0,1]^{k-1}} g(s) ds`. -/
private theorem setIntegral_Icc_comp_restrict (m : Fin k) (g : ({i // i ≠ m} → ℝ) → ℝ) :
    ∫ x in Icc (0 : Fin k → ℝ) 1, g (fun i => x i) =
      ∫ s in Icc (0 : {i // i ≠ m} → ℝ) 1, g s := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => ℝ) (fun i => i ≠ m)
  have he : MeasurePreserving e := volume_preserving_piEquivPiSubtypeProd _ _
  have hpre : e ⁻¹' (Icc 0 1 ×ˢ Icc 0 1) = Icc (0 : Fin k → ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_prod, mem_Icc, Pi.le_def, e,
      MeasurableEquiv.piEquivPiSubtypeProd_apply, Pi.zero_apply, Pi.one_apply, Subtype.forall]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases hi : i = m
      · exact h3 i (not_not.2 hi)
      · exact h1 i hi
      · exact h4 i (not_not.2 hi)
      · exact h2 i hi
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun i _ => h1 i, fun i _ => h2 i⟩, fun i _ => h1 i, fun i _ => h2 i⟩
  have := he.setIntegral_preimage_emb e.measurableEmbedding (fun p => g p.1) (Icc 0 1 ×ˢ Icc 0 1)
  rw [hpre] at this
  have hx : ∀ x, (e x).1 = fun i : {i // i ≠ m} => x i := fun x => rfl
  simp only [hx] at this
  rw [this, Measure.volume_eq_prod]
  have h2 := setIntegral_prod_mul (μ := volume) (ν := volume) g (fun _ => (1 : ℝ))
    (Icc (0 : {i // i ≠ m} → ℝ) 1) (Icc (0 : {i // ¬ i ≠ m} → ℝ) 1)
  simp only [mul_one, setIntegral_const, smul_eq_mul] at h2
  rw [h2, measureReal_def, Real.volume_Icc_pi_toReal zero_le_one]
  simp

/-- **`J_k^{(m)}` as an integral of the squared marginal.** For every `F : ℝ^k → ℝ`,
`∫_{[0,1]^{k-1}} F_m(s)² ds = J_k^{(m)}(F)`, where `F_m = maynardMarginal m F`: the integrand of
`maynardJ` does not depend on the `m`-th coordinate, which ranges over an interval of length `1`.
-/
theorem setIntegral_maynardMarginal_sq (m : Fin k) (F : (Fin k → ℝ) → ℝ) :
    ∫ s in Icc (0 : {i // i ≠ m} → ℝ) 1, maynardMarginal m F s ^ 2 = maynardJ k m F := by
  rw [maynardJ, ← setIntegral_Icc_comp_restrict m (fun s => maynardMarginal m F s ^ 2)]
  simp only [maynardMarginal, update_eq_insertCoord]

namespace IsSmoothMaynardProfile

/-- **The marginal of a smooth Maynard profile is smooth:** `F_m` is `Cⁿ` for every finite `n`
(differentiation under the integral sign). -/
private theorem contDiff_maynardMarginal (hF : IsSmoothMaynardProfile k F) (m : Fin k) {n : ℕ∞} :
    ContDiff ℝ n (maynardMarginal m F) := by
  rw [← contDiffOn_univ]
  exact ContDiffOn.parametric_intervalIntegral isOpen_univ
    ((contDiff hF).comp (contDiff_insertCoord m)).contDiffOn

/-- **The marginal of a smooth Maynard profile is `C¹`.** -/
private theorem contDiff_one_maynardMarginal (hF : IsSmoothMaynardProfile k F) (m : Fin k) :
    ContDiff ℝ 1 (maynardMarginal m F) :=
  contDiff_maynardMarginal hF m (n := 1)

/-- **The squared marginal of a smooth Maynard profile is `C¹`.** -/
theorem contDiff_maynardMarginal_sq (hF : IsSmoothMaynardProfile k F) (m : Fin k) :
    ContDiff ℝ 1 (fun s => maynardMarginal m F s ^ 2) :=
  (contDiff_one_maynardMarginal hF m).pow 2

/-- **Support margin of the marginal.** There is `η > 0` such that `F_m(s) ≠ 0` implies
`η ≤ s i` for every `i ≠ m` and `∑_{i ≠ m} s i ≤ 1 - η`. -/
theorem exists_maynardMarginal_margin (hF : IsSmoothMaynardProfile k F) (m : Fin k) :
    ∃ η > 0, ∀ s, maynardMarginal m F s ≠ 0 → (∀ i, η ≤ s i) ∧ ∑ i, s i ≤ 1 - η := by
  obtain ⟨η, hη, h⟩ := exists_margin hF
  refine ⟨η, hη, fun s hs => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, F (insertCoord m s t) ≠ 0 := by
    by_contra! H
    exact hs (by simp [maynardMarginal, H])
  obtain ⟨h1, h2⟩ := h _ ht
  refine ⟨fun i => by simpa using h1 i, ?_⟩
  rw [Fintype.sum_eq_add_sum_subtype_ne _ m] at h2
  have := h1 m
  simp only [insertCoord_self, insertCoord_val] at h2 this
  linarith

/-- **The marginal vanishes when a coordinate is at least `1`.** -/
private theorem maynardMarginal_eq_zero_of_one_le (hF : IsSmoothMaynardProfile k F) {m : Fin k}
    {s : {i // i ≠ m} → ℝ} {i : {i // i ≠ m}} (hi : 1 ≤ s i) : maynardMarginal m F s = 0 := by
  have : ∀ t, F (insertCoord m s t) = 0 := fun t =>
    apply_eq_zero_of_one_le hF (i := i.1) (by simpa using hi)
  simp [maynardMarginal, this]

/-- **The marginal vanishes when a coordinate is nonpositive.** -/
private theorem maynardMarginal_eq_zero_of_nonpos (hF : IsSmoothMaynardProfile k F) {m : Fin k}
    {s : {i // i ≠ m} → ℝ} {i : {i // i ≠ m}} (hi : s i ≤ 0) : maynardMarginal m F s = 0 := by
  have : ∀ t, F (insertCoord m s t) = 0 := fun t =>
    apply_eq_zero_of_nonpos hF (i := i.1) (by simpa using hi)
  simp [maynardMarginal, this]

/-- **The squared marginal vanishes when a coordinate is at least `1`.** -/
theorem maynardMarginal_sq_eq_zero_of_one_le (hF : IsSmoothMaynardProfile k F) {m : Fin k}
    {s : {i // i ≠ m} → ℝ} {i : {i // i ≠ m}} (hi : 1 ≤ s i) :
    maynardMarginal m F s ^ 2 = 0 := by
  rw [maynardMarginal_eq_zero_of_one_le hF hi]; norm_num

/-- **The squared marginal vanishes when a coordinate is nonpositive.** -/
private theorem maynardMarginal_sq_eq_zero_of_nonpos (hF : IsSmoothMaynardProfile k F) {m : Fin k}
    {s : {i // i ≠ m} → ℝ} {i : {i // i ≠ m}} (hi : s i ≤ 0) :
    maynardMarginal m F s ^ 2 = 0 := by
  rw [maynardMarginal_eq_zero_of_nonpos hF hi]; norm_num

/-- **The marginal is supported in the unit cube:** `F_m(s) ≠ 0` implies `s ∈ [0, 1]^{k-1}`. -/
private theorem mem_Icc_of_maynardMarginal_ne_zero (hF : IsSmoothMaynardProfile k F) {m : Fin k}
    {s : {i // i ≠ m} → ℝ} (hs : maynardMarginal m F s ≠ 0) : s ∈ Icc 0 1 := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_contra h
    exact hs (maynardMarginal_eq_zero_of_nonpos hF (i := i) (not_le.1 h).le)
  · by_contra h
    exact hs (maynardMarginal_eq_zero_of_one_le hF (i := i) (not_le.1 h).le)

/-- **The marginal has compact support.** -/
private theorem hasCompactSupport_maynardMarginal (hF : IsSmoothMaynardProfile k F) (m : Fin k) :
    HasCompactSupport (maynardMarginal m F) :=
  HasCompactSupport.intro isCompact_Icc fun _ hs =>
    by_contra fun h => hs (mem_Icc_of_maynardMarginal_ne_zero hF h)

/-- **The marginal is bounded:** there is `C` with `|F_m(s)| ≤ C` for all `s`. -/
theorem exists_abs_maynardMarginal_le (hF : IsSmoothMaynardProfile k F) (m : Fin k) :
    ∃ C, ∀ s, |maynardMarginal m F s| ≤ C :=
  (contDiff_one_maynardMarginal hF m).continuous.bounded_above_of_compact_support
    (hasCompactSupport_maynardMarginal hF m)

/-- **The partial derivatives of the marginal are bounded:** for every `j ≠ m` there is `C` with
`|∂F_m/∂s_j (s)| ≤ C` for all `s`. -/
private theorem exists_abs_fderiv_maynardMarginal_le (hF : IsSmoothMaynardProfile k F) (m : Fin k)
    (j : {i // i ≠ m}) : ∃ C, ∀ s, |fderiv ℝ (maynardMarginal m F) s (Pi.single j 1)| ≤ C :=
  exists_abs_fderiv_apply_le (contDiff_one_maynardMarginal hF m)
    (hasCompactSupport_maynardMarginal hF m) _

/-- **`J_k^{(m)}` as an integral over all of `ℝ^{k-1}`.** For a smooth Maynard profile,
`∫_{ℝ^{k-1}} F_m(s)² ds = J_k^{(m)}(F)`. -/
private theorem integral_maynardMarginal_sq (hF : IsSmoothMaynardProfile k F) (m : Fin k) :
    ∫ s, maynardMarginal m F s ^ 2 = maynardJ k m F := by
  rw [← setIntegral_maynardMarginal_sq m, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro s hs
  by_contra h
  exact hs (mem_Icc_of_maynardMarginal_ne_zero hF (by simpa using h))

/-- **Uniformly bounded variation of the marginal along coordinate lines.** For every `j ≠ m`
there is `K` such that for every `s`, `∫₀¹ |d/dt F_m(s with j-th coordinate t)| dt ≤ K`. -/
private theorem exists_maynardMarginal_slice_variation_le (hF : IsSmoothMaynardProfile k F)
    (m : Fin k)
    (j : {i // i ≠ m}) : ∃ K, ∀ s,
      ∫ t in (0 : ℝ)..1, |deriv (fun t => maynardMarginal m F (Function.update s j t)) t| ≤ K :=
  exists_integral_abs_deriv_update_le (contDiff_one_maynardMarginal hF m)
    (hasCompactSupport_maynardMarginal hF m) j

end IsSmoothMaynardProfile

end MathlibExt.NumberTheory.MaynardSieve
