/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Compactness
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Uniqueness

/-!
# From pathwise control to existence and convergence

Draft. `PathwiseControl` collects the probabilistic input: events of probability tending to `1`
on which the interpolated exponents are bounded, Lipschitz in space, Lipschitz in time up to
vanishing errors, close to the initial value at time `0`, and whose uniform limit points along
the events are viscosity solutions. From it, by compactness and uniqueness, a Lipschitz
viscosity solution exists and the interpolated exponents converge to it uniformly on the good
events, hence in probability for the path distance.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory Filter Topology Set
open MathlibExt.Analysis.ViscositySolution
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Assembly

/-- The pathwise estimates on good events: the probabilistic input of the proof. -/
def PathwiseControl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ)
    (b d p : Trait → ℝ) (G : ℝ → ℝ) (β₀ : C(Trait, ℝ)) (B : ℕ → Ω → ℝ → C(Trait, ℝ)) :
    Prop :=
  ∃ (Gd : ℕ → Set Ω) (L M : ℝ) (r : ℕ → ℝ), 0 ≤ L ∧ Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun k => P (Gd k)ᶜ) atTop (𝓝 0) ∧
    (∀ k, ∀ ω ∈ Gd k, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |B k ω t x| ≤ M) ∧
    (∀ k, ∀ ω ∈ Gd k, ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, |B k ω t x - B k ω t y| ≤ L * dist x y) ∧
    (∀ k, ∀ ω ∈ Gd k, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      |B k ω t x - B k ω s x| ≤ L * |t - s| + r k) ∧
    (∀ k, ∀ ω ∈ Gd k, ∀ x, |B k ω 0 x - β₀ x| ≤ r k) ∧
    (∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ω : ℕ → Ω, (∀ j, ω j ∈ Gd (ψ j)) →
      ∀ f : C(Icc (0 : ℝ) T, C(Trait, ℝ)),
        (∀ ε > 0, ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T, ∀ x, |B (ψ j) (ω j) t x - f t x| < ε) →
        IsViscositySolution (hamiltonian b d p G) {z | z.1 ∈ Ioo 0 T} (liftPath T f))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {b d p : Trait → ℝ}
  {G : ℝ → ℝ} {β₀ : C(Trait, ℝ)} {B : ℕ → Ω → ℝ → C(Trait, ℝ)}

/-- Two separate Lipschitz bounds give a joint one. -/
theorem lipschitz_of_sep {L : ℝ} (hL : 0 ≤ L) (g : Icc (0 : ℝ) T × Trait → ℝ)
    (hx : ∀ t : Icc (0 : ℝ) T, ∀ x y : Trait, |g (t, x) - g (t, y)| ≤ L * dist x y)
    (ht : ∀ s t : Icc (0 : ℝ) T, ∀ x : Trait, |g (t, x) - g (s, x)| ≤ L * dist t s) :
    LipschitzWith ⟨2 * L, by positivity⟩ g := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  have hzw1 : dist z.1 w.1 ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hzw2 : dist z.2 w.2 ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_right _ _
  have a1 := abs_le.mp (ht w.1 z.1 z.2)
  have a2 := abs_le.mp (hx w.1 z.2 w.2)
  rw [Real.dist_eq]
  change |g (z.1, z.2) - g (w.1, w.2)| ≤ (2 * L) * dist z w
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hzw1 hL, mul_le_mul_of_nonneg_left hzw2 hL]

/-- **A limit point of good paths is a limit solution.** -/
theorem exists_limit (hT : 0 < T) (hPC : PathwiseControl P T b d p G β₀ B)
    {Gd : ℕ → Set Ω} {L M : ℝ} {r : ℕ → ℝ} (hL : 0 ≤ L) (hr : Tendsto r atTop (𝓝 0))
    (hM : ∀ k, ∀ ω ∈ Gd k, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |B k ω t x| ≤ M)
    (hLx : ∀ k, ∀ ω ∈ Gd k, ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, |B k ω t x - B k ω t y| ≤ L * dist x y)
    (hLt : ∀ k, ∀ ω ∈ Gd k, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      |B k ω t x - B k ω s x| ≤ L * |t - s| + r k)
    (h0 : ∀ k, ∀ ω ∈ Gd k, ∀ x, |B k ω 0 x - β₀ x| ≤ r k)
    (hid : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ω : ℕ → Ω, (∀ j, ω j ∈ Gd (ψ j)) →
      ∀ f : C(Icc (0 : ℝ) T, C(Trait, ℝ)),
        (∀ ε > 0, ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T, ∀ x, |B (ψ j) (ω j) t x - f t x| < ε) →
        IsViscositySolution (hamiltonian b d p G) {z | z.1 ∈ Ioo 0 T} (liftPath T f))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (ω : ℕ → Ω) (hω : ∀ j, ω j ∈ Gd (ψ j)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ f : C(Icc (0 : ℝ) T, C(Trait, ℝ)),
      IsLimitSolution T hT b d p G β₀ f ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T, ∀ x,
        |B (ψ (χ j)) (ω (χ j)) t x - f t x| < ε := by
  have _ := hPC
  set F : ℕ → Icc (0 : ℝ) T × Trait → ℝ := fun j z => B (ψ j) (ω j) z.1 z.2 with hF
  have hrψ : Tendsto (fun j => r (ψ j)) atTop (𝓝 0) := hr.comp hψ.tendsto_atTop
  obtain ⟨χ, hχ, g, hconv, -, hgx, hgt⟩ := Compactness.exists_subseq_tendsto hT.le F hL
    (fun j => r (ψ j)) hrψ (fun j z => hM _ _ (hω j) z.1 z.1.2 z.2)
    (fun j t x y => hLx _ _ (hω j) t t.2 x y)
    (fun j s t x => by
      have := hLt _ _ (hω j) s s.2 t t.2 x
      rwa [Subtype.dist_eq, Real.dist_eq])
  set f : C(Icc (0 : ℝ) T, C(Trait, ℝ)) := ContinuousMap.curry g.toContinuousMap with hf
  have hfg : ∀ t x, f t x = g (t, x) := fun t x => rfl
  have hfconv : ∀ ε > 0, ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T, ∀ x,
      |B (ψ (χ j)) (ω (χ j)) t x - f t x| < ε := by
    intro ε hε
    filter_upwards [hconv ε hε] with j hj t x
    exact hj (t, x)
  refine ⟨χ, hχ, f, ⟨?_, ?_, ?_⟩, hfconv⟩
  · ext x
    rw [hfg]
    refine eq_of_abs_sub_le_all ?_
    intro ε hε
    have hrχ : Tendsto (fun j => r (ψ (χ j))) atTop (𝓝 0) := hrψ.comp hχ.tendsto_atTop
    obtain ⟨j, hj1, hj2⟩ := ((hconv (ε / 2) (half_pos hε)).and
      ((Metric.tendsto_nhds.1 hrχ) (ε / 2) (half_pos hε))).exists
    have a := hj1 (⟨0, le_rfl, hT.le⟩, x)
    have c := h0 _ _ (hω (χ j)) x
    rw [Real.dist_eq, sub_zero] at hj2
    simp only [hF] at a
    have habs := (le_abs_self (r (ψ (χ j)))).trans_lt hj2
    rw [abs_lt] at a
    rw [abs_le] at c ⊢
    constructor <;> linarith
  · exact ⟨_, lipschitz_of_sep hL g hgx hgt⟩
  · exact hid (ψ ∘ χ) (hψ.comp hχ) (ω ∘ χ) (fun j => hω (χ j)) f hfconv

/-- **Existence of the limit solution.** -/
theorem exists_isLimitSolution (hT : 0 < T) [IsProbabilityMeasure P]
    (hPC : PathwiseControl P T b d p G β₀ B) :
    ∃ β : C(Icc (0 : ℝ) T, C(Trait, ℝ)), IsLimitSolution T hT b d p G β₀ β := by
  obtain ⟨Gd, L, M, r, hL, hr, hP, hM, hLx, hLt, h0, hid⟩ := hPC
  have hne : ∀ᶠ k in atTop, (Gd k).Nonempty := by
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hP) (1 / 2) (by norm_num)] with k hk
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, compl_empty, measure_univ] at hk
    exact absurd hk (by norm_num)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hne
  choose ω hω using fun j : ℕ => hk₀ (k₀ + j) (Nat.le_add_right _ _)
  obtain ⟨χ, -, f, hf, -⟩ := exists_limit hT ⟨Gd, L, M, r, hL, hr, hP, hM, hLx, hLt, h0, hid⟩
    hL hr hM hLx hLt h0 hid (fun j => k₀ + j) (fun a b hab => by simpa using hab) ω hω
  exact ⟨f, hf⟩

/-- **Uniform convergence on the good events.** -/
theorem eventually_uniform (hT : 0 < T) (hPC : PathwiseControl P T b d p G β₀ B)
    (hcoeff : (∃ L : ℝ≥0, LipschitzWith L b) ∧
      (∃ L : ℝ≥0, LipschitzWith L d) ∧ (∃ L : ℝ≥0, LipschitzWith L p))
    (hG0 : ∀ h, 0 ≤ G h)
    (hmoments : ∀ a : ℝ, 0 ≤ a → Integrable (fun h => G h * Real.exp (a * |h|)))
    {β : C(Icc (0 : ℝ) T, C(Trait, ℝ))} (hβ : IsLimitSolution T hT b d p G β₀ β) :
    ∃ Gd : ℕ → Set Ω, Tendsto (fun k => P (Gd k)ᶜ) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ ω ∈ Gd k, ∀ t : Icc (0 : ℝ) T, ∀ x,
        |B k ω t x - β t x| < ε := by
  obtain ⟨Gd, L, M, r, hL, hr, hP, hM, hLx, hLt, h0, hid⟩ := hPC
  refine ⟨Gd, hP, fun ε hε => ?_⟩
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hcon
  have hbad : ∀ j, ∃ ω ∈ Gd (ψ j), ∃ t : Icc (0 : ℝ) T, ∃ x, ε ≤ |B (ψ j) ω t x - β t x| := by
    intro j
    have := hψP j
    push Not at this
    exact this
  choose ω hω t x hx using hbad
  obtain ⟨χ, -, f, hf, hconv⟩ := exists_limit hT ⟨Gd, L, M, r, hL, hr, hP, hM, hLx, hLt, h0, hid⟩
    hL hr hM hLx hLt h0 hid ψ hψ ω hω
  have hfβ := Uniqueness.isLimitSolution_unique hT b d p G hcoeff hG0 hmoments hβ hf
  rw [hfβ] at hconv
  obtain ⟨j, hj⟩ := (hconv ε hε).exists
  have := hj (t (χ j)) (x (χ j))
  have := hx (χ j)
  linarith

/-- **Convergence in probability for the path distance.** -/
theorem tendsto_measure_pathEDist (hT : 0 < T) (hPC : PathwiseControl P T b d p G β₀ B)
    (hcoeff : (∃ L : ℝ≥0, LipschitzWith L b) ∧
      (∃ L : ℝ≥0, LipschitzWith L d) ∧ (∃ L : ℝ≥0, LipschitzWith L p))
    (hG0 : ∀ h, 0 ≤ G h)
    (hmoments : ∀ a : ℝ, 0 ≤ a → Integrable (fun h => G h * Real.exp (a * |h|)))
    {β : C(Icc (0 : ℝ) T, C(Trait, ℝ))} (hβ : IsLimitSolution T hT b d p G β₀ β) :
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto
      (fun k => P {ω | ε ≤ pathEDist T (fun t => B k ω t) β}) atTop (𝓝 0) := by
  obtain ⟨Gd, hP, hunif⟩ := eventually_uniform hT hPC hcoeff hG0 hmoments hβ
  intro ε hε
  obtain ⟨ε', hε'0, hε'pos, hε'lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hε' : 0 < ε' := by
    rcases eq_or_lt_of_le hε'0 with h | h
    · rw [← h, ENNReal.ofReal_zero] at hε'pos; exact absurd hε'pos (lt_irrefl 0)
    · exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hunif (ε' / 2) (half_pos hε')] with k hk
  refine measure_mono fun ω hω => ?_
  by_contra hωG
  have hωG' : ω ∈ Gd k := by simpa using hωG
  have hle : pathEDist T (fun t => B k ω t) β ≤ ENNReal.ofReal (ε' / 2) := by
    unfold pathEDist
    refine iInf_le_of_le (OrderIso.refl _) ?_
    refine max_le ?_ ?_
    · refine iSup_le fun t => ?_
      simp
    · refine iSup_le fun t => ?_
      simp only [OrderIso.refl_apply]
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ContinuousMap.dist_le (by positivity)]
      intro x
      rw [Real.dist_eq]
      exact (hk ω hωG' t x).le
  have hlt : ENNReal.ofReal (ε' / 2) < ε :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hε'lt
  exact absurd ((show ε ≤ _ from hω).trans hle) (not_le.mpr hlt)

end Assembly

end WantedExt.Biology.HamiltonJacobiLimitWanted
