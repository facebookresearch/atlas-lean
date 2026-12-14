/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Preprocessing
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral

/-! # Objective loss of the preprocessing step (JQ §5.2, Lemmas 14–15)

Let `Dᵢ` be the virtual-value distribution functions of an instance of Program (P1) in Jin, Lu,
Qi, Tang and Xiao (arXiv:1811.00763v1) and `G = 1 - ∏ Dᵢ`, so that the objective is
`2 + ∫₁^∞ G`. For a precision `ε ∈ (0, 1)`, Algorithm 1 (line 2) replaces `Dᵢ(x)` by
`Dᵢ((1 + ε) x)` on `(1, u*]`, `u* = R⁻¹(ε)`, and by `1` above `u*`, so the new objective is
`2 + ∫_{(1, u*]} G((1 + ε) x) dx`. `preprocessing_loss_le` shows that the objective drops by at
most `5ε`, as in §5.2. The paper's distribution functions follow its left-continuous convention
`F(p) = P[v < p]` (§2.1, footnote 5). The results here hold for any monotone `Dᵢ` with values in
`[0, 1]`, and changing `Dᵢ` at countably many points, for instance passing to the right-continuous
representative, does not change the integrals.

* `integral_sub_integral_dilate_le` (Lemma 14, dilation part): for an antitone integrable `G`,
  dilating by `1 + ε` loses at most `ε / (1 + ε) · ∫₀^∞ G` on `(1, ∞)`. The bound is attained,
  for instance by the objective of one triangular buyer (see the tests).
* `integral_tail_le_two_mul` (Lemma 15): the objective above `u*` is at most `2ε`.
* `preprocessing_loss_le`: the total loss is at most `5ε`.

The paper finishes Lemma 14 by bounding `∫₀^∞ G` through a bound on optimal revenue from Alaei et
al. That step is not used here. Instead `∫₀^∞ G ≤ 2 + (16/9 - 1) = 25/9` is derived from the
instance: `G ≤ 1` on `(0, 2]`, `G ≤ ∑ (1 - Dᵢ)`, the tail bound `∫₂^∞ (1 - Dᵢ) ≤ aᵢ` and
constraint (C2) at `2`, `∑ ln(1 + aᵢ) ≤ R(2) = 2 ln(4/3)`. The loss is then at most
`(25/9) ε + 2ε < 5ε`.

The tail bounds `∫ₓ^∞ (1 - Dᵢ) ≤ aᵢ` at `x = 2` and `x = u*` are premises. In the paper they are
Lemma 30 (Appendix E.2) with `aᵢ = x (1 - Fᵢ(x)) / Fᵢ(x)`, and the potential premises are
constraint (C2) of the input instance at `2` and at `u*`, where `R(u*) = ε`. Neither is proved
here for a (P1)-feasible instance.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant

variable {ι : Type*}

-- Apply the existing union bound to the complementary event probabilities.
private theorem product_tail_le (s : Finset ι) {z : ι → ℝ}
    (hz : ∀ i ∈ s, z i ∈ Icc (0 : ℝ) 1) : 1 - ∏ i ∈ s, z i ≤ ∑ i ∈ s, (1 - z i) := by
  have hcancel (i : ι) : 1 - (1 - z i) = z i := by ring
  simpa only [hcancel] using SingleItemPricing.one_sub_prod_one_sub_le_sum s
    (t := fun i => 1 - z i) (fun i hi => sub_nonneg.mpr (hz i hi).2)
    (fun i hi => sub_le_self _ (hz i hi).1)

/-! ### Lemma 14: dilation of prices by `1 + ε` -/

/-- **Lemma 14, dilation part.** Let `G` be antitone and integrable on `(0, ∞)` and `ε > 0`. Then
dilating the argument by `1 + ε` lowers the integral over `(1, ∞)` by at most `ε / (1 + ε)` times
the integral over `(0, ∞)`:
`∫₁^∞ G(x) dx - ∫₁^∞ G((1 + ε) x) dx ≤ ε / (1 + ε) · ∫₀^∞ G(x) dx`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), Lemma 14 (§5.2, proof in Appendix E.2), for `G = 1 - ∏ Dᵢ`; the paper then
bounds `∫₀^∞ G` by a revenue bound to state `≤ 3ε`, which is not part of this theorem. -/
theorem integral_sub_integral_dilate_le {G : ℝ → ℝ} (hG : AntitoneOn G (Ioi 0))
    (hGi : IntegrableOn G (Ioi 0)) {ε : ℝ} (hε : 0 < ε) :
    (∫ x in Ioi (1 : ℝ), G x) - ∫ x in Ioi (1 : ℝ), G ((1 + ε) * x) ≤
      ε / (1 + ε) * ∫ x in Ioi (0 : ℝ), G x := by
  set c : ℝ := 1 + ε with hc
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  -- split `(0, ∞)` at `1` and at `c`
  have hsplit (a : ℝ) (ha : 0 ≤ a) :
      ∫ x in Ioi (0 : ℝ), G x = (∫ x in Ioc 0 a, G x) + ∫ x in Ioi a, G x := by
    have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) :=
      Set.disjoint_left.2 fun x hx hx' => (not_lt.2 (mem_Ioc.1 hx).2) hx'
    rw [← Ioc_union_Ioi_eq_Ioi ha, setIntegral_union hdisj measurableSet_Ioi
      (hGi.mono_set Ioc_subset_Ioi_self) (hGi.mono_set (Ioi_subset_Ioi ha))]
  have hdil : ∫ x in Ioi (1 : ℝ), G (c * x) = c⁻¹ * ∫ x in Ioi c, G x := by
    rw [integral_comp_mul_left_Ioi G 1 hc0, mul_one, smul_eq_mul]
  -- on `(0, 1]`, `G(c x) ≤ G(x)`
  have hint01 : ∫ x in Ioc 0 1, G (c * x) ≤ ∫ x in Ioc 0 1, G x := by
    refine setIntegral_mono_on ?_ (hGi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      (fun x (hx : x ∈ Ioc (0 : ℝ) 1) =>
        hG hx.1 (show (0 : ℝ) < c * x by nlinarith [hx.1]) (by nlinarith [hx.1]))
    have : IntegrableOn (fun x => G (c * x)) (Ioc 0 1) := by
      have h := (hGi.mono_set (show Ioc 0 c ⊆ Ioi 0 from Ioc_subset_Ioi_self))
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hi : IntervalIntegrable G volume 0 c := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le]
        exact h
      have := hi.comp_mul_left (c := c)
      rwa [zero_div, div_self hc0.ne'] at this
    exact this
  have hscale : ∫ x in Ioc 0 1, G (c * x) = c⁻¹ * ∫ x in Ioc 0 c, G x := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_mul_left G
      hc0.ne', mul_zero, mul_one, intervalIntegral.integral_of_le hc0.le, smul_eq_mul]
  have h0 := hsplit 1 zero_le_one
  have hcs := hsplit c hc0.le
  rw [hdil]
  rw [hscale] at hint01
  have e : ε / c = 1 - c⁻¹ := by
    rw [hc]; field_simp; ring
  rw [e]
  have hinv : 0 < c⁻¹ := inv_pos.2 hc0
  nlinarith

/-! ### Lemma 15: the tail above `u*` -/

/-- `z ≤ 2 log(1 + z)` for `z ∈ [0, 2]`, from Mathlib's `2z / (z + 2) ≤ log(1 + z)`. -/
private theorem le_two_mul_log_one_add {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z ≤ 2) :
    z ≤ 2 * Real.log (1 + z) := by
  have h := Real.le_log_one_add_of_nonneg hz0
  have h2 : 0 < z + 2 := by linarith
  have : z ≤ 2 * (2 * z / (z + 2)) := by
    rw [mul_div_assoc', le_div_iff₀ h2]
    nlinarith
  linarith

/-- **Lemma 15, tail bound.** Let finitely many functions `Dᵢ` take values in `[0, 1]`, with
`1 - Dᵢ` integrable on `(u, ∞)` and `∫_u^∞ (1 - Dᵢ) ≤ aᵢ` for some `aᵢ ≥ 0`. If
`∑ ln(1 + aᵢ) ≤ ε` and `ε ≤ 1`, then `∫_u^∞ (1 - ∏ Dᵢ) ≤ 2ε`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), Lemma 15 (§5.2; proof in Appendix E.2). In a feasible input of (P1),
`Dᵢ` is buyer `i`'s virtual-value CDF and `Fᵢ` its value CDF. For `u = u* = R⁻¹(ε)`, Lemma 30
supplies the allowance `aᵢ = cᵢ(u*)`, where `cᵢ(p) = p (1 - Fᵢ(p)) / Fᵢ(p)`. The log bound is
(C2) at `u*`. Here any functions and allowances satisfying the stated hypotheses suffice. -/
theorem integral_tail_le_two_mul (s : Finset ι) {D : ι → ℝ → ℝ} {a : ι → ℝ}
    {u ε : ℝ} (hD : ∀ i ∈ s, ∀ x, D i x ∈ Icc (0 : ℝ) 1)
    (hint : ∀ i ∈ s, IntegrableOn (fun x => 1 - D i x) (Ioi u))
    (h30 : ∀ i ∈ s, ∫ x in Ioi u, (1 - D i x) ≤ a i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hpot : ∑ i ∈ s, Real.log (1 + a i) ≤ ε) (hε : ε ≤ 1) :
    ∫ x in Ioi u, (1 - ∏ i ∈ s, D i x) ≤ 2 * ε := by
  have hlog0 : ∀ i ∈ s, 0 ≤ Real.log (1 + a i) := fun i hi =>
    Real.log_nonneg (by linarith [ha i hi])
  have ha2 : ∀ i ∈ s, a i ≤ 2 := by
    intro i hi
    have h1 : Real.log (1 + a i) ≤ 1 :=
      ((Finset.single_le_sum hlog0 hi).trans hpot).trans hε
    have h2 := (Real.le_log_one_add_of_nonneg (ha i hi)).trans h1
    rw [div_le_one (by linarith [ha i hi])] at h2
    linarith
  calc ∫ x in Ioi u, (1 - ∏ i ∈ s, D i x)
      ≤ ∫ x in Ioi u, ∑ i ∈ s, (1 - D i x) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
          (integrable_finsetSum _ hint) (ae_of_all _ fun x =>
            product_tail_le s fun i hi => hD i hi x)
        have : ∏ i ∈ s, D i x ≤ 1 :=
          Finset.prod_le_one₀ (fun i hi => (hD i hi x).1) (fun i hi => (hD i hi x).2)
        simp only [Pi.zero_apply]
        linarith
    _ = ∑ i ∈ s, ∫ x in Ioi u, (1 - D i x) := integral_finsetSum _ hint
    _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum h30
    _ ≤ ∑ i ∈ s, 2 * Real.log (1 + a i) :=
        Finset.sum_le_sum fun i hi => le_two_mul_log_one_add (ha i hi) (ha2 i hi)
    _ = 2 * ∑ i ∈ s, Real.log (1 + a i) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ε := by linarith

/-! ### The objective of the input instance -/

/-- `∑ aᵢ ≤ ∏ (1 + aᵢ) - 1` for `aᵢ ≥ 0`. -/
private theorem sum_le_prod_one_add_sub_one (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have ih' := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hP : 1 ≤ ∏ i ∈ s, (1 + a i) := by
      have := Finset.prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ)) (g := fun i => 1 + a i)
        (fun _ _ => zero_le_one) (fun i hi => by linarith [ha i (Finset.mem_insert_of_mem hi)])
      simpa using this
    have hj0 := ha j (Finset.mem_insert_self j s)
    nlinarith

/-- If `∫_x^∞ (1 - Dᵢ) ≤ aᵢ` and `∑ ln(1 + aᵢ) ≤ B`, then `∫_x^∞ (1 - ∏ Dᵢ) ≤ e^B - 1`. -/
private theorem integral_tail_le_exp_sub_one (s : Finset ι) {D : ι → ℝ → ℝ} {a : ι → ℝ}
    {x B : ℝ} (hD : ∀ i ∈ s, ∀ y, D i y ∈ Icc (0 : ℝ) 1)
    (hint : ∀ i ∈ s, IntegrableOn (fun y => 1 - D i y) (Ioi x))
    (h30 : ∀ i ∈ s, ∫ y in Ioi x, (1 - D i y) ≤ a i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hpot : ∑ i ∈ s, Real.log (1 + a i) ≤ B) :
    ∫ y in Ioi x, (1 - ∏ i ∈ s, D i y) ≤ Real.exp B - 1 := by
  have hexp : ∏ i ∈ s, (1 + a i) = Real.exp (∑ i ∈ s, Real.log (1 + a i)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i hi => (Real.exp_log (by linarith [ha i hi])).symm
  calc ∫ y in Ioi x, (1 - ∏ i ∈ s, D i y)
      ≤ ∫ y in Ioi x, ∑ i ∈ s, (1 - D i y) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) (integrable_finsetSum _ hint)
          (ae_of_all _ fun y => product_tail_le s fun i hi => hD i hi y)
        have : ∏ i ∈ s, D i y ≤ 1 :=
          Finset.prod_le_one₀ (fun i hi => (hD i hi y).1) (fun i hi => (hD i hi y).2)
        simp only [Pi.zero_apply]
        linarith
    _ = ∑ i ∈ s, ∫ y in Ioi x, (1 - D i y) := integral_finsetSum _ hint
    _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum h30
    _ ≤ ∏ i ∈ s, (1 + a i) - 1 := sum_le_prod_one_add_sub_one s ha
    _ ≤ Real.exp B - 1 := by
        rw [hexp]
        linarith [Real.exp_le_exp.2 hpot]

/-- `R(2) = 2 ln(4/3)`, so `e^{R(2)} = 16/9`. -/
private theorem exp_R_two : Real.exp (R 2) = 16 / 9 := by
  have h : R 2 = 2 * Real.log (4 / 3) := by
    rw [R]; norm_num
  rw [h, ← Real.log_rpow (by norm_num), Real.exp_log (by norm_num)]
  norm_num

private lemma prod_mem {s : Finset ι} {D : ι → ℝ → ℝ} (hD : ∀ i ∈ s, ∀ y, D i y ∈ Icc (0 : ℝ) 1)
    (y : ℝ) : ∏ i ∈ s, D i y ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i hi => (hD i hi y).1,
    Finset.prod_le_one₀ (fun i hi => (hD i hi y).1) (fun i hi => (hD i hi y).2)⟩

/-- **The objective integrand is antitone.** If finitely many functions `Dᵢ` are monotone with
values in `[0, 1]` (for instance distribution functions), then `x ↦ 1 - ∏ Dᵢ(x)` is antitone. -/
theorem antitone_virtualObjective {s : Finset ι} {D : ι → ℝ → ℝ}
    (hD : ∀ i ∈ s, ∀ y, D i y ∈ Icc (0 : ℝ) 1) (hmono : ∀ i ∈ s, Monotone (D i)) :
    Antitone fun y => 1 - ∏ i ∈ s, D i y := fun x y hxy => by
  have := Finset.prod_le_prod₀ (fun i hi => (hD i hi x).1) (fun i hi => hmono i hi hxy)
  simp only
  linarith

/-- The objective integrand is integrable on `(0, ∞)` with integral at most `25/9`, from the
tail bound at `2` (`h30₂`) and the potential bound at `2` (`hpot₂`). -/
private theorem integral_virtualObjective_le (s : Finset ι) {D : ι → ℝ → ℝ} {a : ι → ℝ}
    (hD : ∀ i ∈ s, ∀ y, D i y ∈ Icc (0 : ℝ) 1) (hmeas : ∀ i ∈ s, Measurable (D i))
    (hint : ∀ i ∈ s, IntegrableOn (fun y => 1 - D i y) (Ioi 2))
    (h30₂ : ∀ i ∈ s, ∫ y in Ioi 2, (1 - D i y) ≤ a i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hpot₂ : ∑ i ∈ s, Real.log (1 + a i) ≤ R 2) :
    IntegrableOn (fun y => 1 - ∏ i ∈ s, D i y) (Ioi 0) ∧
      ∫ y in Ioi 0, (1 - ∏ i ∈ s, D i y) ≤ 25 / 9 := by
  set G : ℝ → ℝ := fun y => 1 - ∏ i ∈ s, D i y with hG
  have hGm : Measurable G := measurable_const.sub (Finset.measurable_prod _ fun i hi => hmeas i hi)
  have hG01 : ∀ y, G y ∈ Icc (0 : ℝ) 1 := fun y => by
    have := prod_mem hD y; simp only [hG]; constructor <;> linarith [this.1, this.2]
  have hint02 : IntegrableOn G (Ioc 0 2) :=
    Measure.integrableOn_of_bounded (by simp [Real.volume_Ioc]) hGm.aestronglyMeasurable
      (M := 1) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (hG01 y).1]; exact (hG01 y).2)
  have hint2 : IntegrableOn G (Ioi 2) := by
    refine (integrable_finsetSum _ hint).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (hG01 y).1]
    exact product_tail_le s fun i hi => hD i hi y
  have hint0 : IntegrableOn G (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 2 by norm_num)]
    exact hint02.union hint2
  refine ⟨hint0, ?_⟩
  have hdisj : Disjoint (Ioc (0 : ℝ) 2) (Ioi 2) :=
    Set.disjoint_left.2 fun x hx hx' => (not_lt.2 (mem_Ioc.1 hx).2) hx'
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 2 by norm_num),
    setIntegral_union hdisj measurableSet_Ioi hint02 hint2]
  have h1 : ∫ y in Ioc 0 2, G y ≤ 2 := by
    calc ∫ y in Ioc 0 2, G y ≤ ∫ _y in Ioc (0 : ℝ) 2, (1 : ℝ) :=
          setIntegral_mono_on hint02 (integrableOn_const (by simp [Real.volume_Ioc]) (by simp))
            measurableSet_Ioc fun y _ => (hG01 y).2
      _ = 2 := by simp
  have h2 := integral_tail_le_exp_sub_one s hD hint h30₂ ha hpot₂
  rw [exp_R_two] at h2
  have h2' : ∫ y in Ioi 2, G y ≤ 16 / 9 - 1 := h2
  linarith

/-- **Near-optimality of preprocessing.** Let `0 < ε < 1` and `u* = R⁻¹(ε)`, and let finitely many
functions `Dᵢ` be monotone with values in `[0, 1]`, with objective integrand `G = 1 - ∏ Dᵢ`.
Assume, for allowances `aᵢ` and nonnegative `bᵢ`:

* `1 - Dᵢ` is integrable on `(2, ∞)` and on `(u*, ∞)`;
* the tail bounds `∫₂^∞ (1 - Dᵢ) ≤ aᵢ` and `∫_{u*}^∞ (1 - Dᵢ) ≤ bᵢ`;
* the potential bounds `∑ ln(1 + aᵢ) ≤ R(2)` and `∑ ln(1 + bᵢ) ≤ ε`.

The tail bound at `2` implies `aᵢ ≥ 0` for each index in the finite family.

Then dilating by `1 + ε` and cutting at `u*` lowers the objective by at most `5ε`:
`∫₁^∞ G(x) dx - ∫_{(1, u*]} G((1 + ε) x) dx ≤ 5ε`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §5.2, Near-optimality, and Appendix E.2, Lemmas 14 and 15. In a
feasible input of (P1), `Dᵢ` is buyer `i`'s virtual-value CDF and `Fᵢ` its value CDF. Set
`cᵢ(p) = p (1 - Fᵢ(p)) / Fᵢ(p)`. Lemma 30 supplies `aᵢ = cᵢ(2)` and `bᵢ = cᵢ(u*)`, with
`u* = R⁻¹(ε)`; the two log bounds are (C2) at `2` and `u*`. Here the functions and allowances
need only satisfy the stated hypotheses. The paper bounds `∫₀^∞ G` via a revenue bound rather
than the tail bound at `2`. -/
theorem preprocessing_loss_le (s : Finset ι) {D : ι → ℝ → ℝ} {a b : ι → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hD : ∀ i ∈ s, ∀ y, D i y ∈ Icc (0 : ℝ) 1)
    (hmono : ∀ i ∈ s, Monotone (D i))
    (hint₂ : ∀ i ∈ s, IntegrableOn (fun y => 1 - D i y) (Ioi 2))
    (h30₂ : ∀ i ∈ s, ∫ y in Ioi 2, (1 - D i y) ≤ a i)
    (hpot₂ : ∑ i ∈ s, Real.log (1 + a i) ≤ R 2)
    (hintu : ∀ i ∈ s, IntegrableOn (fun y => 1 - D i y) (Ioi (Rinv ε)))
    (h30u : ∀ i ∈ s, ∫ y in Ioi (Rinv ε), (1 - D i y) ≤ b i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hpotu : ∑ i ∈ s, Real.log (1 + b i) ≤ ε) :
    (∫ x in Ioi (1 : ℝ), (1 - ∏ i ∈ s, D i x)) -
      ∫ x in Ioc 1 (Rinv ε), (1 - ∏ i ∈ s, D i ((1 + ε) * x)) ≤ 5 * ε := by
  set G : ℝ → ℝ := fun y => 1 - ∏ i ∈ s, D i y with hG
  have hanti : Antitone G := antitone_virtualObjective hD hmono
  have ha (i : ι) (hi : i ∈ s) : 0 ≤ a i := by
    calc
      0 ≤ ∫ y in Ioi (2 : ℝ), (1 - D i y) :=
        setIntegral_nonneg measurableSet_Ioi fun y _ => sub_nonneg.mpr (hD i hi y).2
      _ ≤ a i := h30₂ i hi
  obtain ⟨hint0, hI⟩ := integral_virtualObjective_le s hD (fun i hi => (hmono i hi).measurable)
    hint₂ h30₂ ha hpot₂
  have hc : 0 < 1 + ε := by linarith
  have hu := one_lt_Rinv hε0
  -- the dilated objective is integrable on `(1, ∞)`
  have hdint : IntegrableOn (fun x => G ((1 + ε) * x)) (Ioi 1) := by
    rw [integrableOn_Ioi_comp_mul_left_iff G 1 hc]
    exact hint0.mono_set (Ioi_subset_Ioi (by linarith))
  -- split `(1, ∞)` at `u*`
  have hdisj : Disjoint (Ioc (1 : ℝ) (Rinv ε)) (Ioi (Rinv ε)) :=
    Set.disjoint_left.2 fun x hx hx' => (not_lt.2 (mem_Ioc.1 hx).2) hx'
  have hsplit : ∫ x in Ioi (1 : ℝ), G ((1 + ε) * x) =
      (∫ x in Ioc 1 (Rinv ε), G ((1 + ε) * x)) + ∫ x in Ioi (Rinv ε), G ((1 + ε) * x) := by
    rw [← Ioc_union_Ioi_eq_Ioi hu.le, setIntegral_union hdisj measurableSet_Ioi
      (hdint.mono_set Ioc_subset_Ioi_self) (hdint.mono_set (Ioi_subset_Ioi hu.le))]
  -- the dilated tail is at most the original tail, at most `2ε` (Lemma 15)
  have htail : ∫ x in Ioi (Rinv ε), G ((1 + ε) * x) ≤ ∫ x in Ioi (Rinv ε), G x :=
    setIntegral_mono_on (hdint.mono_set (Ioi_subset_Ioi hu.le))
      (hint0.mono_set (Ioi_subset_Ioi (by linarith))) measurableSet_Ioi
      fun x (hx : Rinv ε < x) => hanti (by nlinarith)
  have h15 := integral_tail_le_two_mul s hD hintu h30u hb hpotu hε1.le
  -- Lemma 14
  have h14 := integral_sub_integral_dilate_le (hanti.antitoneOn _) hint0 hε0
  have hfrac : ε / (1 + ε) * ∫ x in Ioi (0 : ℝ), G x ≤ 25 / 9 * ε := by
    have hI0 : 0 ≤ ∫ x in Ioi (0 : ℝ), G x := setIntegral_nonneg measurableSet_Ioi fun y _ => by
      have := prod_mem hD y; simp only [hG]; linarith [this.2]
    have : ε / (1 + ε) ≤ ε := div_le_self hε0.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hI (show 0 ≤ ε / (1 + ε) by positivity)]
  change (∫ x in Ioi (1 : ℝ), G x) - ∫ x in Ioc 1 (Rinv ε), G ((1 + ε) * x) ≤ 5 * ε
  have := hsplit
  linarith

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
