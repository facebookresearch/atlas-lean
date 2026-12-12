/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
import MathlibExt.Probability.CramerDecomposition
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-!
# Raikov's decomposition theorem for counts

If independent counts add to a Poisson variable, each summand is Poisson. Normalizing their
probability generating functions by their positive constant terms leaves two entire factors of
an exponential. The coefficient of degree one recovers each rate.
-/

noncomputable section
open MeasureTheory Finset Complex FormalMultilinearSeries Set
open scoped NNReal ENNReal
namespace ProbabilityTheory.Raikov

private abbrev anti (n : ℕ) := Finset.HasAntidiagonal.antidiagonal n
private abbrev coeff (r : ℝ) (n : ℕ) := r ^ n / n.factorial
private abbrev series (a : ℕ → ℝ) : ℂ → ℂ := ofScalarsSum (fun n ↦ (a n : ℂ))

private lemma expseries (r : ℝ) (z : ℂ) : series (coeff r) z = Complex.exp (r * z) := by
  rw [series, ofScalars_sum_eq, Complex.exp_eq_exp_ℂ,
    ← (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq]
  congr with n; dsimp [coeff]; push_cast; rw [mul_pow]; ring

private lemma major {a : ℕ → ℝ} {r : ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, a n ≤ coeff r n)
    {s : ℝ} (hs : 0 ≤ s) : Summable (fun n ↦ a n * s ^ n) ∧
      ∑' n, a n * s ^ n ≤ Real.exp (r * s) := by
  have le (n : ℕ) : a n * s ^ n ≤ (r * s) ^ n / n.factorial := by
    rw [mul_pow]; simpa [coeff, div_mul_eq_mul_div] using
      mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hs n)
  have sum := (Real.summable_pow_div_factorial (r * s)).of_nonneg_of_le
    (fun n ↦ mul_nonneg (ha n) (pow_nonneg hs n)) le
  refine ⟨sum, (sum.tsum_le_tsum le (Real.summable_pow_div_factorial _)).trans_eq ?_⟩
  exact (NormedSpace.expSeries_div_hasSum_exp (r * s)).tsum_eq.trans
    (congrFun Real.exp_eq_exp_ℝ _).symm

private lemma norm_series {a : ℕ → ℝ} {r : ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, a n ≤ coeff r n)
    (z : ℂ) : Summable (fun n ↦ ‖(a n : ℂ) * z ^ n‖) := by
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha _)] using
    (major ha hb (norm_nonneg z)).1

private lemma entire {a : ℕ → ℝ} {r : ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, a n ≤ coeff r n) :
    Differentiable ℂ (series a) ∧
      HasFPowerSeriesAt (series a) (ofScalars ℂ (fun n ↦ (a n : ℂ))) 0 := by
  let p := ofScalars ℂ (fun n ↦ (a n : ℂ))
  have rad : p.radius = ⊤ := p.radius_eq_top_of_summable_norm fun s ↦ by
    simp only [p, ofScalars_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha _)]
    exact (major ha hb s.2).1
  have on := p.hasFPowerSeriesOnBall (by rw [rad]; simp)
  rw [rad] at on
  exact ⟨fun z ↦ (on.analyticAt_of_mem (by simp)).differentiableAt, on.hasFPowerSeriesAt⟩

private lemma factor {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (a₀ : a 0 = 1) (b₀ : b 0 = 1) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n, ∑ ij ∈ anti n, a ij.1 * b ij.2 = coeff r n) : ∀ n, a n = coeff (a 1) n := by
  have bd₁ (n : ℕ) : a n ≤ coeff r n := by
    rw [← h]; simpa [b₀] using single_le_sum (f := fun ij : ℕ × ℕ ↦ a ij.1 * b ij.2)
      (fun ij _ ↦ mul_nonneg (ha _) (hb _)) (show (n, 0) ∈ anti n by simp [anti])
  have bd₂ (n : ℕ) : b n ≤ coeff r n := by
    rw [← h]; simpa [a₀] using single_le_sum (f := fun ij : ℕ × ℕ ↦ a ij.1 * b ij.2)
      (fun ij _ ↦ mul_nonneg (ha _) (hb _)) (show (0, n) ∈ anti n by simp [anti])
  have product (z : ℂ) : series a z * series b z = Complex.exp (r * z) := by
    rw [← expseries]
    simp only [series, ofScalars_sum_eq, smul_eq_mul]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (norm_series ha bd₁ z) (norm_series hb bd₂ z)]
    apply tsum_congr; intro n; rw [← h n, Complex.ofReal_sum, sum_mul]; apply sum_congr rfl
    intro ij hij; rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hij, pow_add]; push_cast; ring
  have nz (z) : series a z ≠ 0 := left_ne_zero_of_mul ((product z).symm ▸ Complex.exp_ne_zero _)
  obtain ⟨df, an⟩ := entire ha bd₁
  have d : deriv (series a) 0 = a 1 := by simpa [ofScalars_apply_eq] using an.deriv
  have at0 : series a 0 = 1 := by simp [series, a₀]
  have shape (z : ℂ) : series a z = Complex.exp ((a 1 : ℂ) * z) := by
    rw [Complex.eq_exp_deriv_mul_of_norm_le_exp df nz at0 hr (fun z ↦ ?_) z, d]
    rw [series, ofScalars_sum_eq]
    refine (norm_tsum_le_tsum_norm (norm_series ha bd₁ z)).trans ?_
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha _)] using
      (major ha bd₁ (norm_nonneg z)).2
  have e : series a = series (coeff (a 1)) := funext fun z ↦ (shape z).trans (expseries _ z).symm
  have an' := (entire (a := coeff (a 1)) (r := a 1) (fun n ↦ by dsimp [coeff]; positivity [ha 1])
    (fun _ ↦ le_rfl)).2
  rw [← e] at an'; have eq := ofScalars_series_injective ℂ ℂ (an.eq_formalMultilinearSeries an')
  intro n; exact_mod_cast congrFun eq n

private abbrev mass (μ : Measure ℕ) (n : ℕ) := μ.real {n}

private lemma poisson_of_coeff (μ : Measure ℕ) [IsProbabilityMeasure μ] (r : ℝ≥0)
    (e : ∀ n, mass μ n = mass μ 0 * coeff r n) : μ = poissonMeasure r := by
  have sum : (∑' n, mass μ n) = 1 := by
    simpa using (integral_countable (μ := μ) (integrable_const (1 : ℝ))).symm
  have zero : mass μ 0 = Real.exp (-(r : ℝ)) := by
    rw [tsum_congr e] at sum
    change (∑' n, mass μ 0 * ((r : ℝ) ^ n / n.factorial)) = 1 at sum
    rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).tsum_eq,
      ← Real.exp_eq_exp_ℝ] at sum
    rw [Real.exp_neg]; exact (eq_div_iff (Real.exp_ne_zero _)).2 sum |>.trans (one_div _)
  apply Measure.ext_of_singleton; intro n
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1
  change mass μ n = _
  rw [poissonMeasure_real_singleton, e, zero]; dsimp [coeff]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma atoms {X Y : Ω → ℕ} (mx : Measurable X) (my : Measurable Y) (hi : IndepFun X Y P)
    (n : ℕ) :
    ∑ ij ∈ anti n, mass (P.map X) ij.1 * mass (P.map Y) ij.2 = mass (P.map (X + Y)) n := by
  let μ := P.map X; let ν := P.map Y
  have rect (ij : ℕ × ℕ) : μ.real {ij.1} * ν.real {ij.2} = (μ.prod ν).real {ij} := by
    rw [← measureReal_prod_prod, singleton_prod_singleton]
  change (∑ ij ∈ anti n, μ.real {ij.1} * ν.real {ij.2}) = _
  simp_rw [rect]; rw [sum_measureReal_singleton,
    ← hi.map_prod_eq_prod_map_map mx.aemeasurable my.aemeasurable]
  simp only [mass, measureReal_def, Measure.map_apply (mx.prodMk my) (anti n).measurableSet,
    Measure.map_apply (mx.add my) (measurableSet_singleton _)]
  congr 2; ext ω; simp [anti]

/-- **Raikov decomposition of independent counts.** If two independent natural-valued random
variables have Poisson sum of rate $r$, their laws are Poisson with rates $s,t$ adding to $r$.
Conversely those laws give the specified Poisson sum. Each component has positive mass at
zero, and its rate is its mass at one divided by its mass at zero. Zero rates are allowed.

Source: D. A. Raikov, [*On the decomposition of Gauss and Poisson laws*, §3, pp. 101–104](https://archive.org/details/izvestia-akademii-nauk-seria-matematiceskaa_1938_2_1/page/104/mode/1up),
for the unit-jump count law after centering at the first support points. The rate ratios are
explicit consequences of the Poisson masses at zero and one. -/
public theorem hasLaw_add_iff {X Y : Ω → ℕ} (mx : Measurable X) (my : Measurable Y)
    (hi : IndepFun X Y P) (r : ℝ≥0) : HasLaw (X + Y) (poissonMeasure r) P ↔
      ∃ s t : ℝ≥0, s + t = r ∧ HasLaw X (poissonMeasure s) P ∧ HasLaw Y (poissonMeasure t) P ∧
        0 < (P.map X).real {0} ∧ 0 < (P.map Y).real {0} ∧
        (s : ℝ) = (P.map X).real {1} / (P.map X).real {0} ∧
        (t : ℝ) = (P.map Y).real {1} / (P.map Y).real {0} := by
  constructor
  · intro H
    let μ := P.map X; let ν := P.map Y
    have c (n : ℕ) :
        ∑ ij ∈ anti n, mass μ ij.1 * mass ν ij.2 = Real.exp (-(r : ℝ)) * coeff r n := by
      rw [atoms mx my hi, mass, H.map_eq, poissonMeasure_real_singleton]; dsimp [coeff]; ring
    have at0 := c 0; simp only [anti, Finset.Nat.antidiagonal_zero, sum_singleton, coeff, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at at0
    have hpos : 0 < mass μ 0 * mass ν 0 := at0 ▸ Real.exp_pos _
    have hx : 0 < mass μ 0 := pos_of_mul_pos_left hpos measureReal_nonneg
    have hy : 0 < mass ν 0 := pos_of_mul_pos_right hpos measureReal_nonneg
    let a n := mass μ n / mass μ 0; let b n := mass ν n / mass ν 0
    have ha (n) : 0 ≤ a n := div_nonneg measureReal_nonneg hx.le
    have hb (n) : 0 ≤ b n := div_nonneg measureReal_nonneg hy.le
    have eq (n) : ∑ ij ∈ anti n, a ij.1 * b ij.2 = coeff r n := by
      simp only [a, b, div_mul_div_comm, ← sum_div, c, at0]; field_simp
    have swap (n) : ∑ ij ∈ anti n, b ij.1 * a ij.2 = coeff r n := by
      rw [← eq]; simpa only [anti, Prod.fst_swap, Prod.snd_swap, mul_comm] using
        (Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun ij ↦ a ij.1 * b ij.2))
    have a₀ : a 0 = 1 := div_self hx.ne'; have b₀ : b 0 = 1 := div_self hy.ne'
    have eA := factor ha hb a₀ b₀ r.2 eq; have eB := factor hb ha b₀ a₀ r.2 swap
    let s : ℝ≥0 := ⟨a 1, ha 1⟩; let t : ℝ≥0 := ⟨b 1, hb 1⟩
    have one := eq 1
    have list : anti 1 = {(0, 1), (1, 0)} := by decide
    rw [list] at one; simp [a₀, b₀, coeff] at one
    refine ⟨s, t, NNReal.eq (by change a 1 + b 1 = (r : ℝ); linarith),
      ⟨mx.aemeasurable, poisson_of_coeff μ s (fun n ↦ ?_)⟩,
      ⟨my.aemeasurable, poisson_of_coeff ν t (fun n ↦ ?_)⟩, hx, hy, rfl, rfl⟩
    · exact ((div_eq_iff hx.ne').1 (eA n)).trans (mul_comm ..)
    · exact ((div_eq_iff hy.ne').1 (eB n)).trans (mul_comm ..)
  · rintro ⟨s, t, rfl, hx, hy, _⟩; exact hi.hasLaw_add_poissonMeasure hx hy

private abbrev put (c : ℝ) (n : ℕ) : ℝ := c + n
private abbrev take (c : ℝ) (x : ℝ) : ℕ := ⌊x - c⌋₊
private lemma take_put (c : ℝ) (n : ℕ) : take c (put c n) = n := by simp [take, put]

omit [IsProbabilityMeasure P] in
private lemma unpack {Z : Ω → ℝ} {c : ℝ} {r : ℝ≥0}
    (h : HasLaw Z ((poissonMeasure r).map (put c)) P) :
    HasLaw (take c ∘ Z) (poissonMeasure r) P ∧ Z =ᵐ[P] put c ∘ (take c ∘ Z) := by
  have mt : Measurable (take c) := (measurable_id.sub_const _).nat_floor
  have mp : Measurable (put c) := measurable_of_countable _
  constructor
  · refine (show HasLaw (take c) (poissonMeasure r) ((poissonMeasure r).map (put c)) from
      ⟨mt.aemeasurable, ?_⟩).comp h
    rw [Measure.map_map mt mp, show take c ∘ put c = _root_.id from funext (take_put c),
      Measure.map_id]
  · apply (h.ae_iff (p := fun z ↦ z = put c (take c z))
      (measurableSet_setOfPred.1 (measurableSet_eq_fun measurable_id (mp.comp mt)))).2
    exact (ae_map_iff mp.aemeasurable (measurableSet_eq_fun measurable_id (mp.comp mt))).2
      (ae_of_all _ fun n ↦ by change put c n = put c (take c (put c n)); rw [take_put])

private lemma origins {X Y : Ω → ℝ} (mx : Measurable X) (my : Measurable Y) (hi : IndepFun X Y P)
    {r : ℝ≥0} {c : ℝ} (h : HasLaw (X + Y) ((poissonMeasure r).map (put c)) P) :
    ∃ a b : ℝ, a + b = c ∧ X =ᵐ[P] put a ∘ (take a ∘ X) ∧ Y =ᵐ[P] put b ∘ (take b ∘ Y) := by
  let μ := P.map X; let ν := P.map Y
  let xy (ω : Ω) := (X ω, Y ω)
  have J : HasLaw xy (μ.prod ν) P := hi.hasLaw_prod (hasLaw_map mx.aemeasurable)
    (hasLaw_map my.aemeasurable)
  let S := range (put c)
  have ms : MeasurableSet S := (countable_range _).measurableSet
  have add : HasLaw (fun p : ℝ × ℝ ↦ p.1 + p.2) ((poissonMeasure r).map (put c)) (μ.prod ν) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← J.map_eq, Measure.map_map (by fun_prop) (mx.prodMk my)]; exact h.map_eq
  have full : ∀ᵐ p ∂μ.prod ν, p.1 + p.2 ∈ S := (add.ae_iff (measurable_mem.2 ms)).2
    ((ae_map_iff (measurable_of_countable _).aemeasurable ms).2
      (ae_of_all _ (mem_range_self (f := put c))))
  have rows := Measure.ae_ae_of_ae_prod full
  have cols := (Measure.ae_ae_comm (p := fun x y ↦ x + y ∈ S)
    ((measurable_fst.add measurable_snd) ms)).1 rows
  have hits : ∃ᵐ p ∂μ.prod ν, p.1 + p.2 = c := by
    rw [frequently_ae_iff, add.measure_eq (p := (· = c)) (measurableSet_singleton _)]
    change ((poissonMeasure r).map (put c)) {c} ≠ 0
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have pre : put c ⁻¹' {c} = {0} := by ext n; simp [put]
    rw [pre, poissonMeasure_singleton]; simp [Real.exp_pos]
  have R := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae rows
  have C := (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae cols
  obtain ⟨⟨a, b⟩, ⟨ra, cb⟩, ab⟩ := ((R.and C).and_frequently hits).exists
  refine ⟨a, b, ab, ?_, ?_⟩
  · apply ae_of_ae_map mx.aemeasurable (p := fun x ↦ x = put a (take a x))
    filter_upwards [cb] with x hx; obtain ⟨n, hn⟩ := hx
    have e : put a n = x := by dsimp [put] at *; linarith
    rw [← e, take_put]
  · apply ae_of_ae_map my.aemeasurable (p := fun y ↦ y = put b (take b y))
    filter_upwards [ra] with y hy; obtain ⟨n, hn⟩ := hy
    have e : put b n = y := by dsimp [put] at *; linarith
    rw [← e, take_put]

/-- **Raikov's Poisson decomposition, with arbitrary real summands.** For independent real
random variables, the sum has the law of $c+N$, $N\sim\operatorname{Poisson}(r)$, exactly
when each summand has a shifted Poisson law. The two locations add to $c$ and the two rates
add to $r$. No lattice, positivity, moments, or lack of degeneracy is assumed of the inputs.

Sources:
- D. Raikov, [*On the decomposition of Poisson laws*, (2), pp. 9–11](https://archive.org/details/comptes-rendus-doklady-de-academie-des-sciences-de-urss_1937_14_1/page/11/mode/1up), for the centered unit-jump law, opposite locations and additive nonnegative rates.
- D. A. Raikov, [*On the decomposition of Gauss and Poisson laws*, §3, pp. 101–104](https://archive.org/details/izvestia-akademii-nauk-seria-matematiceskaa_1938_2_1/page/104/mode/1up), for the same characterization by convolution. The statement here translates the centered sum by $c$ and retains unit jump size. -/
public theorem hasLaw_add_shifted_iff {X Y : Ω → ℝ} (mx : Measurable X) (my : Measurable Y)
    (hi : IndepFun X Y P) (c : ℝ) (r : ℝ≥0) :
    HasLaw (X + Y) ((poissonMeasure r).map (fun n : ℕ ↦ c + n)) P ↔ ∃ (a b : ℝ) (s t : ℝ≥0),
      a + b = c ∧ s + t = r ∧ HasLaw X ((poissonMeasure s).map (fun n : ℕ ↦ a + n)) P ∧
        HasLaw Y ((poissonMeasure t).map (fun n : ℕ ↦ b + n)) P := by
  have mt (a : ℝ) : Measurable (take a) := (measurable_id.sub_const _).nat_floor
  have liftSum {a b : ℝ} (ab : a + b = c) (hx : X =ᵐ[P] put a ∘ (take a ∘ X))
      (hy : Y =ᵐ[P] put b ∘ (take b ∘ Y)) :
      X + Y =ᵐ[P] put c ∘ ((take a ∘ X) + (take b ∘ Y)) := by
    filter_upwards [hx, hy] with ω h₁ h₂
    change X ω + Y ω = c + ((take a (X ω) + take b (Y ω) : ℕ) : ℝ)
    push_cast; change X ω = a + (take a (X ω) : ℝ) at h₁
    change Y ω = b + (take b (Y ω) : ℝ) at h₂; linarith
  constructor
  · intro h; obtain ⟨a, b, ab, hx, hy⟩ := origins mx my hi h
    have sum := liftSum ab hx hy
    have hl : HasLaw ((take a ∘ X) + (take b ∘ Y)) (poissonMeasure r) P :=
      (unpack h).1.congr (sum.mono fun ω he ↦ by
        change _ = take c ((X + Y) ω); rw [he]; exact (take_put c _).symm)
    obtain ⟨s, t, st, hs, ht, _⟩ := (hasLaw_add_iff ((mt a).comp mx) ((mt b).comp my)
      (hi.comp (mt a) (mt b)) r).1 hl
    refine ⟨a, b, s, t, ab, st, ?_, ?_⟩
    · exact ((hasLaw_map (P := poissonMeasure s) (X := put a) .of_discrete).comp hs).congr hx
    · exact ((hasLaw_map (P := poissonMeasure t) (X := put b) .of_discrete).comp ht).congr hy
  · rintro ⟨a, b, s, t, ab, rfl, hx, hy⟩
    obtain ⟨hs, h₁⟩ := unpack hx; obtain ⟨ht, h₂⟩ := unpack hy
    have sum := (hi.comp (mt a) (mt b)).hasLaw_add_poissonMeasure hs ht
    exact ((hasLaw_map (P := poissonMeasure (s + t)) (X := put c) .of_discrete).comp sum).congr
      (liftSum ab h₁ h₂)

end ProbabilityTheory.Raikov
