/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import MathlibExt.Probability.EfronStein
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-sample occupancy variance

Replacing one ball decreases the distinct count only when its old box is a singleton and
its new box remains occupied after the ball is removed. The replacement may not go back to
the very singleton it empties. This distinction gives a correction to the observed-mass bound.
-/

namespace ProbabilityTheory.FixedOccupancy

open Finset MeasureTheory Filter
open scoped Topology

variable {α : Type*} [DecidableEq α] {n : ℕ}

private abbrev seen (x : Fin n → α) := univ.image x
private abbrev other (x : Fin n → α) (i : Fin n) := (univ.erase i).image x

/-- **Number of occupied boxes in a fixed sample.** Count the different labels among $n$
observations. An empty sample occupies no boxes.

Source: Ben-Hamou, Boucheron and Ohannessian, *Concentration inequalities in the infinite urn
scheme for occupancy counts and the missing mass, with applications*,
[§1, pp. 2–3](https://arxiv.org/pdf/1412.8652v3#page=2). -/
@[expose] public def distinctCount (x : Fin n → α) : ℝ := (univ.image x).card

/-- **Singleton observations.** Count the coordinates whose label occurs nowhere else in
the sample. This is also the number of boxes containing exactly one observation.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§1, occupancy counts, p. 2](https://arxiv.org/pdf/1412.8652v3#page=2). -/
@[expose] public def singletonCount (x : Fin n → α) : ℝ :=
  (univ.filter fun i ↦ x i ∉ (univ.erase i).image x).card

/-- **One-coordinate replacement losses.** Sum over the singleton observations the weight of
the boxes still occupied after that observation is removed. For a probability mass function
$p$ and an independent replacement with law $p$, each such weight is the probability of
losing one occupied box. A return to the old label is not a loss. For arbitrary real weights
this is a finite sum, not necessarily an expected loss.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§7.2.1, proof of Proposition 3.1, p. 29](https://arxiv.org/pdf/1412.8652v3#page=29).
The exclusion of the old label is explicit here. -/
@[expose] public def replacementLoss (p : α → ℝ) (x : Fin n → α) : ℝ :=
  ∑ i, if x i ∉ (univ.erase i).image x then ∑ b ∈ (univ.erase i).image x, p b else 0

private lemma insert_other (x : Fin n → α) (i : Fin n) : insert (x i) (other x i) = seen x := by
  rw [← image_insert, insert_erase (mem_univ _)]

private def swapDraw (i : Fin n) (z : (Fin n → α) × α) : (Fin n → α) × α :=
  (Function.update z.1 i z.2, z.1 i)

omit [DecidableEq α] in
private lemma invol (i : Fin n) : Function.Involutive (swapDraw (α := α) i) := by
  rintro ⟨x, b⟩; ext j <;> simp [swapDraw, Function.update_idem, Function.update_eq_self]

private abbrev lose (x : Fin n → α) (i : Fin n) (b : α) : ℝ :=
  if x i ∉ other x i ∧ b ∈ other x i then 1 else 0

private lemma diff_sq (x : Fin n → α) (i : Fin n) (b : α) :
    (distinctCount x - distinctCount (Function.update x i b)) ^ 2 =
      lose x i b + lose (Function.update x i b) i (x i) := by
  have rest : other (Function.update x i b) i = other x i :=
    image_congr (fun j h ↦ Function.update_of_ne (ne_of_mem_erase h) ..)
  have e := insert_other (Function.update x i b) i
  rw [rest, Function.update_self] at e
  simp only [distinctCount, ← insert_other x i, ← e, lose, rest, Function.update_self]
  by_cases h : x i ∈ other x i <;> by_cases hb : b ∈ other x i <;>
    simp [h, hb, card_insert_of_notMem, insert_eq_of_mem]

/-- **The exact singleton-mass correction.** For any real label weights, the replacement
loss plus the total weight of singleton labels equals the singleton count times the total
weight of all observed labels. Each singleton is counted once, not once per possible
replacement. With probability weights, the correction accounts for a replacement returning
to the very singleton taken out.

Source: Ben-Hamou, Boucheron and Ohannessian, [§7.2.1, proof of Proposition 3.1, p. 29](https://arxiv.org/pdf/1412.8652v3#page=29),
for the one-ball replacement argument. Separating the old singleton gives this identity. -/
public theorem replacementLoss_add_singletonMass (p : α → ℝ) (x : Fin n → α) :
    replacementLoss p x + (∑ i ∈ univ.filter (fun i ↦ x i ∉ (univ.erase i).image x), p (x i)) =
      singletonCount x * ∑ a ∈ univ.image x, p a := by
  unfold replacementLoss singletonCount
  rw [← sum_boole (p := fun i ↦ x i ∉ other x i) (R := ℝ), sum_mul, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl; intro i _
  by_cases hi : x i ∈ other x i
  · simp [hi, other] at *
  · have e := sum_insert hi (f := p)
    rw [insert_other] at e
    change (if x i ∉ other x i then ∑ b ∈ other x i, p b else 0) +
      (if x i ∉ other x i then p (x i) else 0) =
      (if x i ∉ other x i then 1 else 0) * ∑ a ∈ seen x, p a
    simpa only [hi, not_false_eq_true, ite_true, one_mul, add_comm] using e.symm

private lemma loss_le_singletons (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (x : Fin n → α) :
    replacementLoss p x ≤ singletonCount x * ∑ a ∈ seen x, p a := by
  rw [← replacementLoss_add_singletonMass p x]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hp (x i))

private abbrev weight (p : α → ℝ) (x : Fin n → α) := ∏ j, p (x j)

omit [DecidableEq α] in
private lemma exchange (p : α → ℝ) (i : Fin n) (x : Fin n → α) (b : α) :
    weight p (Function.update x i b) * p (x i) = weight p x * p b := by
  unfold weight
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j ↦ p (x j)) (mem_univ i)]
  simp only [Function.update_self]
  have e := prod_congr (s₁ := univ.erase i) rfl
    (fun j hj ↦ congrArg p (Function.update_of_ne (ne_of_mem_erase hj) b x))
  rw [e]; ring

private lemma resample_sum [Fintype α] (p : α → ℝ) (i : Fin n) :
    ∑ x : Fin n → α, ∑ b, weight p x * p b *
      (distinctCount x - distinctCount (Function.update x i b)) ^ 2 =
      2 * ∑ x : Fin n → α, ∑ b, weight p x * p b * lose x i b := by
  let E := (invol (α := α) i).toPerm (swapDraw i)
  let g (z : (Fin n → α) × α) := weight p z.1 * p z.2 * lose z.1 i z.2
  have eq : (∑ x : Fin n → α, ∑ b, weight p x * p b * lose (Function.update x i b) i (x i)) =
      ∑ x : Fin n → α, ∑ b, weight p x * p b * lose x i b := by
    convert Equiv.sum_comp E g using 1 <;> rw [Fintype.sum_prod_type]
    · simp [E, g, swapDraw, Function.Involutive.toPerm, exchange]
  simp_rw [diff_sq, mul_add, sum_add_distrib]; rw [eq]; ring

private lemma weighted_bound [Fintype α] [Nonempty α] (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (one : ∑ a, p a = 1) (n : ℕ) :
    (∑ x : Fin n → α, weight p x *
      (distinctCount x - ∑ y : Fin n → α, weight p y * distinctCount y) ^ 2) ≤
      ∑ x : Fin n → α, weight p x * replacementLoss p x := by
  have H :=
    MathlibExt.Probability.EfronStein.efron_stein_finite_iid_general (n := n) p hp one distinctCount
  change _ ≤ 1 / 2 * ∑ i, ∑ x, ∑ b, weight p x * p b * _ at H
  simp_rw [resample_sum, ← mul_sum] at H
  rw [sum_comm (f := fun i (x : Fin n → α) ↦ ∑ b, weight p x * p b * lose x i b)] at H
  have A (x : Fin n → α) (i : Fin n) : ∑ b, weight p x * p b * lose x i b =
      weight p x * (if x i ∉ other x i then ∑ b ∈ other x i, p b else 0) := by
    by_cases h : x i ∈ other x i
    · simp [lose, h]
    · simp only [lose, h, not_false_eq_true, true_and, ite_true, mul_ite, mul_one, mul_zero]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
  simp_rw [A, ← mul_sum] at H
  exact (by simpa [replacementLoss] using H)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma joint {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] (X : Fin n → Ω → α) (hi : iIndepFun X μ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) (g : (Fin n → α) → ℝ) :
    (∫ ω, g (fun i ↦ X i ω) ∂μ) = ∑ x, weight (fun a ↦ ν.real {a}) x * g x := by
  let Y (ω : Ω) (i : Fin n) := X i ω
  have map : μ.map Y = Measure.pi (fun _ : Fin n ↦ ν) := by
    rw [hi.map_fun_eq_pi_map (fun i ↦ (hx i).measurable.aemeasurable)]; simp_rw [(hx _).map_eq]
  have hY : Measurable Y := .of_eval fun i ↦ (hx i).measurable
  rw [← integral_map hY.aemeasurable (measurable_of_countable g).aestronglyMeasurable, map,
    integral_fintype Integrable.of_finite]; simp [weight, measureReal_def, ENNReal.toReal_prod]

private lemma finite_loss [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] (X : Fin n → Ω → α) (hi : iIndepFun X μ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) :
    variance (fun ω ↦ distinctCount (fun i ↦ X i ω)) μ ≤
      ∫ ω, replacementLoss (fun a ↦ ν.real {a}) (fun i ↦ X i ω) ∂μ := by
  have := hi.isProbabilityMeasure
  let _ := Fintype.ofFinite α
  have : Nonempty α := nonempty_of_isProbabilityMeasure ν
  let p (a : α) := ν.real {a}
  have sum : ∑ a, p a = 1 := by simp [p]
  have meas : Measurable (fun ω ↦ distinctCount (fun i ↦ X i ω)) :=
    (measurable_of_countable distinctCount).comp (.of_eval fun i ↦ (hx i).measurable)
  rw [variance_eq_integral meas.aemeasurable, joint ν X hi hx distinctCount,
    joint ν X hi hx (fun x ↦ (distinctCount x - _) ^ 2), joint ν X hi hx (replacementLoss p)]
  exact weighted_bound p (fun _ ↦ measureReal_nonneg) sum n

omit [DecidableEq α] in
private lemma mass_le [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure α)
    [IsProbabilityMeasure ν] (s : Finset α) : (∑ a ∈ s, ν.real {a}) ≤ 1 := by
  rw [sum_measureReal_singleton]; exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)

private lemma single_le_n (x : Fin n → α) : singletonCount x ≤ n := by
  unfold singletonCount; exact_mod_cast (show (univ.filter (fun i ↦ x i ∉ other x i)).card ≤ n by
    simpa using card_filter_le (s := univ) (p := fun i ↦ x i ∉ other x i))

private lemma loss_bounds [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure α)
    [IsProbabilityMeasure ν] (x : Fin n → α) :
    0 ≤ replacementLoss (fun a ↦ ν.real {a}) x ∧ replacementLoss (fun a ↦ ν.real {a}) x ≤ n := by
  refine ⟨sum_nonneg (fun i _ ↦ by split <;> positivity), ?_⟩
  have h := loss_le_singletons (fun a ↦ ν.real {a}) (fun _ ↦ measureReal_nonneg) x
  refine h.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) (mass_le ν _)).trans ?_)
  exact single_le_n x

private def clip (m a : ℕ) : Fin (m + 1) := ⟨min a m, Nat.lt_succ_of_le (min_le_right ..)⟩

private lemma stable (ν : Measure ℕ) (x : Fin n → ℕ) (m : ℕ)
    (h : ∀ i, x i < m) :
    distinctCount (clip m ∘ x) = distinctCount x ∧
    replacementLoss (fun a ↦ (ν.map (clip m)).real {a}) (clip m ∘ x) =
      replacementLoss (fun a ↦ ν.real {a}) x := by
  have val (i) : ((clip m (x i) : Fin (m + 1)) : ℕ) = x i := min_eq_left (h i).le
  have im (s : Finset (Fin n)) : (s.image (clip m ∘ x)).image Fin.val = s.image x := by
    rw [image_image]; exact image_congr (fun i _ ↦ val i)
  have mem (i) : clip m (x i) ∈ other (clip m ∘ x) i ↔ x i ∈ other x i := by
    change _ ↔ x i ∈ (univ.erase i).image x
    rw [← im (univ.erase i)]
    constructor
    · intro h; exact val i ▸ mem_image_of_mem Fin.val h
    · intro h; obtain ⟨a, ha, e⟩ := mem_image.mp h
      exact Fin.val_injective (e.trans (val i).symm) ▸ ha
  have mass (a : Fin (m + 1)) (lt : a.val < m) : (ν.map (clip m)).real {a} = ν.real {a.val} := by
    rw [measureReal_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    congr 2; ext b; change clip m b = a ↔ b = a.val
    rw [Fin.ext_iff]; dsimp [clip]; omega
  refine ⟨?_, ?_⟩
  · unfold distinctCount; rw [← im univ, card_image_of_injective _ Fin.val_injective]
  · unfold replacementLoss; apply sum_congr rfl; intro i _; simp only [Function.comp_apply, mem]
    split <;> try rfl
    rw [← im (univ.erase i), sum_image (fun _ _ _ _ e ↦ Fin.val_injective e)]
    apply sum_congr rfl; intro a ha; obtain ⟨k, _, rfl⟩ := mem_image.mp ha
    exact mass _ ((val k).trans_lt (h k))

private lemma bounded_limit {F : ℕ → Ω → ℝ} {f : Ω → ℝ} [IsFiniteMeasure μ]
    (M : ℝ) (hm : ∀ k, Measurable (F k)) (b : ∀ k ω, ‖F k ω‖ ≤ M)
    (eq : ∀ ω, ∀ᶠ k in atTop, F k ω = f ω) :
    Tendsto (fun k ↦ ∫ ω, F k ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ M) (fun k ↦ (hm k).aestronglyMeasurable)
    (integrable_const _) (fun k ↦ .of_forall (b k))
    (.of_forall fun ω ↦ tendsto_const_nhds.congr' ((eq ω).mono fun _ h ↦ h.symm))

private lemma moment_limits {D : ℕ → Ω → ℝ} {K : Ω → ℝ} [IsProbabilityMeasure μ] (C : ℝ)
    (md : ∀ m, Measurable (D m)) (mk : Measurable K) (b : ∀ m ω, D m ω ∈ Set.Icc 0 C)
    (eq : ∀ ω, ∀ᶠ m in atTop, D m ω = K ω) :
    Tendsto (fun m ↦ ∫ ω, D m ω ∂μ) atTop (𝓝 (∫ ω, K ω ∂μ)) ∧
      Tendsto (fun m ↦ variance (D m) μ) atTop (𝓝 (variance K μ)) := by
  have norm m ω : ‖D m ω‖ ≤ C := (Real.norm_of_nonneg (b m ω).1).le.trans (b m ω).2
  have mean := bounded_limit (μ := μ) C md norm eq
  have sq := bounded_limit (μ := μ) (C ^ 2) (fun m ↦ (md m).pow_const 2)
    (fun m ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (b m ω).1 (b m ω).2 2)
    (fun ω ↦ (eq ω).mono fun _ h ↦ congrArg (·^2) h)
  have k_lp : MemLp K 2 μ := MemLp.of_bound mk.aestronglyMeasurable C
    (.of_forall fun ω ↦ by obtain ⟨m, h⟩ := (eq ω).exists; rw [← h]; exact norm m ω)
  have d_lp m : MemLp (D m) 2 μ := MemLp.of_bound (md m).aestronglyMeasurable C
    (.of_forall (norm m))
  refine ⟨mean, ?_⟩
  simp_rw [variance_eq_sub (d_lp _), variance_eq_sub k_lp]; exact sq.sub (mean.pow 2)

/-- **Fixed-sample variance is bounded by expected replacement losses.** For iid draws on a
countable alphabet, the variance of the distinct count is at most the expected sum of
loss probabilities. Writing $S$ for the singleton count and $O$ for the observed mass,
this sum has expectation at most $E[SO]$, which is at most $E[S]$.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§3.1.1, Proposition 3.1, p. 8; proof p. 29](https://arxiv.org/pdf/1412.8652v3#page=8).
The smaller bound excludes replacements by the removed label. -/
public theorem variance_le_singleton_observed (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Fin n → Ω → ℕ) (hi : iIndepFun X μ) (hx : ∀ i, MeasurePreserving (X i) μ ν) :
    let x ω i := X i ω
    let K ω := distinctCount (x ω)
    let R ω := replacementLoss (fun a ↦ ν.real {a}) (x ω)
    let S ω := singletonCount (x ω)
    variance K μ ≤ ∫ ω, R ω ∂μ ∧
      (∫ ω, R ω ∂μ) ≤ (∫ ω, S ω * ν.real (↑(univ.image (x ω)) : Set ℕ) ∂μ) ∧
      (∫ ω, S ω * ν.real (↑(univ.image (x ω)) : Set ℕ) ∂μ) ≤ ∫ ω, S ω ∂μ := by
  have := hi.isProbabilityMeasure
  let x (ω : Ω) (i : Fin n) := X i ω
  let K (ω) := distinctCount (x ω)
  let R (ω) := replacementLoss (fun a ↦ ν.real {a}) (x ω)
  let S (ω) := singletonCount (x ω)
  let Y m (i : Fin n) (ω : Ω) := clip m (X i ω)
  let D m ω := distinctCount (fun i ↦ Y m i ω)
  let L m ω := replacementLoss (fun a ↦ (ν.map (clip m)).real {a}) (fun i ↦ Y m i ω)
  have iid m := hi.comp (fun _ ↦ clip m) (fun _ ↦ measurable_of_countable _)
  have mp m i : MeasurePreserving (Y m i) μ (ν.map (clip m)) :=
    (show MeasurePreserving (clip m) ν _ from ⟨measurable_of_countable _, rfl⟩).comp (hx i)
  have law m : IsProbabilityMeasure (ν.map (clip m)) :=
    Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable |>.2 inferInstance
  have eb m : variance (D m) μ ≤ ∫ ω, L m ω ∂μ := finite_loss _ _ (iid m) (mp m)
  have eq ω : ∀ᶠ m in atTop, D m ω = K ω ∧ L m ω = R ω := by
    filter_upwards [eventually_gt_atTop (univ.sup (x ω))] with m hm
    exact stable ν _ m (fun i ↦ (le_sup (mem_univ i)).trans_lt hm)
  have meas (g : (Fin n → ℕ) → ℝ) : Measurable (fun ω ↦ g (x ω)) :=
    (measurable_of_countable g).comp (.of_eval fun i ↦ (hx i).measurable)
  have kd (m ω) : D m ω ∈ Set.Icc 0 (n : ℝ) := ⟨Nat.cast_nonneg _, by
    change ((seen (fun i ↦ Y m i ω)).card : ℝ) ≤ _
    exact_mod_cast (show (seen (fun i ↦ Y m i ω)).card ≤ n by
      simpa using card_image_le (s := univ) (f := fun i ↦ Y m i ω))⟩
  have md m : Measurable (D m) := meas (fun z ↦ distinctCount (clip m ∘ z))
  have ml m : Measurable (L m) := meas (fun z ↦ replacementLoss _ (clip m ∘ z))
  have lr := bounded_limit (μ := μ) n ml (fun m ω ↦ by
    obtain ⟨l, u⟩ := loss_bounds (ν.map (clip m)) (fun i ↦ Y m i ω)
    exact (Real.norm_of_nonneg l).le.trans u)
    (fun ω ↦ (eq ω).mono fun _ h ↦ h.2)
  have v := (moment_limits (μ := μ) n md (meas distinctCount) kd
    (fun ω ↦ (eq ω).mono fun _ h ↦ h.1)).2
  let O ω := S ω * ν.real (seen (x ω) : Set ℕ)
  have le1 ω : R ω ≤ O ω := by
    simpa [R, O] using loss_le_singletons (fun a ↦ ν.real {a}) (fun _ ↦ measureReal_nonneg) (x ω)
  have le2 ω : O ω ≤ S ω :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) ((measureReal_mono (Set.subset_univ _)).trans_eq
      (by simp))
  have si : Integrable S μ := (integrable_const (μ := μ) (n : ℝ)).mono'
    (meas singletonCount).aestronglyMeasurable (.of_forall fun ω ↦
      (Real.norm_of_nonneg (show 0 ≤ S ω from Nat.cast_nonneg _)).le.trans (single_le_n _))
  have oi : Integrable O μ := si.mono'
    (meas (fun z ↦ singletonCount z * ν.real (seen z : Set ℕ))).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (show 0 ≤ O ω from mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)]
      exact le2 ω)
  have ri : Integrable R μ := si.mono'
    (meas (replacementLoss (fun a ↦ ν.real {a}))).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (loss_bounds ν (x ω)).1]; exact (le1 ω).trans (le2 ω))
  exact ⟨le_of_tendsto_of_tendsto' v lr eb, integral_mono ri oi le1, integral_mono oi si le2⟩

private def absent (X : Fin n → Ω → ℕ) (s : Finset ℕ) :=
  ⋂ i : Fin n, X i ⁻¹' (↑s : Set ℕ)ᶜ

private noncomputable def miss (X : Fin n → Ω → ℕ) (s : Finset ℕ) :=
  (absent X s).indicator (fun _ ↦ (1 : ℝ))

private lemma amean (ν : Measure ℕ) [IsProbabilityMeasure ν] (X : Fin n → Ω → ℕ)
    (hi : iIndepFun X μ) (hx : ∀ i, MeasurePreserving (X i) μ ν) (s : Finset ℕ) :
    (∫ ω, miss X s ω ∂μ) = (1 - ν.real (s : Set ℕ)) ^ n := by
  have ms := (s.measurableSet).compl
  have h := hi.measure_inter_preimage_eq_mul univ (fun _ _ ↦ ms)
  simp only [mem_univ, Set.iInter_true] at h
  have sm : MeasurableSet (absent X s) := MeasurableSet.iInter (fun i ↦ (hx i).measurable ms)
  rw [show (∫ ω, miss X s ω ∂μ) = μ.real (absent X s) from integral_indicator_one sm,
    measureReal_def, absent, h, ENNReal.toReal_prod]
  simp only [(hx _).measure_preimage ms.nullMeasurableSet, ← measureReal_def,
    probReal_compl_eq_one_sub s.measurableSet, prod_const, card_univ, Fintype.card_fin]

private abbrev window (s : Finset ℕ) (x : Fin n → ℕ) : ℝ := (s ∩ seen x).card

omit [MeasurableSpace Ω] in
private lemma win_sum (X : Fin n → Ω → ℕ) (s : Finset ℕ) (ω : Ω) :
    window s (fun i ↦ X i ω) = ∑ j ∈ s, (1 - miss X {j} ω) := by
  unfold window
  rw [show s ∩ seen (fun i ↦ X i ω) = s.filter (fun a ↦ a ∈ seen (fun i ↦ X i ω)) from
      filter_mem_eq_inter.symm,
    ← sum_boole]; apply sum_congr rfl; intro j _
  have e : ω ∈ absent X {j} ↔ ¬ ∃ i, X i ω = j := by simp [absent]
  by_cases h : ∃ i, X i ω = j
  · have hn : ω ∉ absent X {j} := fun hb ↦ e.mp hb h
    simp [seen, miss, h, hn]
  · simp [seen, miss, h, e.mpr h]

private lemma miss_lp (ν : Measure ℕ) (X : Fin n → Ω → ℕ) (hx : ∀ i, MeasurePreserving (X i) μ ν)
    [IsFiniteMeasure μ] (s : Finset ℕ) : MemLp (miss X s) 2 μ :=
  (memLp_const 1).indicator (show MeasurableSet (absent X s) from
    MeasurableSet.iInter fun i ↦ (hx i).measurable s.measurableSet.compl).nullMeasurableSet

private lemma mean_window (ν : Measure ℕ) [IsProbabilityMeasure ν] (X : Fin n → Ω → ℕ)
    (hi : iIndepFun X μ) (hx : ∀ i, MeasurePreserving (X i) μ ν) (s : Finset ℕ) :
    (∫ ω, window s (fun i ↦ X i ω) ∂μ) = ∑ j ∈ s, (1 - (1 - ν.real {j}) ^ n) := by
  have := hi.isProbabilityMeasure
  have int j := (miss_lp ν X hx {j}).integrable one_le_two
  simp_rw [win_sum]
  rw [integral_finsetSum (f := fun j ω ↦ 1 - miss X {j} ω) _
    (fun j _ ↦ (integrable_const (1 : ℝ)).sub (int j))]
  apply sum_congr rfl; intro j _
  rw [integral_sub (integrable_const _) (int j), amean ν X hi hx]; simp

omit [MeasurableSpace Ω] in
private lemma cross (X : Fin n → Ω → ℕ) (a b : ℕ) : miss X {a} * miss X {b} = miss X {a, b} := by
  have e : absent X {a, b} = absent X {a} ∩ absent X {b} := by
    ext ω; simp [absent]; grind
  ext ω; by_cases h : ω ∈ absent X {a} <;> by_cases k : ω ∈ absent X {b} <;> simp [miss, e, h, k]

/-- **Off-diagonal covariance deficit.** In $n$ independent draws from one probability law,
let $p,q$ be the masses of two distinct labels. The negative of the covariance of their
occupied indicators is
$[(1-p)(1-q)]^n-(1-p-q)^n$. The sum uses ordered pairs.

Source: Gnedin, Hansen and Pitman, [*Notes on the occupancy problem with infinitely many
boxes*, §2, (3), p. 149](https://arxiv.org/pdf/math/0701718v2#page=4), give the negative
of this term in the variance formula. -/
@[expose] public def pairDeficit (n : ℕ) (p q : ℝ) : ℝ := ((1 - p) * (1 - q)) ^ n - (1 - p - q) ^ n

private lemma pair_mass (ν : Measure ℕ) [IsProbabilityMeasure ν] {a b : ℕ} (h : a ≠ b) :
    ν.real (↑({a, b} : Finset ℕ) : Set ℕ) = ν.real {a} + ν.real {b} := by
  rw [← sum_measureReal_singleton]; simp [h]

private lemma deficit_nonneg (ν : Measure ℕ) [IsProbabilityMeasure ν] {a b : ℕ} (h : a ≠ b) :
    0 ≤ pairDeficit n (ν.real {a}) (ν.real {b}) := by
  have m := mass_le ν {a, b}; rw [sum_measureReal_singleton, pair_mass ν h] at m
  apply sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) _ n)
  nlinarith only [mul_nonneg (measureReal_nonneg (μ := ν) (s := {a}))
    (measureReal_nonneg (μ := ν) (s := {b}))]

private lemma corrected (ν : Measure ℕ) [IsProbabilityMeasure ν] (X : Fin n → Ω → ℕ)
    (hi : iIndepFun X μ) (hx : ∀ i, MeasurePreserving (X i) μ ν) (s : Finset ℕ) :
    variance (fun ω ↦ window s (fun i ↦ X i ω)) μ =
      ∑ j ∈ s, ((1 - ν.real {j}) ^ n - (1 - ν.real {j}) ^ (2 * n)) -
        ∑ a ∈ s, ∑ b ∈ s.erase a, pairDeficit n (ν.real {a}) (ν.real {b}) := by
  have := hi.isProbabilityMeasure
  let A j := miss X {j}
  have lp j : MemLp (A j) 2 μ := miss_lp ν X hx {j}
  have mean j : (∫ ω, A j ω ∂μ) = (1 - ν.real {j}) ^ n := by simpa [A] using amean ν X hi hx {j}
  have cov a b : covariance (fun ω ↦ 1 - A a ω) (fun ω ↦ 1 - A b ω) μ =
      covariance (A a) (A b) μ := by
    rw [covariance_const_sub_left ((lp a).integrable one_le_two),
      covariance_const_sub_right ((lp b).integrable one_le_two), neg_neg]
  have diag j : covariance (A j) (A j) μ = (1 - ν.real {j}) ^ n - (1 - ν.real {j}) ^ (2 * n) := by
    rw [covariance_eq_sub (lp j) (lp j), show A j * A j = A j by
      ext ω; by_cases h : ω ∈ absent X {j} <;> simp [A, miss, h],
      mean, Nat.mul_comm 2 n, pow_mul, pow_two]
  have off a b (h : a ≠ b) : covariance (A a) (A b) μ =
      -pairDeficit n (ν.real {a}) (ν.real {b}) := by
    rw [covariance_eq_sub (lp a) (lp b), show A a * A b = miss X {a, b} from cross X a b,
      amean ν X hi hx, pair_mass ν h, mean, mean]; unfold pairDeficit; rw [mul_pow]; ring
  simp_rw [win_sum]
  rw [variance_fun_sum' (X := fun i ω ↦ 1 - A i ω)
    (fun i _ ↦ (memLp_const (1 : ℝ)).sub (lp i)), ← sum_sub_distrib]
  apply sum_congr rfl; intro a ha; rw [← add_sum_erase _ _ ha]; simp_rw [cov]; rw [diag]
  have e := sum_congr (s₁ := s.erase a) rfl (fun b hb ↦ off a b (ne_of_mem_erase hb).symm)
  rw [e, sum_neg_distrib]; ring

private lemma win_le (s : Finset ℕ) (x : Fin n → ℕ) : window s x ∈ Set.Icc 0 (n : ℝ) := by
  refine ⟨Nat.cast_nonneg _, ?_⟩; change ((s ∩ seen x).card : ℝ) ≤ _
  exact_mod_cast (show (s ∩ seen x).card ≤ n by
    simpa using (card_le_card inter_subset_right).trans (card_image_le (s := univ) (f := x)))

private lemma win_eventually (x : Fin n → ℕ) :
    ∀ᶠ m in atTop, window (range m) x = distinctCount x := by
  filter_upwards [eventually_gt_atTop (univ.sup x)] with m hm
  have h : seen x ⊆ range m := by
    intro j hj; obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr ((le_sup (mem_univ i)).trans_lt hm)
  simp [window, distinctCount, inter_eq_right.mpr h]

private lemma win_limit (ν : Measure ℕ) (X : Fin n → Ω → ℕ) (hi : iIndepFun X μ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) :
    Tendsto (fun m ↦ ∫ ω, window (range m) (fun i ↦ X i ω) ∂μ) atTop
      (𝓝 (∫ ω, distinctCount (fun i ↦ X i ω) ∂μ)) ∧
      Tendsto (fun m ↦ variance (fun ω ↦ window (range m) (fun i ↦ X i ω)) μ) atTop
        (𝓝 (variance (fun ω ↦ distinctCount (fun i ↦ X i ω)) μ)) := by
  have := hi.isProbabilityMeasure
  let D m ω := window (range m) (fun i ↦ X i ω)
  let K ω := distinctCount (fun i ↦ X i ω)
  have meas (g : (Fin n → ℕ) → ℝ) : Measurable (fun ω ↦ g (fun i ↦ X i ω)) :=
    (measurable_of_countable g).comp (.of_eval fun i ↦ (hx i).measurable)
  have md m : Measurable (D m) := meas (window (range m))
  have b m ω := win_le (range m) (fun i ↦ X i ω)
  have eq ω : ∀ᶠ m in atTop, D m ω = K ω := win_eventually _
  exact moment_limits (μ := μ) n md (meas distinctCount) b eq

/-- **Exact fixed-sample correction to the doubling bound.** Let $K_n$ and $K_{2n}$ be
occupied counts for iid samples with the same label law. Then
$\operatorname{Var}(K_n)\le E K_{2n}-E K_n$. The gap is the limit of the nonnegative
ordered-pair deficits over all distinct labels below $m$, as $m$ tends to infinity. No
coupling between the two samples is needed.

Source: Gnedin, Hansen and Pitman, [§2, (3), p. 149](https://arxiv.org/pdf/math/0701718v2#page=4),
for the exact ordered-pair identity. The limit uses increasing finite label windows.
Ben-Hamou, Boucheron and Ohannessian, [§3.1.1, p. 9](https://arxiv.org/pdf/1412.8652v3#page=9),
drop those covariances to obtain the upper bound. -/
public theorem variance_doubling_gap {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (X : Fin n → Ω → ℕ) (hi : iIndepFun X μ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) (Y : Fin (2 * n) → Ω' → ℕ) (hj : iIndepFun Y μ')
    (hy : ∀ i, MeasurePreserving (Y i) μ' ν) :
    let V := variance (fun ω ↦ distinctCount (fun i ↦ X i ω)) μ
    let M := ∫ ω, distinctCount (fun i ↦ X i ω) ∂μ
    let D := ∫ ω, distinctCount (fun i ↦ Y i ω) ∂μ'
    V ≤ D - M ∧ Tendsto (fun m ↦ ∑ a ∈ range m, ∑ b ∈ (range m).erase a,
      pairDeficit n (ν.real {a}) (ν.real {b})) atTop (𝓝 (D - M - V)) := by
  dsimp only
  obtain ⟨x, v⟩ := win_limit ν X hi hx
  have y := (win_limit ν Y hj hy).1
  have H := (y.sub x).sub v
  have eq (m : ℕ) := corrected ν X hi hx (range m)
  have L := H.congr (f₂ := fun m ↦ ∑ a ∈ range m, ∑ b ∈ (range m).erase a,
      pairDeficit n (ν.real {a}) (ν.real {b})) (fun m ↦ by
    rw [mean_window ν X hi hx, mean_window ν Y hj hy, eq, ← sum_sub_distrib]
    simp only [sub_sub_sub_cancel_left, sub_sub_cancel])
  refine ⟨sub_nonneg.mp (ge_of_tendsto' L fun m ↦ sum_nonneg fun a _ ↦
    sum_nonneg fun b hb ↦ deficit_nonneg ν (ne_of_mem_erase hb).symm), L⟩

/-- **Equality in the fixed-sample doubling bound.** With positive sample size, the
variance equals the expected extra discoveries from doubling the sample exactly when
no two different labels both have positive probability. At size zero equality always holds.

Source: characterized here for the bound of Ben-Hamou, Boucheron and Ohannessian,
[§3.1.1, p. 9](https://arxiv.org/pdf/1412.8652v3#page=9). -/
public theorem variance_eq_doubling_iff {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (X : Fin n → Ω → ℕ) (hi : iIndepFun X μ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) (Y : Fin (2 * n) → Ω' → ℕ) (hj : iIndepFun Y μ')
    (hy : ∀ i, MeasurePreserving (Y i) μ' ν) :
    variance (fun ω ↦ distinctCount (fun i ↦ X i ω)) μ =
      (∫ ω, distinctCount (fun i ↦ Y i ω) ∂μ') - (∫ ω, distinctCount (fun i ↦ X i ω) ∂μ) ↔
      n = 0 ∨ ∀ a b : ℕ, a ≠ b → ν.real {a} = 0 ∨ ν.real {b} = 0 := by
  have L := (variance_doubling_gap ν X hi hx Y hj hy).2
  let d a b := pairDeficit n (ν.real {a}) (ν.real {b})
  have pos {a b} (h : a ≠ b) : 0 ≤ d a b := deficit_nonneg ν h
  constructor
  · intro eq; by_cases hn : n = 0
    · exact Or.inl hn
    right; intro a b h; by_contra! bad
    have H : 0 < d a b := by
      have m := mass_le ν {a, b}; rw [sum_measureReal_singleton, pair_mass ν h] at m
      apply sub_pos.mpr (pow_lt_pow_left₀ _ (by linarith) hn)
      nlinarith only [mul_pos (lt_of_le_of_ne measureReal_nonneg bad.1.symm)
        (lt_of_le_of_ne measureReal_nonneg bad.2.symm)]
    have lb : ∀ᶠ m : ℕ in atTop, d a b ≤ ∑ j ∈ range m, ∑ k ∈ (range m).erase j, d j k := by
      filter_upwards [eventually_gt_atTop a, eventually_gt_atTop b] with m ma mb
      have inner := single_le_sum (s := (range m).erase a) (f := d a)
        (fun j hj ↦ pos (ne_of_mem_erase hj).symm) (mem_erase.mpr ⟨h.symm, mem_range.mpr mb⟩)
      exact inner.trans (single_le_sum (f := fun j ↦ ∑ k ∈ (range m).erase j, d j k)
        (fun j _ ↦ sum_nonneg fun k hk ↦ pos (ne_of_mem_erase hk).symm) (mem_range.mpr ma))
    have U := ge_of_tendsto L lb; linarith
  · intro H
    have zero {a b} (h : a ≠ b) : d a b = 0 := by
      rcases H with hn | ha
      · simp [d, pairDeficit, hn]
      · rcases ha a b h with z | z <;> simp [d, pairDeficit, z]
    have z m : ∑ j ∈ range m, ∑ k ∈ (range m).erase j, d j k = 0 :=
      sum_eq_zero fun j _ ↦ sum_eq_zero fun k hk ↦ zero (ne_of_mem_erase hk).symm
    have eq := tendsto_nhds_unique L (tendsto_const_nhds.congr fun m ↦ (z m).symm)
    linarith

private lemma collision_le (ν : Measure ℕ) [IsProbabilityMeasure ν] {c : ℝ}
    (hc : ∀ a, ν.real {a} ≤ c) (X : Fin n → Ω → ℕ) (hi : iIndepFun X μ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) {i j : Fin n} (ne : i ≠ j) :
    μ.real {ω | X i ω = X j ω} ≤ c := by
  have nn : 0 ≤ c := measureReal_nonneg.trans (hc 0)
  let E a := (X i ⁻¹' {a}) ∩ (X j ⁻¹' {a})
  have eq : {ω | X i ω = X j ω} = ⋃ a : ℕ, E a := by ext ω; simp [E]; grind
  have prob a : μ (E a) = ν {a} * ν {a} := by
    rw [(hi.indepFun ne).measure_inter_preimage_eq_mul _ _ (measurableSet_singleton a)
      (measurableSet_singleton a)]
    simp [(hx _).measure_preimage (measurableSet_singleton a).nullMeasurableSet]
  have total : (∑' a : ℕ, ν {a}) = 1 := by
    have U : (⋃ a : ℕ, ({a} : Set ℕ)) = Set.univ := by ext; simp
    rw [← measure_iUnion (fun a b hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a ↦ measurableSet_singleton a), U, measure_univ]
  apply ENNReal.toReal_le_of_le_ofReal nn
  calc μ {ω | X i ω = X j ω} ≤ ∑' a, μ (E a) := eq ▸ measure_iUnion_le _
       _ ≤ ∑' a : ℕ, ν {a} * ENNReal.ofReal c := by
         apply tsum_le_tsum; intro a; change μ (E a) ≤ ν {a} * ENNReal.ofReal c; rw [prob]; gcongr
         have H := ENNReal.ofReal_le_ofReal (hc a); simpa [measureReal_def] using H
       _ = _ := by rw [ENNReal.tsum_mul_right, total, one_mul]

/-- **Birthday-regime separation between variance and singleton mean.** For $n+1$ iid
draws, if each label has probability at most $c$, the occupied-count variance is at most
$(n+1)n c$ and the expected singleton count is at least $(n+1)(1-nc)$. In particular, at
$c=(n+1)^{-2}$ the variance stays below one while the singleton mean grows with $n$.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§3.1.1, Example 1, p. 8](https://arxiv.org/pdf/1412.8652v3#page=8), for the uniform birthday
example. The maximal-atom form, including nonuniform laws, is derived here. -/
public theorem birthday_bounds (ν : Measure ℕ) [IsProbabilityMeasure ν] {c : ℝ}
    (hc : ∀ a, ν.real {a} ≤ c) (X : Fin (n + 1) → Ω → ℕ) (hi : iIndepFun X μ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) :
    variance (fun ω ↦ distinctCount (fun i ↦ X i ω)) μ ≤ (n + 1) * n * c ∧
      (n + 1) * (1 - n * c) ≤ ∫ ω, singletonCount (fun i ↦ X i ω) ∂μ := by
  have := hi.isProbabilityMeasure
  have nn : 0 ≤ c := measureReal_nonneg.trans (hc 0)
  let x (ω : Ω) (i : Fin (n + 1)) := X i ω
  let p (a : ℕ) := ν.real {a}
  have bound (z : Fin (n + 1) → ℕ) : replacementLoss p z ≤ (n + 1) * n * c := by
    have H (i : Fin (n + 1)) : (∑ b ∈ other z i, p b) ≤ n * c := by
      have size : (other z i).card ≤ n := by
        simpa [other, card_erase_of_mem] using (card_image_le (s := univ.erase i) (f := z))
      calc _ ≤ ∑ _b ∈ other z i, c := sum_le_sum (fun a _ ↦ hc a)
           _ = ((other z i).card : ℝ) * c := by simp
           _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) nn
    calc _ ≤ ∑ _i : Fin (n + 1), (n : ℝ) * c :=
      sum_le_sum (fun i _ ↦ by split <;> first | exact H i | positivity)
         _ = _ := by simp; ring
  have bi : Integrable (fun ω ↦ replacementLoss p (x ω)) μ := by
    apply (integrable_const (μ := μ) ((n + 1 : ℕ) : ℝ)).mono'
    · exact ((measurable_of_countable (replacementLoss p)).comp
        (.of_eval fun i ↦ (hx i).measurable)).aestronglyMeasurable
    · exact .of_forall fun ω ↦
        (Real.norm_of_nonneg (loss_bounds ν (x ω)).1).le.trans (loss_bounds ν (x ω)).2
  refine ⟨(variance_le_singleton_observed ν X hi hx).1.trans (by
    simpa using integral_mono bi (integrable_const ((n + 1) * n * c)) (fun ω ↦ bound (x ω))), ?_⟩
  let B (i : Fin (n + 1)) := ⋃ j ∈ univ.erase i, {ω | X i ω = X j ω}
  have bm i : MeasurableSet (B i) := MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_eq_fun (hx i).measurable (hx j).measurable
  have bp i : μ.real (B i) ≤ n * c := by
    calc _ ≤ ∑ j ∈ univ.erase i, μ.real {ω | X i ω = X j ω} := measureReal_biUnion_finset_le _ _
         _ ≤ ∑ _j ∈ univ.erase i, c := sum_le_sum fun j hj ↦
           collision_le ν hc X hi hx (ne_of_mem_erase hj).symm
         _ = _ := by simp [card_erase_of_mem]
  let singleI (i : Fin (n + 1)) := (B i)ᶜ.indicator (fun _ ↦ (1 : ℝ))
  have int i : Integrable (singleI i) μ := (integrable_const 1).indicator (bm i).compl
  have mean i : (∫ ω, singleI i ω ∂μ) = 1 - μ.real (B i) :=
    (integral_indicator_one (bm i).compl).trans (probReal_compl_eq_one_sub (bm i))
  have eq ω : singletonCount (x ω) = ∑ i, singleI i ω := by
    unfold singletonCount; rw [← sum_boole]; apply sum_congr rfl; intro i _
    have e : ω ∈ B i ↔ x ω i ∈ other (x ω) i := by simp [B, x, other, eq_comm]
    change (if x ω i ∉ other (x ω) i then 1 else 0) = (B i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω
    by_cases h : ω ∈ B i
    · rw [ite_eq_right (not_not.mpr (e.mp h)),
        Set.indicator_of_notMem (s := (B i)ᶜ) (not_not.mpr h)]
    · rw [ite_eq_left (mt e.mpr h), Set.indicator_of_mem (s := (B i)ᶜ) h]
  change _ ≤ ∫ ω, singletonCount (x ω) ∂μ; simp_rw [eq]; rw [integral_finsetSum _ (fun i _ ↦ int i)]
  calc _ = ∑ _i : Fin (n + 1), (1 - n * c) := by simp [nsmul_eq_mul]; ring
       _ ≤ _ := sum_le_sum fun i _ ↦ by rw [mean]; linarith [bp i]

end ProbabilityTheory.FixedOccupancy
