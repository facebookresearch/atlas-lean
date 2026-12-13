/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import MathlibExt.Probability.BranchingProcess.MultitypeGaltonWatson
public import MathlibExt.Probability.Distributions.BinomialThinning
public import Mathlib.Probability.ConditionalProbability
import MathlibExt.Probability.Distributions.BinomialEventCount
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The survival skeleton of a supercritical Galton–Watson process

Suppose the extinction probability $q$ satisfies $0<q<1$. Label each line mortal or
immortal according as it dies out or survives. A mortal parent has only mortal children.
An immortal parent can have both types, with at least one immortal child. Marking the
children independently and conditioning on the parent’s type gives the two offspring measures.
There need not be a single immortal spine.

`generation_law` identifies the joint measure at every depth, not just the one-step pgfs.
The proof follows two quantities under pgf iteration: the mortal pgf multiplied by the
extinction probability, and the mixture of the two pgfs. Equality of the resulting
bivariate transforms implies equality of all atoms by successively extracting their
coefficients at zero. `finite_horizon_limit` identifies the same atoms as limits of
conditioning on survival or extinction at a finite look-ahead horizon. Like the base
one- and multitype APIs, the statements concern generation laws, not a law on infinite trees.

Source: S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random
allocations and condensation*, arXiv:1112.0510v1, §21.1, Remark 21.1, (21.2)–(21.3),
pp. 137–138, and §21.2; K. B. Athreya and P. E. Ney, *Branching Processes*, §I.12.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory _root_.unitInterval
namespace MathlibExt.Probability.SurvivalSkeleton

local notation "Z" => Bool → ℕ
local notation "test" => Bool → ℝ

private def mon (s : test) (z : Z) : ℝ := ∏ i, s i ^ z i
private def mix (q : I) (s : test) := (q : ℝ) * s false + (1 - q) * s true
private def cut (s : test) (b : Bool) := if b then (0 : ℝ) else s false
private def tag (z : Z) : Bool := decide (z true ≠ 0)
private lemma mono_range {s : test} (hs : s ∈ Icc 0 1) (z : Z) : mon s z ∈ Icc (0 : ℝ) 1 := by
  exact ⟨Finset.prod_nonneg (fun i _ ↦ pow_nonneg (hs.1 i) _),
    Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hs.1 i) _) (fun i _ ↦ pow_le_one₀ (hs.1 i) (hs.2 i))⟩
private lemma mix_range (q : I) {s : test} (hs : s ∈ Icc 0 1) : mix q s ∈ Icc (0 : ℝ) 1 := by
  have qp := q.2.1; have cp := sub_nonneg.mpr q.2.2
  have a : s false ≤ 1 := hs.2 false
  have b : s true ≤ 1 := hs.2 true
  exact ⟨add_nonneg (mul_nonneg qp (hs.1 _)) (mul_nonneg cp (hs.1 _)),
    by dsimp [mix]; nlinarith [mul_le_mul_of_nonneg_left a qp, mul_le_mul_of_nonneg_left b cp]⟩
private lemma cut_range {s : test} (hs : s ∈ Icc 0 1) : cut s ∈ Icc 0 1 := by
  constructor <;> intro i <;> cases i
  exacts [hs.1 false, le_rfl, hs.2 false, zero_le_one]
private lemma bounded {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {g : Ω → ℝ} (h : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    Integrable g μ :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (h x).1]; exact (h x).2)

/-- **Independently mark a generation.** Sample its size $n$ from $\eta$, then mark
each of its $n$ individuals mortal with probability $q$. The `false` coordinate counts
mortal lines and `true` counts immortal lines. The joint binomial kernel retains the
original generation size before it is split.

Source: Svante Janson,
[§21.1, Remark 21.1, pp. 137–138](https://arxiv.org/pdf/1112.0510v1#page=137),
*Simply generated trees, conditioned Galton–Watson trees, random allocations and condensation*. -/
@[expose] public def marked (q : I) (η : Measure ℕ) : Measure Z :=
  (η ⊗ₘ binomialKernel q).map (fun w (b : Bool) ↦ if b then w.1 - w.2 else w.2)

/-- **Normalization of independent marking.** Marking individuals of a random
probability-distributed generation gives a probability law on the pair of counts.

Source: the marking and its normalization here realize the offspring pgfs of Janson,
[§21.1, Remark 21.1](https://arxiv.org/pdf/1112.0510v1#page=137). -/
public instance marked_probability (q : I) (η : Measure ℕ) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (marked q η) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

private lemma bin_test (q : I) (s : test) (n : ℕ) :
    (∫ j, s false ^ j * s true ^ (n - j) ∂binomial n q) = mix q s ^ n := by
  rw [integral_binomial, ← Nat.range_succ_eq_Iic, mix, add_pow]
  apply Finset.sum_congr rfl; intro j _
  simp only [smul_eq_mul, mul_pow]; ring

private lemma marked_test (q : I) (η : Measure ℕ) [IsProbabilityMeasure η] {s : test}
    (hs : s ∈ Icc 0 1) :
    (∫ z, mon s z ∂marked q η) = pgf id η (mix q s) := by
  rw [marked, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable,
    Measure.integral_compProd (bounded _ (fun _ ↦ mono_range hs _))]
  unfold pgf; apply integral_congr_ae; filter_upwards with n
  simpa [mon, Fintype.prod_bool, mul_comm] using bin_test q s n

private lemma cut_test (s : test) (z : Z) :
    mon (cut s) z = {z : Z | tag z = false}.indicator (mon s) z := by
  by_cases h : z true = 0 <;> simp [mon, cut, tag, Set.indicator, h, zero_pow]

private lemma dead_mass (q : I) (η : Measure ℕ) [IsProbabilityMeasure η] :
    (marked q η).real {z | tag z = false} = pgf id η q := by
  let s : test := fun b ↦ if b then 0 else 1
  have hs : s ∈ Icc 0 1 := by constructor <;> intro b <;> cases b <;> norm_num [s]
  have eq : mon s = {z : Z | tag z = false}.indicator 1 := by
    funext z; by_cases h : z true = 0 <;> simp [s, mon, tag, Set.indicator, h, zero_pow]
  rw [← integral_indicator_one (Set.to_countable _).measurableSet, ← eq, marked_test q η hs]
  simp [s, mix]

private lemma alive_mass (q : I) (η : Measure ℕ) [IsProbabilityMeasure η] :
    (marked q η).real {z | tag z = true} = 1 - pgf id η q := by
  rw [show {z : Z | tag z = true} = {z | tag z = false}ᶜ by ext; simp,
    probReal_compl_eq_one_sub (Set.to_countable _).measurableSet, dead_mass]

/-- **Offspring conditional on the type of the parent.** A mortal parent has no immortal
child. An immortal parent has at least one. Condition the marked offspring law on the
corresponding event, using Mathlib's conditional measure (zero on a null event).

Source: Janson, [§21.1, Remark 21.1, (21.2)–(21.3)](https://arxiv.org/pdf/1112.0510v1#page=138);
Athreya and Ney, *Branching Processes*, §I.12. -/
@[expose] public def conditioned (q : I) (η : Measure ℕ) (i : Bool) : Measure Z :=
  cond (marked q η) {z | decide (z true ≠ 0) = i}

private lemma mass_ne {μ : Measure Z} {A : Set Z} (h : 0 < μ.real A) : μ A ≠ 0 := by
  intro e; simp [measureReal_def, e] at h
private lemma valid (q : I) (η : Measure ℕ) [IsProbabilityMeasure η] (h0 : 0 < (q : ℝ))
    (h1 : (q : ℝ) < 1) (fix : pgf id η q = q) (i : Bool) :
    IsProbabilityMeasure (conditioned q η i) := by
  apply cond_isProbabilityMeasure; cases i
  · apply mass_ne; change 0 < (marked q η).real {z | tag z = false}; rw [dead_mass, fix]; exact h0
  · apply mass_ne; change 0 < (marked q η).real {z | tag z = true}; rw [alive_mass, fix]; linarith

private lemma int_cond {μ : Measure Z} (A : Set Z) (f : Z → ℝ) :
    (∫ z, f z ∂cond μ A) = (∫ z in A, f z ∂μ) / μ.real A := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    measureReal_def, div_eq_mul_inv, mul_comm]

private lemma conditional_test (q : I) (η : Measure ℕ) [IsProbabilityMeasure η] {s : test}
    (hs : s ∈ Icc 0 1) :
    (∫ z, mon s z ∂conditioned q η false) = pgf id η ((q : ℝ) * s false) / pgf id η q ∧
    (∫ z, mon s z ∂conditioned q η true) =
      (pgf id η (mix q s) - pgf id η ((q : ℝ) * s false)) / (1 - pgf id η q) := by
  let μ := marked q η; let A : Set Z := {z | tag z = false}
  have eq : (∫ z in A, mon s z ∂μ) = pgf id η ((q : ℝ) * s false) := by
    rw [← integral_indicator (Set.to_countable A).measurableSet]
    simp_rw [show A.indicator (mon s) = mon (cut s)
      from funext (fun z ↦ (cut_test s z).symm)]
    rw [marked_test q η (cut_range hs)]; simp [mix, cut]
  have ht : {z : Z | tag z = true} = Aᶜ := by ext; simp [A]
  constructor
  · change (∫ z, mon s z ∂cond μ A) = _; rw [int_cond, eq, dead_mass]
  · change (∫ z, mon s z ∂cond μ {z | tag z = true}) = _
    rw [int_cond, alive_mass, ht,
      setIntegral_compl (Set.to_countable A).measurableSet (bounded μ (mono_range hs)),
      eq, marked_test q η hs]

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- **Mortal marking parameter.** Use the extinction probability of the original
Galton–Watson process as a point of the unit interval. Its fixed-point equation supplies
the normalizing constants for the two parent types.

Source: Janson, [§21.1, Remark 21.1, p. 137](https://arxiv.org/pdf/1112.0510v1#page=137);
MathlibExt's least-fixed-point theorem for `GaltonWatson.extinctionProb`. -/
@[expose] public def mortality : I :=
  ⟨GaltonWatson.extinctionProb ν, (GaltonWatson.isLeast_extinctionProb ν).1.1⟩

private lemma fixed : pgf id ν (mortality ν) = (mortality ν : ℝ) :=
  (GaltonWatson.isLeast_extinctionProb ν).1.2
private lemma generation_fixed (k : ℕ) :
    pgf id (GaltonWatson.law ν k) (mortality ν) = (mortality ν : ℝ) := by
  rw [GaltonWatson.pgf_law ν k (mortality ν).2]
  exact (show Function.IsFixedPt (pgf id ν) (mortality ν) from fixed ν).iterate k

/-- **The mortal and immortal offspring pgfs.** For $q$ the extinction probability,
$0<q<1$, write $F$ for the original offspring pgf. The two conditional laws have pgfs
$F(qx)/q$ and $[F(qx+(1-q)y)-F(qx)]/(1-q)$ for $0\le x,y\le1$, respectively.
Here $x$ tests mortal children and $y$ immortal children.

Source: Janson,
[§21.1, Remark 21.1, (21.2)–(21.3), p. 138](https://arxiv.org/pdf/1112.0510v1#page=138);
Athreya and Ney, *Branching Processes*, §I.12. -/
public theorem offspring_pgfs (s : test) (hs : s ∈ Icc 0 1) :
    let q := mortality ν
    let G := MultitypeGaltonWatson.genFun (conditioned q ν) s
    G false = pgf id ν ((q : ℝ) * s false) / q ∧
    G true =
      (pgf id ν ((q : ℝ) * s false + (1 - q) * s true) - pgf id ν ((q : ℝ) * s false)) /
        (1 - q) := by
  dsimp only; simpa only [fixed, MultitypeGaltonWatson.genFun, mon, mix] using
    conditional_test (mortality ν) ν hs

private lemma gen_test (k : ℕ) {s : test} (hs : s ∈ Icc 0 1)
    (h0 : 0 < (mortality ν : ℝ)) (h1 : (mortality ν : ℝ) < 1) :
    let q := mortality ν
    let G := MultitypeGaltonWatson.genFun (conditioned q ν)
    (q : ℝ) * ((G^[k] s) false) = (pgf id ν)^[k] ((q : ℝ) * s false) ∧
      mix q (G^[k] s) = (pgf id ν)^[k] (mix q s) := by
  intro q G
  let _ (i : Bool) : IsProbabilityMeasure (conditioned q ν i) := valid q ν h0 h1 (fixed ν) i
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    let u := G^[k] s
    have range : u ∈ Icc 0 1 := MultitypeGaltonWatson.iterate_genFun_mem_Icc _ k hs
    have a := offspring_pgfs ν u range
    change G u false = pgf id ν ((q : ℝ) * u false) / q ∧
      G u true = (pgf id ν (mix q u) - pgf id ν ((q : ℝ) * u false)) / (1 - q) at a
    have d : (q : ℝ) * (G u false) = pgf id ν ((q : ℝ) * u false) := by
      rw [a.1]; field_simp [(show (q : ℝ) ≠ 0 from h0.ne')]
    have e : mix q (G u) = pgf id ν (mix q u) := by
      have c : 0 < 1 - (q : ℝ) := sub_pos.mpr h1
      rw [mix, d, a.2]
      change _ + (1 - (q : ℝ)) * ((pgf id ν (mix q u) - _) / (1 - (q : ℝ))) = _
      field_simp; ring
    rw [Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨d.trans (congrArg _ ih.1), e.trans (congrArg _ ih.2)⟩

private lemma generation_pgfs (k : ℕ) (i : Bool) (h0 : 0 < (mortality ν : ℝ))
    (h1 : (mortality ν : ℝ) < 1) (s : test) (hs : s ∈ Icc 0 1) :
    (∫ z, mon s z ∂MultitypeGaltonWatson.law (conditioned (mortality ν) ν) i k) =
    ∫ z, mon s z ∂conditioned (mortality ν) (GaltonWatson.law ν k) i := by
  let q := mortality ν; let G := MultitypeGaltonWatson.genFun (conditioned q ν)
  let _ (b : Bool) : IsProbabilityMeasure (conditioned q ν b) := valid q ν h0 h1 (fixed ν) b
  have e := gen_test ν k hs h0 h1; dsimp only at e
  have a := conditional_test q (GaltonWatson.law ν k) hs
  rw [generation_fixed] at a
  have unit : (q : ℝ) * s false ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg q.2.1 (hs.1 _),
      (mul_le_mul_of_nonneg_right q.2.2 (hs.1 false)).trans (by simpa using hs.2 false)⟩
  rw [GaltonWatson.pgf_law ν k unit, GaltonWatson.pgf_law ν k (mix_range q hs)] at a
  change (∫ z, ∏ b, s b ^ z b ∂MultitypeGaltonWatson.law (conditioned q ν) i k) = _
  rw [MultitypeGaltonWatson.integral_prod_pow_law _ i k hs]
  cases i
  · rw [a.1, eq_div_iff h0.ne']; simpa [mul_comm] using e.1
  · rw [a.2, eq_div_iff (sub_pos.mpr h1).ne', ← e.2, ← e.1]; dsimp [mix]; ring

-- Recover one coordinate's atom under a bounded nonnegative weight. The tail pgf
-- after stripping the first k coefficients is continuous at zero from the right:
-- its remainder above degree zero is bounded by s times the total mass.
private lemma peel {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ η : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (d : X → ℕ) (g : X → ℝ)
    (hg : ∀ z, g z ∈ Icc (0 : ℝ) 1)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (∫ z, s ^ (d z) * g z ∂μ) = ∫ z, s ^ (d z) * g z ∂η) (k : ℕ) :
    (∫ z, if d z = k then g z else 0 ∂μ) = ∫ z, if d z = k then g z else 0 ∂η := by
  let T (k : ℕ) (s : ℝ) (z : X) := if k ≤ d z then s ^ (d z - k) * g z else 0
  let A (k : ℕ) (z : X) := if d z = k then g z else 0
  have br (k s) (hs : s ∈ Icc (0 : ℝ) 1) (z : X) : T k s z ∈ Icc (0 : ℝ) 1 := by
    dsimp [T]; split_ifs
    · exact ⟨mul_nonneg (pow_nonneg hs.1 _) (hg z).1,
        (mul_le_mul_of_nonneg_left (hg z).2 (pow_nonneg hs.1 _)).trans
          (by simpa using pow_le_one₀ (n := d z - k) hs.1 hs.2)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have ba k z : A k z ∈ Icc (0 : ℝ) 1 := by
    dsimp [A]; split_ifs; exacts [hg _, ⟨le_rfl, zero_le_one⟩]
  have step (k s z) : T k s z = A k z + s * T (k + 1) s z := by
    rcases lt_trichotomy (d z) k with lt | eq | gt
    · simp [T, A, lt.ne, show ¬k ≤ d z by omega, show ¬k + 1 ≤ d z by omega]
    · simp [T, A, eq]
    · simp only [T, A, gt.ne', ite_false, gt.le, ite_true, show k + 1 ≤ d z from gt, zero_add]
      rw [show d z - k = (d z - (k + 1)) + 1 by omega, pow_succ]; ring
  have integral_step (P : Measure X) [IsProbabilityMeasure P] (j s) (hs : s ∈ Icc (0 : ℝ) 1) :
      (∫ z, T j s z ∂P) = (∫ z, A j z ∂P) + s * ∫ z, T (j + 1) s z ∂P := by
    simp_rw [step j s]
    rw [integral_add (bounded P (ba j)) ((bounded P (br _ s hs)).const_mul _),
      integral_const_mul]
  have atom (j : ℕ) (e : ∀ s ∈ Ioc (0 : ℝ) 1, (∫ z, T j s z ∂μ) = ∫ z, T j s z ∂η) :
      (∫ z, A j z ∂μ) = ∫ z, A j z ∂η := by
    let s (n : ℕ) := 1 / ((n : ℝ) + 1)
    have hs n : s n ∈ Ioc (0 : ℝ) 1 := ⟨by dsimp [s]; positivity,
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have lim : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have conv (P : Measure X) [IsProbabilityMeasure P] :
        Tendsto (fun n ↦ ∫ z, T j (s n) z ∂P) atTop (𝓝 (∫ z, A j z ∂P)) := by
      have b n := br (j + 1) (s n) (Ioc_subset_Icc_self (hs n))
      have upper n : (∫ z, T (j + 1) (s n) z ∂P) ≤ 1 := by
        simpa using integral_mono (bounded P (b n)) (integrable_const (1 : ℝ)) (fun z ↦ (b n z).2)
      have m := squeeze_zero (fun n ↦ mul_nonneg (hs n).1.le (integral_nonneg (fun z ↦ (b n z).1)))
        (fun n ↦ (mul_le_mul_of_nonneg_left (upper n) (hs n).1.le).trans (mul_one _).le) lim
      simpa only [add_zero, integral_step P j _ (Ioc_subset_Icc_self (hs _))] using
        (tendsto_const_nhds (x := ∫ z, A j z ∂P)).add m
    exact tendsto_nhds_unique (conv μ) ((conv η).congr (fun n ↦ (e _ (hs n)).symm))
  apply atom
  induction k with
  | zero => intro s hs; simpa [T] using h s (Ioc_subset_Icc_self hs)
  | succ k ih =>
    intro s hs; have r := ih s hs
    rw [integral_step μ _ _ (Ioc_subset_Icc_self hs),
      integral_step η _ _ (Ioc_subset_Icc_self hs), atom k ih] at r
    exact mul_left_cancel₀ hs.1.ne' (add_left_cancel r)

private lemma ext_mon (μ η : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (h : ∀ s ∈ Icc (0 : test) 1, (∫ z, mon s z ∂μ) = ∫ z, mon s z ∂η) : μ = η := by
  apply Measure.ext_of_measureReal_singleton; intro v
  have inner (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := peel μ η (fun z ↦ z true)
    (fun z ↦ s ^ (z false)) (fun z ↦ ⟨pow_nonneg hs.1 _, pow_le_one₀ hs.1 hs.2⟩)
    (fun t ht ↦ by
    let b (i : Bool) := if i then t else s
    have hb : b ∈ Icc 0 1 := by
      constructor <;> intro i <;> cases i <;>
        first | exact hs.1 | exact hs.2 | exact ht.1 | exact ht.2
    simpa [mon, b] using h b hb) (v true)
  let g (z : Z) : ℝ := if z true = v true then 1 else 0
  have e := peel μ η (fun z ↦ z false) g
    (fun z ↦ by dsimp [g]; split_ifs <;> constructor <;> norm_num)
    (fun s hs ↦ by simpa [g, mul_ite] using inner s hs) (v false)
  have eq : (fun z : Z ↦ if z false = v false then g z else 0) = ({v} : Set Z).indicator 1 := by
    funext z; by_cases h0 : z false = v false <;> by_cases h1 : z true = v true
    · have hz : z = v := funext fun b ↦ by cases b; exacts [h0, h1]
      simp [hz, g]
    all_goals have ne : z ≠ v := fun a ↦ by subst z; contradiction
              simp [g, Set.indicator, h0, h1, ne]
  simpa only [eq, integral_indicator_one (measurableSet_singleton v)] using e

/-- **Conditional generation law of the survival skeleton.** Let $q$ be the extinction
probability, $0<q<1$. At every depth $k$, the two-type process started from type $i$
has the following joint law: sample the ordinary generation size, independently label
its members mortal with probability $q$, and condition on no immortal member (mortal
root) or at least one immortal member (immortal root). This is an equality of measures
on both counts, including at depth zero, not just equality of means.

Source: Janson, [§21.1, Remark 21.1, pp. 137–138](https://arxiv.org/pdf/1112.0510v1#page=137),
with the finite-generation measure identity proved here; Athreya and Ney, §I.12. -/
public theorem generation_law (h0 : 0 < GaltonWatson.extinctionProb ν)
    (h1 : GaltonWatson.extinctionProb ν < 1) (i : Bool) (k : ℕ) :
    MultitypeGaltonWatson.law (conditioned (mortality ν) ν) i k =
      conditioned (mortality ν) (GaltonWatson.law ν k) i := by
  let q := mortality ν
  let _ (b : Bool) : IsProbabilityMeasure (conditioned q ν b) := valid q ν h0 h1 (fixed ν) b
  let _ := valid q (GaltonWatson.law ν k) h0 h1 (generation_fixed ν k) i
  apply ext_mon; exact generation_pgfs ν k i h0 h1

private lemma mark_atom (q : I) (η : Measure ℕ) (v : Z) :
    (marked q η).real {v} = η.real {v false + v true} * ((v false + v true).choose (v false)) *
      (q : ℝ) ^ (v false) * (1 - q) ^ (v true) := by
  let μ := η ⊗ₘ binomialKernel q
  let f (w : ℕ × ℕ) (b : Bool) := if b then w.1 - w.2 else w.2
  have good : ∀ᵐ w ∂μ, w.2 ≤ w.1 :=
    Measure.ae_compProd_of_ae_ae (Set.to_countable _).measurableSet
      (ae_of_all _ fun n ↦ ae_le_of_hasLaw_binomial HasLaw.id)
  have eq : f ⁻¹' {v} =ᵐ[μ] ({v false + v true} : Set ℕ) ×ˢ {v false} := by
    filter_upwards [good] with w hw; change f w = v ↔ w.1 = v false + v true ∧ w.2 = v false
    constructor
    · intro e; have a := congrFun e false; have b := congrFun e true
      change w.2 = v false at a; change w.1 - w.2 = v true at b; omega
    · rintro ⟨a, b⟩; funext i; cases i <;> simp [f, a, b]
  change (μ.map f).real {v} = _
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),
    measureReal_congr eq, measureReal_def,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, ENNReal.toReal_mul]
  change (binomial _ q).real {v false} * η.real {v false + v true} = _
  rw [binomial_real_singleton, Nat.add_sub_cancel_left]; ring

private lemma cond_atom (q : I) (η : Measure ℕ) [IsProbabilityMeasure η] (i : Bool) (v : Z) :
    (conditioned q η i).real {v} = if tag v = i then
      (marked q η).real {v} / (if i then 1 - pgf id η q else pgf id η q) else 0 := by
  let A := {z : Z | tag z = i}; let μ := marked q η
  have den : μ.real A = (if i then 1 - pgf id η q else pgf id η q) := by
    cases i; exacts [dead_mass q η, alive_mass q η]
  change (ProbabilityTheory.cond μ A).real {v} = _
  rw [← den, measureReal_def, cond_apply (Set.to_countable A).measurableSet]
  by_cases h : tag v = i
  · have e : A ∩ {v} = {v} := inter_eq_right.mpr (singleton_subset_iff.mpr h)
    rw [e, ite_eq_left h, ENNReal.toReal_mul, ENNReal.toReal_inv]
    change (μ.real A)⁻¹ * μ.real {v} = _; ring
  · have e : A ∩ {v} = ∅ := disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr h)
    simp [e, h]

/-- **Joint generation masses.** Assume the original extinction probability satisfies
$0<q<1$. With a mortal root the immortal count is zero almost surely at depth $k$;
with an immortal root it is positive almost surely. For $m$ mortal and $j$ immortal
individuals of the matching type, take the original mass at
$m+j$, times $\binom{m+j}{m}q^m(1-q)^j$, divided by $q$ or $1-q$ respectively.

Source: finite-generation form proved here from Janson,
[§21.1, Remark 21.1, (21.2)–(21.3), p. 138](https://arxiv.org/pdf/1112.0510v1#page=138);
Athreya and Ney, §I.12. -/
public theorem generation_mass (h0 : 0 < GaltonWatson.extinctionProb ν)
    (h1 : GaltonWatson.extinctionProb ν < 1) (i : Bool) (k : ℕ) (v : Z) :
    let q := (mortality ν : ℝ)
    (MultitypeGaltonWatson.law (conditioned (mortality ν) ν) i k).real {v} =
      if decide (v true ≠ 0) = i then (GaltonWatson.law ν k).real {v false + v true} *
        (v false + v true).choose (v false) * q ^ (v false) * (1 - q) ^ (v true) /
          (if i then 1 - q else q) else 0 := by
  dsimp only; rw [generation_law ν h0 h1, cond_atom, mark_atom, generation_fixed]; rfl

/-- **Persistence of the root type.** When both root types have positive probability,
the immortal count at every depth is almost surely positive for an immortal root and zero
for a mortal root. An immortal parent can have more than one immortal child.

Source: Janson, [§21.1, Remark 21.1, p. 138](https://arxiv.org/pdf/1112.0510v1#page=138). -/
public theorem type_at_depth (h0 : 0 < GaltonWatson.extinctionProb ν)
    (h1 : GaltonWatson.extinctionProb ν < 1) (i : Bool) (k : ℕ) :
    ∀ᵐ z ∂MultitypeGaltonWatson.law (conditioned (mortality ν) ν) i k, decide (z true ≠ 0) = i := by
  rw [generation_law ν h0 h1]; exact ae_cond_mem (Set.to_countable _).measurableSet

/-- **Extinction probabilities of the two types.** For an original extinction probability
$0<q<1$, the mortal-root process goes extinct almost surely, and the immortal-root process
has extinction probability zero. For the mortal root the probability that generation $k$ is
empty is the original empty-generation probability divided by $q$.

Source: Janson, [§21.1, Remark 21.1, p. 138](https://arxiv.org/pdf/1112.0510v1#page=138);
proved here with the one-type and multitype generation limits. -/
public theorem extinction_types (h0 : 0 < GaltonWatson.extinctionProb ν)
    (h1 : GaltonWatson.extinctionProb ν < 1) :
    MultitypeGaltonWatson.extinctionProb (conditioned (mortality ν) ν) false = 1 ∧
    MultitypeGaltonWatson.extinctionProb (conditioned (mortality ν) ν) true = 0 := by
  let q := mortality ν; let K := conditioned q ν
  let _ (i : Bool) : IsProbabilityMeasure (K i) := valid q ν h0 h1 (fixed ν) i
  have dead k : (MultitypeGaltonWatson.law K false k).real {0} =
      (GaltonWatson.law ν k).real {0} / q := by
    simpa [q, K] using generation_mass ν h0 h1 false k 0
  have alive k : (MultitypeGaltonWatson.law K true k).real {0} = 0 := by
    simpa [q, K] using generation_mass ν h0 h1 true k 0
  constructor
  · apply tendsto_nhds_unique (MultitypeGaltonWatson.tendsto_law_real_zero K false); simp_rw [dead]
    simpa [q, mortality, h0.ne'] using (GaltonWatson.tendsto_law_real_zero ν).div_const (q : ℝ)
  · apply tendsto_nhds_unique (MultitypeGaltonWatson.tendsto_law_real_zero K true)
    simp_rw [alive]; exact tendsto_const_nhds

/-- **Root-type mixing weights at every generation.** If one marks the ordinary
$k$th generation independently with extinction probability $q$, the event of no
immortal descendants has probability $q$, not $q^k$; its complement has probability
$1-q$. This holds even for $q=0$ or $q=1$.

Source: fixed-point consequence of Janson,
[§21.1, Remark 21.1, pp. 137–138](https://arxiv.org/pdf/1112.0510v1#page=137). -/
public theorem root_weights (k : ℕ) :
    let q := mortality ν
    let M := marked q (GaltonWatson.law ν k)
    M.real {z | z true = 0} = q ∧ M.real {z | 0 < z true} = 1 - (q : ℝ) := by
  intro q M
  have hd := dead_mass q (GaltonWatson.law ν k); have hi := alive_mass q (GaltonWatson.law ν k)
  rw [generation_fixed] at hd hi
  exact ⟨by simpa [tag] using hd, by simpa [tag, Nat.pos_iff_ne_zero] using hi⟩

/-- **Conditioned generation laws are probabilities.** When $0<q<1$, both conditioning
events have positive probability at every depth. The two-type generation laws therefore
have unit mass, including when some offspring counts have zero probability.

Source: consequence of the root-type weights in Janson,
[§21.1, Remark 21.1](https://arxiv.org/pdf/1112.0510v1#page=137). -/
public theorem generation_probability (h0 : 0 < GaltonWatson.extinctionProb ν)
    (h1 : GaltonWatson.extinctionProb ν < 1) (i : Bool) (k : ℕ) :
    IsProbabilityMeasure (MultitypeGaltonWatson.law (conditioned (mortality ν) ν) i k) := by
  rw [generation_law ν h0 h1]; exact valid _ _ h0 h1 (generation_fixed ν k) i

/-- **Forgetting the types recovers the original generation.** First draw the root type
with probabilities $q,1-q$, then draw the corresponding two-type population at depth
$k$ and add its two counts. The resulting measure is the original generation-size law.
Both types have positive probability here.

Source: marginal mixture consequence proved here from Janson,
[§21.1, Remark 21.1, pp. 137–138](https://arxiv.org/pdf/1112.0510v1#page=137). -/
public theorem recover_generation (h0 : 0 < GaltonWatson.extinctionProb ν)
    (h1 : GaltonWatson.extinctionProb ν < 1) (k : ℕ) :
    let q := mortality ν
    let L := MultitypeGaltonWatson.law (conditioned q ν)
    let total (z : Z) := z false + z true
    ENNReal.ofReal q • (L false k).map total +
      ENNReal.ofReal (1 - (q : ℝ)) • (L true k).map total = GaltonWatson.law ν k := by
  intro q L total; let η := GaltonWatson.law ν k; let μ := marked q η
  let A : Set Z := {z | tag z = false}
  have a : μ A = ENNReal.ofReal q := by
    rw [← ofReal_measureReal (measure_ne_top _ _), dead_mass, generation_fixed]
  have b : μ Aᶜ = ENNReal.ofReal (1 - (q : ℝ)) := by
    rw [← ofReal_measureReal (measure_ne_top _ _),
      probReal_compl_eq_one_sub (Set.to_countable A).measurableSet,
      dead_mass, generation_fixed]
  have e : {z : Z | tag z = true} = Aᶜ := by ext; simp [A]
  have recov : μ.map total = η := by
    change ((η ⊗ₘ binomialKernel q).map _).map total = η
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have good : ∀ᵐ w ∂(η ⊗ₘ binomialKernel q), w.2 ≤ w.1 :=
      Measure.ae_compProd_of_ae_ae (Set.to_countable _).measurableSet
        (ae_of_all _ fun n ↦ ae_le_of_hasLaw_binomial HasLaw.id)
    convert! Measure.fst_compProd (μ := η) (κ := binomialKernel q) using 1
    change _ = Measure.map Prod.fst _; apply Measure.map_congr; filter_upwards [good] with w hw
    change w.2 + (w.1 - w.2) = w.1; omega
  ext u hu
  change (ENNReal.ofReal q • (L false k).map total +
      ENNReal.ofReal (1 - (q : ℝ)) • (L true k).map total) u = η u
  rw [add_apply, smul_apply, smul_apply, Measure.map_apply (measurable_of_countable _) hu,
    Measure.map_apply (measurable_of_countable _) hu, ← a, ← b]
  dsimp only [L]; rw [generation_law ν h0 h1, generation_law ν h0 h1]
  change μ A * ProbabilityTheory.cond μ A _ +
      μ Aᶜ * ProbabilityTheory.cond μ {z | tag z = true} _ = η u
  rw [e, mul_comm (μ A), mul_comm (μ Aᶜ),
    cond_add_cond_compl_eq (Set.to_countable A).measurableSet,
    ← Measure.map_apply (measurable_of_countable total) hu, recov]

/-- **Finite look-ahead marking parameter.** A line is marked mortal when it is
already extinct $h$ generations later. Its probability is the actual zero atom of the
original generation law, and this parameter increases to eventual extinction.

Source: Janson, [§21.2, pp. 138–139](https://arxiv.org/pdf/1112.0510v1#page=138),
on height conditioning; defined here using the existing generation laws. -/
@[expose] public def finiteMortality (h : ℕ) : I :=
  ⟨(GaltonWatson.law ν h).real {0}, measureReal_nonneg, measureReal_le_one⟩

/-- **Marks from actual descendant counts.** With $n$ independent descendant trees,
sample their generation sizes $h$ steps later. The number of these lines that have died
out is binomial with parameters $n$ and $q_h=\Pr(Z_h=0)$. This identifies the marks
used for finite look-ahead without introducing an infinite-tree sample space.

Source: branching-property interpretation of the finite-height conditioning in Janson,
[§21.2, pp. 138–139](https://arxiv.org/pdf/1112.0510v1#page=138). -/
public theorem finite_marks (n h : ℕ) :
    HasLaw (fun w : Fin n → ℕ ↦ {i | w i = 0}.ncard) (binomial n (finiteMortality ν h))
      (Measure.pi (fun _ : Fin n ↦ GaltonWatson.law ν h)) := by
  let μ := GaltonWatson.law ν h
  let P := Measure.pi (fun _ : Fin n ↦ μ)
  let E (i : Fin n) := {w : Fin n → ℕ | w i = 0}
  have m (i) : MeasurableSet (E i) := measurable_pi_apply i (measurableSet_singleton 0)
  have ind : iIndepFun (fun i (w : Fin n → ℕ) ↦ w i) P :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have sets : iIndepSet E P := (iIndepSet_iff_meas_biInter m).mpr (fun S ↦
    ind.measure_inter_preimage_eq_mul S (sets := fun _ ↦ ({0} : Set ℕ))
      (fun _ _ ↦ measurableSet_singleton _))
  apply sets.hasLaw_ncard_binomial m; intro i
  exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw.measureReal_eq
    (p := fun j ↦ j = 0) (measurableSet_singleton 0)

private lemma finite_normalizer (k h : ℕ) : pgf id (GaltonWatson.law ν k) (finiteMortality ν h) =
    (GaltonWatson.law ν (k + h)).real {0} := by
  rw [GaltonWatson.pgf_law ν k (finiteMortality ν h).2, GaltonWatson.law_real_zero,
    Function.iterate_add_apply]
  exact congrArg _ (GaltonWatson.law_real_zero ν h)

/-- **Generation mass at a finite look-ahead.** Write $q_h$ for the probability
that a single line has died out by depth $h$. Mark the $k$th generation using $q_h$
and condition on the indicated root type. The numerator is the generation-size atom
and binomial marking weight; the mortal denominator is the actual empty-generation
probability at $k+h$, and the survivor denominator its complement. These are finite-horizon
labels, not assertions of eventual survival. A null conditioning event gives the zero measure.

Source: finite-horizon specialization derived here from Janson,
[§§21.1–21.2, pp. 137–138](https://arxiv.org/pdf/1112.0510v1#page=138). -/
public theorem finite_horizon_mass (h k : ℕ) (i : Bool) (v : Z) :
    let p := (finiteMortality ν h : ℝ)
    let e := (GaltonWatson.law ν (k + h)).real {0}
    (conditioned (finiteMortality ν h) (GaltonWatson.law ν k) i).real {v} =
      if decide (v true ≠ 0) = i then (GaltonWatson.law ν k).real {v false + v true} *
        (v false + v true).choose (v false) * p ^ (v false) * (1 - p) ^ (v true) /
          (if i then 1 - e else e) else 0 := by
  dsimp only; rw [cond_atom, mark_atom, finite_normalizer]; rfl

/-- **Conditioning on finite look-ahead converges to the skeleton.** At a fixed depth
$k$, mark each of the ordinary individuals by whether it has descendants $h$ generations
later. Given the count at $k$, these marks are independent by the branching property.
Condition on none or at least one surviving line. As $h\to\infty$, each joint atom
converges to the corresponding atom of the mortal- or immortal-root two-type process,
provided $0<q<1$. A null event at a small horizon uses the totalized conditional law.

Source: finite-generation marking calculation derived here from Janson,
[§§21.1–21.2, Remark 21.1 and (21.4), pp. 137–138](https://arxiv.org/pdf/1112.0510v1#page=138). -/
public theorem finite_horizon_limit (h0 : 0 < GaltonWatson.extinctionProb ν)
    (h1 : GaltonWatson.extinctionProb ν < 1) (i : Bool) (k : ℕ) (v : Z) :
    Tendsto (fun h ↦ (conditioned (finiteMortality ν h) (GaltonWatson.law ν k) i).real {v}) atTop
      (𝓝 ((MultitypeGaltonWatson.law (conditioned (mortality ν) ν) i k).real {v})) := by
  have lim := GaltonWatson.tendsto_law_real_zero ν
  have p : Tendsto (fun h ↦ (finiteMortality ν h : ℝ)) atTop (𝓝 (mortality ν : ℝ)) := lim
  have d : Tendsto (fun h ↦ (GaltonWatson.law ν (k + h)).real {0}) atTop (𝓝 (mortality ν : ℝ)) :=
    lim.comp (tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop b).mono fun h (hh : b ≤ h) ↦ by
      change b ≤ k + h; omega)
  simp_rw [cond_atom, mark_atom, finite_normalizer]; rw [generation_mass ν h0 h1]
  by_cases ok : tag v = i
  · have eq : decide (v true ≠ 0) = i := ok
    simp only [ok, eq, ite_true]
    let c := (GaltonWatson.law ν k).real {v false + v true} *
      ((v false + v true).choose (v false) : ℝ)
    have top := (((tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := c)).mul
      (p.pow (v false))).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub p).pow (v true)))
    cases i
    · exact top.div d h0.ne'
    · exact top.div ((tendsto_const_nhds (x := (1 : ℝ))).sub d) (sub_pos.mpr h1).ne'
  · simp [tag] at ok; cases i <;> simp_all [tag]

end MathlibExt.Probability.SurvivalSkeleton
