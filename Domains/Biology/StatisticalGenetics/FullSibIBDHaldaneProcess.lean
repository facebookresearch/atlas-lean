/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.FullSibIBDVariance
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Independence.InfinitePi

/-!
# Full-sib inheritance from Poisson crossover processes

`FullSibHaldaneModel` asks for a jointly measurable process of inheritance vectors with the
two-locus laws of Haldane's model of crossing over. This module constructs one, for every finite
family of autosomes and every family of map lengths, from Haldane's model itself: in each meiosis
and along each autosome the crossovers form a Poisson process of rate `1` per Morgan,
independently of everything else, and the grandparental origin transmitted at position `x ≥ 0`
is a fair coin, the origin at `x = 0`, changed at each crossover in `[0, x]`.

Between two loci at distance `d` the number of crossovers is Poisson of mean `d`, independent of
the number before the first locus, and it is odd with probability `haldane d` (Haldane's map
function), so each meiosis changes its origin between the two loci with probability
`haldane d`, independently of its origin at the first locus, which is uniform. Different
meioses and different autosomes are independent. These are the two-locus laws that
`FullSibHaldaneModel` records.

## Main definitions

* `haldaneSibMeasure ι`: the product, over autosomes `k : ι` and meioses `j : Fin 4`, of the law
  of a fair coin and of a sequence of independent rate-`1` exponential interarrival times.
* `haldaneSibModel ι l`: the inheritance process this measure defines, as a
  `FullSibHaldaneModel (haldaneSibMeasure ι) l`.

The Poisson processes are the counting processes of exponential interarrival times
(`ProbabilityTheory.PoissonProcess.count`), whose increments over consecutive intervals are
independent and Poisson (`ProbabilityTheory.PoissonProcess.hasLaw_count_increments`).

## References

* J. B. S. Haldane, *The combination of linkage values, and the calculation of distances
  between the loci of linked factors*, J. Genet. 8 (1919), 299–309.
* E. S. Lander and P. Green, *Construction of multilocus genetic linkage maps in humans*,
  Proc. Natl. Acad. Sci. USA 84 (1987), 2363–2367.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.PopulationGenetics.Linkage (haldane haldane_lt_half haldane_nonneg
  poissonMeasure_real_odd)
open WantedExt.Biology.StatisticalGenetics.LanderGreenWanted (InheritanceVector transition
  uniformPrior transition_kronecker_stochastic)
open scoped NNReal ENNReal

namespace MathlibExt.Biology.StatisticalGenetics.FullSibIBD

namespace HaldaneProcess

local instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

local instance : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
  ⟨by simp [Measure.uniformOfFinset_apply, ENNReal.div_self]⟩

-- The interarrival times.
private noncomputable abbrev gaps : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => expMeasure 1

private abbrev T : ℕ → (ℕ → ℝ) → ℝ := fun i t => t i

private lemma hasLaw_T (i : ℕ) : HasLaw (T i) (expMeasure ((1 : ℝ≥0) : ℝ)) gaps :=
  ⟨(measurable_pi_apply i).aemeasurable, by
    simpa using Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) i⟩

private lemma iIndepFun_T : iIndepFun T gaps :=
  iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1) (X := fun _ => id)
    (fun _ => measurable_id)

-- The number of crossovers in `[0, t]`.
private noncomputable abbrev N (t : ℝ≥0) (ω : ℕ → ℝ) : ℕ := PoissonProcess.count T t ω

private lemma parity_law (x y : ℝ≥0) (hxy : x ≤ y) (c c' : Bool) :
    gaps {ω | decide (Odd (N x ω)) = c ∧ decide (Odd (N y ω)) = c'} =
      Po(x) {n | decide (Odd n) = c} * Po(y - x) {n | decide (Odd n) = xor c c'} := by
  set t : Fin 3 → ℝ≥0 := ![0, x, y] with ht
  have hmono : Monotone t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hl := PoissonProcess.hasLaw_count_increments one_pos hasLaw_T iIndepFun_T 2 t hmono
  set B : Set (Fin 2 → ℕ) :=
    Set.univ.pi ![{n | decide (Odd n) = c}, {n | decide (Odd n) = xor c c'}] with hBdef
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun i => MeasurableSet.of_discrete
  have hae : {ω | decide (Odd (N x ω)) = c ∧ decide (Odd (N y ω)) = c'} =ᵐ[gaps]
      (fun ω (i : Fin 2) => PoissonProcess.count T (t i.succ) ω -
        PoissonProcess.count T (t i.castSucc) ω) ⁻¹' B := by
    filter_upwards [PoissonProcess.ae_count_zero one_pos hasLaw_T,
      PoissonProcess.ae_count_monotone one_pos hasLaw_T iIndepFun_T] with ω h0 hm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hm hxy)
    simp only [N] at hd ⊢
    simp only [mem_ofPred_eq, mem_preimage, hBdef, mem_univ_pi, Fin.forall_fin_two, t,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.castSucc_zero, Fin.castSucc_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h0, Nat.sub_zero, hd, Nat.add_sub_cancel_left]
    by_cases ha : Odd (PoissonProcess.count T x ω) <;> by_cases hdd : Odd d <;>
      cases c <;> cases c' <;> simp [ha, hdd, Nat.odd_add, ← Nat.not_odd_iff_even]
  rw [measure_congr hae, ← Measure.map_apply_of_aemeasurable hl.aemeasurable hB, hl.map_eq,
    Measure.pi_pi, Fin.prod_univ_two]
  simp [t]

private lemma measurable_N_joint :
    Measurable (fun p : ℝ × (ℕ → ℝ) => N p.1.toNNReal p.2) := by
  change Measurable (fun p : ℝ × (ℕ → ℝ) =>
    {n | PoissonProcess.arrivalTime T (n + 1) p.2 ≤ ((p.1.toNNReal : ℝ≥0) : ℝ)}.ncard)
  refine measurable_ncard.comp (Measurable.of_mem fun n => ?_)
  simp only [mem_ofPred_eq]
  refine measurableSet_setOfPred.1 (measurableSet_le ?_ ?_)
  · exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd
  · exact (measurable_real_toNNReal.comp measurable_fst).coe_nnreal_real

private lemma measurable_N (t : ℝ≥0) : Measurable (N t) := by
  have h : N t = (fun p : ℝ × (ℕ → ℝ) => N p.1.toNNReal p.2) ∘ fun ω => ((t : ℝ), ω) := by
    funext ω
    simp
  rw [h]
  exact measurable_N_joint.comp (measurable_const.prodMk measurable_id)

-- The law of one meiosis: a fair coin and independent exponential interarrival times.
private noncomputable abbrev meiosis : Measure (Bool × (ℕ → ℝ)) :=
  (Measure.uniformOfFinset (Finset.univ : Finset Bool)).prod gaps

private lemma coin_singleton (b : Bool) :
    Measure.uniformOfFinset (Finset.univ : Finset Bool) {b} = 2⁻¹ := by
  simp

private lemma poisson_odd_add (d : ℝ≥0) (a : Bool) :
    Po(d) {n | decide (Odd n) = xor true a} + Po(d) {n | decide (Odd n) = xor false a} = 1 := by
  rw [← measure_union _ MeasurableSet.of_discrete]
  · convert measure_univ (μ := Po(d))
    ext n
    cases a <;> by_cases h : Odd n <;> simp [h, -Nat.not_odd_iff_even]
  · rw [Set.disjoint_left]
    intro n h1 h2
    simp only [mem_ofPred_eq] at h1 h2
    cases a <;> simp_all

private lemma meiosis_pair (x y : ℝ≥0) (hxy : x ≤ y) (a b : Bool) :
    meiosis {s | xor s.1 (decide (Odd (N x s.2))) = a ∧ xor s.1 (decide (Odd (N y s.2))) = b} =
      2⁻¹ * Po(y - x) {n | decide (Odd n) = xor a b} := by
  have hS : MeasurableSet
      {s : Bool × (ℕ → ℝ) | xor s.1 (decide (Odd (N x s.2))) = a ∧
        xor s.1 (decide (Odd (N y s.2))) = b} := by
    have hx : Measurable fun s : Bool × (ℕ → ℝ) => xor s.1 (decide (Odd (N x s.2))) :=
      (Measurable.of_discrete (f := fun q : Bool × ℕ => xor q.1 (decide (Odd q.2)))).comp
        (measurable_fst.prodMk ((measurable_N x).comp measurable_snd))
    have hy : Measurable fun s : Bool × (ℕ → ℝ) => xor s.1 (decide (Odd (N y s.2))) :=
      (Measurable.of_discrete (f := fun q : Bool × ℕ => xor q.1 (decide (Odd q.2)))).comp
        (measurable_fst.prodMk ((measurable_N y).comp measurable_snd))
    exact (hx (measurableSet_singleton a)).inter (hy (measurableSet_singleton b))
  have hslice : ∀ c₀ : Bool, Prod.mk c₀ ⁻¹'
      {s : Bool × (ℕ → ℝ) | xor s.1 (decide (Odd (N x s.2))) = a ∧
        xor s.1 (decide (Odd (N y s.2))) = b} =
      {ω | decide (Odd (N x ω)) = xor c₀ a ∧ decide (Odd (N y ω)) = xor c₀ b} := by
    intro c₀
    ext ω
    simp only [mem_preimage, mem_ofPred_eq]
    cases c₀ <;> cases a <;> cases b <;> simp
  have hxx : ∀ c₀ : Bool, xor (xor c₀ a) (xor c₀ b) = xor a b := by
    intro c₀
    cases c₀ <;> cases a <;> cases b <;> rfl
  rw [Measure.prod_apply hS, lintegral_fintype, Fintype.sum_bool, coin_singleton,
    coin_singleton, hslice, hslice, parity_law x y hxy, parity_law x y hxy, hxx, hxx]
  calc Po(x) {n | decide (Odd n) = xor true a} * Po(y - x) {n | decide (Odd n) = xor a b} * 2⁻¹ +
        Po(x) {n | decide (Odd n) = xor false a} * Po(y - x) {n | decide (Odd n) = xor a b} *
          2⁻¹
      = (Po(x) {n | decide (Odd n) = xor true a} + Po(x) {n | decide (Odd n) = xor false a}) *
          Po(y - x) {n | decide (Odd n) = xor a b} * 2⁻¹ := by ring
    _ = 2⁻¹ * Po(y - x) {n | decide (Odd n) = xor a b} := by
        rw [poisson_odd_add, one_mul, mul_comm]

private lemma poisson_real_xor (d : ℝ≥0) (a b : Bool) :
    Po(d).real {n | decide (Odd n) = xor a b} = if a = b then 1 - haldane d else haldane d := by
  by_cases hab : a = b
  · subst hab
    have hset : {n : ℕ | decide (Odd n) = xor a a} = {n | Odd n}ᶜ := by
      ext n
      simp
    rw [ite_eq_left rfl, hset, measureReal_compl MeasurableSet.of_discrete, probReal_univ,
      poissonMeasure_real_odd]
  · have hset : {n : ℕ | decide (Odd n) = xor a b} = {n | Odd n} := by
      ext n
      cases a <;> cases b <;> simp_all
    rw [ite_eq_right hab, hset, poissonMeasure_real_odd]

private lemma meiosis_pair_real_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (a b : Bool) :
    meiosis.real {s | xor s.1 (decide (Odd (N x.toNNReal s.2))) = a ∧
        xor s.1 (decide (Odd (N y.toNNReal s.2))) = b} =
      1 / 2 * (if a = b then 1 - haldane |x - y| else haldane |x - y|) := by
  have hle : x.toNNReal ≤ y.toNNReal := Real.toNNReal_le_toNNReal hxy
  have hd : ((y.toNNReal - x.toNNReal : ℝ≥0) : ℝ) = |x - y| := by
    rw [NNReal.coe_sub hle, Real.coe_toNNReal _ (hx.trans hxy), Real.coe_toNNReal _ hx,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
  rw [measureReal_def, meiosis_pair _ _ hle, ENNReal.toReal_mul, ← measureReal_def,
    poisson_real_xor, hd]
  norm_num

private lemma meiosis_pair_real {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : Bool) :
    meiosis.real {s | xor s.1 (decide (Odd (N x.toNNReal s.2))) = a ∧
        xor s.1 (decide (Odd (N y.toNNReal s.2))) = b} =
      1 / 2 * (if a = b then 1 - haldane |x - y| else haldane |x - y|) := by
  rcases le_total x y with hxy | hyx
  · exact meiosis_pair_real_of_le hx hxy a b
  · have h := meiosis_pair_real_of_le hy hyx b a
    have hset : {s : Bool × (ℕ → ℝ) | xor s.1 (decide (Odd (N x.toNNReal s.2))) = a ∧
        xor s.1 (decide (Odd (N y.toNNReal s.2))) = b} =
        {s | xor s.1 (decide (Odd (N y.toNNReal s.2))) = b ∧
          xor s.1 (decide (Odd (N x.toNNReal s.2))) = a} := by
      ext s
      exact and_comm
    rw [hset, h, abs_sub_comm]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, Ne.symm hab]

private lemma meiosis_single_real {x : ℝ} (hx : 0 ≤ x) (a : Bool) :
    meiosis.real {s | xor s.1 (decide (Odd (N x.toNNReal s.2))) = a} = 1 / 2 := by
  have h := meiosis_pair_real hx hx a a
  simp only [and_self, sub_self, abs_zero, ite_true] at h
  rw [h, MathlibExt.Biology.PopulationGenetics.Linkage.haldane]
  norm_num

variable {ι : Type*}

-- The grandparental origin of meiosis `j` at position `x` of autosome `k`.
private noncomputable abbrev originAt (ω : ι × Fin 4 → Bool × (ℕ → ℝ)) (k : ι) (x : ℝ)
    (j : Fin 4) : Bool :=
  xor (ω (k, j)).1 (decide (Odd (N x.toNNReal (ω (k, j)).2)))

private lemma measurable_originAt (k : ι) :
    Measurable fun p : ℝ × (ι × Fin 4 → Bool × (ℕ → ℝ)) => fun j => originAt p.2 k p.1 j := by
  refine measurable_pi_iff.2 fun j => ?_
  have hc : Measurable fun p : ℝ × (ι × Fin 4 → Bool × (ℕ → ℝ)) => p.2 (k, j) :=
    (measurable_pi_apply (k, j)).comp measurable_snd
  exact (Measurable.of_discrete (f := fun q : Bool × ℕ => xor q.1 (decide (Odd q.2)))).comp
    (hc.fst.prodMk (measurable_N_joint.comp (measurable_fst.prodMk hc.snd)))

private lemma half_pow_four : (1 / 2 : ℝ) ^ 4 = uniformPrior 4 := by
  norm_num [uniformPrior]

private lemma pair_same [Fintype ι] (k : ι) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (v w : InheritanceVector 4) :
    (Measure.pi fun _ : ι × Fin 4 => meiosis).real
      {ω | (fun j => originAt ω k x j) = v ∧ (fun j => originAt ω k y j) = w} =
      uniformPrior 4 * transition (haldane |x - y|) v w := by
  classical
  set S : ι × Fin 4 → Set (Bool × (ℕ → ℝ)) := fun c => if c.1 = k then
    {s | xor s.1 (decide (Odd (N x.toNNReal s.2))) = v c.2 ∧
      xor s.1 (decide (Odd (N y.toNNReal s.2))) = w c.2} else univ with hS
  have hset : {ω : ι × Fin 4 → Bool × (ℕ → ℝ) |
      (fun j => originAt ω k x j) = v ∧ (fun j => originAt ω k y j) = w} = Set.univ.pi S := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ_pi, hS, funext_iff]
    constructor
    · rintro ⟨h1, h2⟩ ⟨k', j⟩
      by_cases hk : k' = k
      · subst hk
        simpa using ⟨h1 j, h2 j⟩
      · simp [hk]
    · intro h
      have h' : ∀ j, xor (ω (k, j)).1 (decide (Odd (N x.toNNReal (ω (k, j)).2))) = v j ∧
          xor (ω (k, j)).1 (decide (Odd (N y.toNNReal (ω (k, j)).2))) = w j := fun j => by
        simpa using h (k, j)
      exact ⟨fun j => (h' j).1, fun j => (h' j).2⟩
  rw [hset, measureReal_def, Measure.pi_pi, Fintype.prod_prod_type,
    Finset.prod_eq_single k (fun k' _ hk' => by simp [hS, hk']) (fun h => absurd
      (Finset.mem_univ k) h)]
  simp only [hS, ite_true]
  rw [ENNReal.toReal_prod]
  simp_rw [← measureReal_def, meiosis_pair_real hx hy]
  rw [(transition_kronecker_stochastic 4 _ (haldane_nonneg (abs_nonneg _))
    (haldane_lt_half _).le).1 v w, Fin.prod_univ_four, Fin.prod_univ_four, ← half_pow_four]
  ring

private lemma pair_ne [Fintype ι] {k k' : ι} (hkk : k ≠ k') {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (v w : InheritanceVector 4) :
    (Measure.pi fun _ : ι × Fin 4 => meiosis).real
      {ω | (fun j => originAt ω k x j) = v ∧ (fun j => originAt ω k' y j) = w} =
      uniformPrior 4 * uniformPrior 4 := by
  classical
  set S : ι × Fin 4 → Set (Bool × (ℕ → ℝ)) := fun c =>
    if c.1 = k then {s | xor s.1 (decide (Odd (N x.toNNReal s.2))) = v c.2}
    else if c.1 = k' then {s | xor s.1 (decide (Odd (N y.toNNReal s.2))) = w c.2}
    else univ with hS
  have hset : {ω : ι × Fin 4 → Bool × (ℕ → ℝ) |
      (fun j => originAt ω k x j) = v ∧ (fun j => originAt ω k' y j) = w} =
      Set.univ.pi S := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ_pi, hS, funext_iff]
    constructor
    · rintro ⟨h1, h2⟩ ⟨k'', j⟩
      by_cases hk : k'' = k
      · subst hk
        simpa using h1 j
      · by_cases hk' : k'' = k'
        · subst hk'
          simpa [hk] using h2 j
        · simp [hk, hk']
    · intro h
      exact ⟨fun j => by simpa using h (k, j), fun j => by simpa [Ne.symm hkk] using h (k', j)⟩
  have hfac : ∀ k'', (∏ j, meiosis (S (k'', j))).toReal =
      (if k'' = k then (1 / 2 : ℝ) ^ 4 else 1) * (if k'' = k' then (1 / 2 : ℝ) ^ 4 else 1) := by
    intro k''
    rw [ENNReal.toReal_prod]
    by_cases hk : k'' = k
    · subst hk
      simp only [hS, ite_true, hkk, ite_false, mul_one]
      simp_rw [← measureReal_def, meiosis_single_real hx]
      simp
    · by_cases hk' : k'' = k'
      · subst hk'
        simp only [hS, hk, ite_false, ite_true, one_mul]
        simp_rw [← measureReal_def, meiosis_single_real hy]
        simp
      · simp [hS, hk, hk']
  rw [hset, measureReal_def, Measure.pi_pi, Fintype.prod_prod_type, ENNReal.toReal_prod]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq', ← half_pow_four]
  simp

end HaldaneProcess

/-- **Poisson crossover law of full-sib inheritance**: for a finite family `ι` of autosomes,
the product over the autosomes `k` and the four meioses `j` of the law of a fair coin, the
grandparental origin of meiosis `j` at the start `x = 0` of autosome `k`, and of an independent
sequence of independent rate-`1` exponential interarrival times of the crossovers along
autosome `k` in meiosis `j`. -/
noncomputable def haldaneSibMeasure (ι : Type*) [Fintype ι] :
    Measure (ι × Fin 4 → Bool × (ℕ → ℝ)) :=
  Measure.pi fun _ => (Measure.uniformOfFinset (Finset.univ : Finset Bool)).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure 1)

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (haldaneSibMeasure ι) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    ⟨by simp [Measure.uniformOfFinset_apply, ENNReal.div_self]⟩
  unfold haldaneSibMeasure
  infer_instance

end MathlibExt.Biology.StatisticalGenetics.FullSibIBD

end

/-! The model's proofs use the private lemmas above, so its body is not exposed. -/

public section

namespace MathlibExt.Biology.StatisticalGenetics.FullSibIBD

open MeasureTheory ProbabilityTheory HaldaneProcess

/-- **Poisson crossover model of full-sib inheritance**: under `haldaneSibMeasure ι`, the
grandparental origin transmitted by meiosis `j` at position `x ≥ 0` of autosome `k` is the coin
of `(k, j)` changed once at each crossover in `[0, x]`, the crossovers being the arrivals
(`PoissonProcess.count`) of the rate-`1` Poisson process of `(k, j)`. These inheritance
vectors form a `FullSibHaldaneModel` for every family of map lengths `l`: the two-locus laws of
Haldane's model hold, since the number of crossovers between two loci at distance `d` is
Poisson of mean `d` and odd with probability `haldane d`. -/
noncomputable def haldaneSibModel (ι : Type*) [Fintype ι] (l : ι → ℝ) :
    FullSibHaldaneModel (haldaneSibMeasure ι) l where
  vec k x ω j := xor (ω (k, j)).1
    (decide (Odd (PoissonProcess.count (fun i t => t i) x.toNNReal (ω (k, j)).2)))
  measurable_vec k := by
    have h := measurable_originAt (ι := ι) k
    exact h
  measureReal_vec_eq_vec_eq k x hx y hy v w := by
    have h := pair_same (ι := ι) k hx.1 hy.1 v w
    exact h
  measureReal_vec_eq_vec_eq_of_ne k k' hkk x hx y hy v w := by
    have h := pair_ne (ι := ι) hkk hx.1 hy.1 v w
    exact h

end MathlibExt.Biology.StatisticalGenetics.FullSibIBD

end
