/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Probability.Independence.Integration
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Achievability of the information limit on rings

In the namespace `WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted`,
`ringGraph_exists_worstCaseError_tendsto_zero` proves the achievability half of the
information limit for exact recovery of binary labels on rings from noisy pairwise parities,
in the model of `Domains.Biology.ComputationalBiology.CommunityRecoveryLocality`.

## Main results

* `ringGraph_exists_worstCaseError_tendsto_zero`: for `0 < θ < 1/2`, `ε > 0` and `c > 0`, if
  eventually `r n ≥ c (log n) ^ 3` and the expected sample size of `ringGraph n (r n)` is at least
  `(1 + ε) ringThreshold n θ`, then some estimators have worst-case error probability tending
  to `0`.

## Proof outline

The estimators are maximum-likelihood estimators. The probability that a labelling `x'` is at
least as likely as the truth `X` is at most the product over the edges of the Bhattacharyya
coefficients of the laws of the samples of each edge; this coefficient is `1` on edges where `x'`
and `X` have the same parity and `w = exp (-λ (1 - 2 √(θ (1 - θ))))` elsewhere. A union bound
over `x'` bounds the error probability by the sum of `w ^ cut(T)` over the non-constant
labellings `T`, with `cut(T)` the number of edges cut by `T`.

This sum is bounded by cutting the ring into blocks of length about `r / 3`. A labelling is
encoded by its impure double blocks, its isolated defects (vertices far from impure blocks whose
label is the minority one), the majority labels of the blocks and the labels near impure blocks.
Each defect has almost all of its `2 r` neighbours with the other label, and each impure double
block cuts on the order of `r ^ 2` edges. Above the threshold, `w ^ (2 r)` is at most
`n ^ (-(1 + ε / 2))`, so both contributions vanish.

## References

* Yuxin Chen, Govinda Kamath, Changho Suh and David Tse, "Community Recovery in Graphs with
  Locality", ICML 2016, PMLR 48; preprint arXiv:1602.03828, Theorem 1 (achievability part),
  equations (5)–(6).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

open Filter Topology
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open scoped NNReal

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

/-! ### The likelihood and the maximum-likelihood estimator -/

private theorem countable_sampleList : Countable (SampleList Bool) :=
  Function.Injective.countable (f := SampleList.toList) (by rintro ⟨a⟩ ⟨b⟩ h; cases h; rfl)

private def sampleListEquiv : SampleList Bool ≃ List Bool where
  toFun := SampleList.toList
  invFun := SampleList.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem map_mk_apply' (q : PMF (List Bool)) (s : SampleList Bool) :
    q.map SampleList.mk s = q s.toList := by
  rw [PMF.map_apply, tsum_eq_single s.toList]
  · exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
  · intro l hl
    have hs : s ≠ SampleList.mk l := fun h => hl (by rw [h])
    exact ite_eq_right_of_eq_false _ _ (eq_false hs)

/-- Mass of the samples `s` on one edge of parity `b`. -/
private noncomputable def edgeMass (lam : ℝ≥0) (θ : unitInterval) (b : Bool)
    (s : SampleList Bool) : ℝ≥0∞ :=
  poissonSamples lam (noisyBit θ b) s.toList

private theorem edgeMass_ne_top (lam : ℝ≥0) (θ : unitInterval) (b : Bool) (s : SampleList Bool) :
    edgeMass lam θ b s ≠ ∞ :=
  PMF.apply_ne_top _ _

private theorem edgeMeasure_singleton (lam : ℝ≥0) (θ : unitInterval) (b : Bool)
    (s : SampleList Bool) :
    ((poissonSamples lam (noisyBit θ b)).map SampleList.mk).toMeasure {s} =
      edgeMass lam θ b s := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), map_mk_apply']
  rfl

variable {V : Type*} [Fintype V]

/-- The likelihood of the labelling `x` given the samples `y`. -/
private noncomputable def lik (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0)
    (θ : unitInterval) (x : V → Bool) (y : G.edgeSet → SampleList Bool) : ℝ≥0∞ :=
  ∏ e : G.edgeSet, edgeMass lam θ (edgeParity x e) (y e)

/-- A maximum-likelihood estimator. -/
private noncomputable def mle [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0)
    (θ : unitInterval) (y : G.edgeSet → SampleList Bool) : V → Bool :=
  (Finset.univ.exists_max_image (fun x => lik G lam θ x y) Finset.univ_nonempty).choose

private theorem lik_le_mle [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0)
    (θ : unitInterval) (y : G.edgeSet → SampleList Bool) (x : V → Bool) :
    lik G lam θ x y ≤ lik G lam θ (mle G lam θ y) y :=
  (Finset.univ.exists_max_image (fun x => lik G lam θ x y) Finset.univ_nonempty).choose_spec.2
    x (Finset.mem_univ x)

/-! ### Bhattacharyya bound -/

/-- Bhattacharyya coefficient of the sample laws of one edge with parities `b` and `b'`. -/
private noncomputable def bc (lam : ℝ≥0) (θ : unitInterval) (b b' : Bool) : ℝ≥0∞ :=
  ∑' s : SampleList Bool, (edgeMass lam θ b s * edgeMass lam θ b' s) ^ (1 / 2 : ℝ)

private theorem rpow_half_mul_self (x : ℝ≥0∞) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

private theorem half_ratio_mul {a b : ℝ≥0∞} (hb : b ≠ ∞) :
    a ^ (1 / 2 : ℝ) / b ^ (1 / 2 : ℝ) * b = (a * b) ^ (1 / 2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · have h0 : b ^ (1 / 2 : ℝ) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hb0, hb]
    have ht : b ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hb
    conv_lhs => arg 2; rw [← rpow_half_mul_self b]
    rw [← mul_assoc, ENNReal.div_mul_cancel h0 ht]

/-- The pairwise error bound: the probability that `x'` is at least as likely as the truth `X`
is at most the product of the Bhattacharyya coefficients of the edges. -/
private theorem pairwiseLaw_lik_le (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0)
    (θ : unitInterval) (X x' : V → Bool) :
    pairwiseLaw G lam θ X {y | lik G lam θ X y ≤ lik G lam θ x' y} ≤
      ∏ e : G.edgeSet, bc lam θ (edgeParity X e) (edgeParity x' e) := by
  have := countable_sampleList
  set h : G.edgeSet → SampleList Bool → ℝ≥0∞ := fun e s =>
    edgeMass lam θ (edgeParity x' e) s ^ (1 / 2 : ℝ) /
      edgeMass lam θ (edgeParity X e) s ^ (1 / 2 : ℝ) with hh
  set A := {y : G.edgeSet → SampleList Bool | lik G lam θ X y ≤ lik G lam θ x' y}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hsing : ∀ y, pairwiseLaw G lam θ X {y} = lik G lam θ X y := fun y => by
    rw [pairwiseLaw_singleton]
    rfl
  have step1 : pairwiseLaw G lam θ X A ≤
      ∫⁻ y, ∏ e : G.edgeSet, h e (y e) ∂(pairwiseLaw G lam θ X) := by
    rw [← lintegral_indicator_one hA, lintegral_countable', lintegral_countable']
    refine tsum_le_tsum fun y => ?_
    rw [hsing]
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul, lik, ← Finset.prod_mul_distrib]
      have hfac : ∀ e : G.edgeSet, h e (y e) * edgeMass lam θ (edgeParity X e) (y e) =
          edgeMass lam θ (edgeParity x' e) (y e) ^ (1 / 2 : ℝ) *
            edgeMass lam θ (edgeParity X e) (y e) ^ (1 / 2 : ℝ) := fun e => by
        rw [hh, half_ratio_mul (edgeMass_ne_top _ _ _ _),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      simp only [hfac, Finset.prod_mul_distrib]
      rw [ENNReal.prod_rpow_of_nonneg (by norm_num), ENNReal.prod_rpow_of_nonneg (by norm_num)]
      calc ∏ e : G.edgeSet, edgeMass lam θ (edgeParity X e) (y e)
          = (∏ e : G.edgeSet, edgeMass lam θ (edgeParity X e) (y e)) ^ (1 / 2 : ℝ) *
            (∏ e : G.edgeSet, edgeMass lam θ (edgeParity X e) (y e)) ^ (1 / 2 : ℝ) :=
            (rpow_half_mul_self _).symm
        _ ≤ (∏ e : G.edgeSet, edgeMass lam θ (edgeParity x' e) (y e)) ^ (1 / 2 : ℝ) *
            (∏ e : G.edgeSet, edgeMass lam θ (edgeParity X e) (y e)) ^ (1 / 2 : ℝ) := by
            exact mul_le_mul_left (ENNReal.rpow_le_rpow hy (by norm_num)) _
    · rw [Set.indicator_of_notMem hy, zero_mul]
      exact zero_le
  have hmeas : ∀ e : G.edgeSet, Measurable (h e) := fun _ => measurable_from_top
  have step2 : ∫⁻ y, ∏ e : G.edgeSet, h e (y e) ∂(pairwiseLaw G lam θ X) =
      ∏ e : G.edgeSet, ∫⁻ s, h e s
        ∂((poissonSamples lam (noisyBit θ (edgeParity X e))).map SampleList.mk).toMeasure := by
    rw [pairwiseLaw]
    have hind := iIndepFun_pi (μ := fun e : G.edgeSet =>
      ((poissonSamples lam (noisyBit θ (edgeParity X e))).map SampleList.mk).toMeasure)
      (fun e => (hmeas e).aemeasurable)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
      (fun e => (hmeas e).comp (measurable_pi_apply e))]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← (measurePreserving_eval (fun e : G.edgeSet =>
      ((poissonSamples lam (noisyBit θ (edgeParity X e))).map SampleList.mk).toMeasure) e).map_eq,
      lintegral_map (hmeas e) (measurable_pi_apply e)]
  refine step1.trans (step2.trans_le (le_of_eq (Finset.prod_congr rfl fun e _ => ?_)))
  rw [lintegral_countable', bc]
  refine tsum_congr fun s => ?_
  rw [edgeMeasure_singleton, hh, half_ratio_mul (edgeMass_ne_top _ _ _ _), mul_comm]

/-! ### The Bhattacharyya coefficients of one edge -/

private theorem bc_self (lam : ℝ≥0) (θ : unitInterval) (b : Bool) : bc lam θ b b = 1 := by
  have h : ∀ s, (edgeMass lam θ b s * edgeMass lam θ b s) ^ (1 / 2 : ℝ) = edgeMass lam θ b s :=
    fun s => by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_mul_self]
  simp only [bc, h]
  exact (sampleListEquiv.tsum_eq (fun l => poissonSamples lam (noisyBit θ b) l)).trans
    (PMF.tsum_coe _)

private theorem tsum_list_length (F : ℕ → ℝ≥0∞) :
    ∑' l : List Bool, F l.length = ∑' k : ℕ, 2 ^ k * F k := by
  rw [← tsum_fiberwise (fun l : List Bool => F l.length) List.length]
  refine tsum_congr fun k => ?_
  have e : (List.length ⁻¹' {k} : Set (List Bool)) ≃ List.Vector Bool k :=
    Equiv.subtypeEquivRight (fun l => by simp)
  rw [← e.symm.tsum_eq]
  calc ∑' v : List.Vector Bool k, F ((e.symm v : List Bool)).length
      = ∑' _ : List.Vector Bool k, F k := tsum_congr fun v => congr_arg F (e.symm v).2
    _ = 2 ^ k * F k := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, card_vector, Fintype.card_bool,
        nsmul_eq_mul]
      push_cast
      ring

private theorem flipMass_mul_not (q : unitInterval) (t : Bool) :
    flipMass q t * flipMass q (!t) = ENNReal.ofReal (q * (1 - q)) := by
  have hq := unitInterval.nonneg q
  cases t <;> simp [flipMass, ENNReal.ofReal_mul hq, mul_comm]

private theorem edgeMass_mul_not (lam : ℝ≥0) (θ : unitInterval) (b : Bool) (s : SampleList Bool) :
    edgeMass lam θ b s * edgeMass lam θ (!b) s =
      (ENNReal.ofReal (Real.exp (-lam) * lam ^ s.toList.length / (s.toList.length)! *
        √(θ * (1 - θ)) ^ s.toList.length)) ^ 2 := by
  have hθ := unitInterval.nonneg θ
  have hθ' : 0 ≤ 1 - (θ : ℝ) := sub_nonneg.mpr (unitInterval.le_one θ)
  have hπ : 0 ≤ Real.exp (-lam) * lam ^ s.toList.length / (s.toList.length)! := by positivity
  rw [edgeMass, edgeMass, poissonSamples_apply, poissonSamples_apply]
  rw [show ∀ a b c : ℝ≥0∞, a * b * (a * c) = a ^ 2 * (b * c) from fun a b c => by ring,
    ← List.prod_map_mul]
  have hc : ∀ c : Bool, noisyBit θ b c * noisyBit θ (!b) c = ENNReal.ofReal (θ * (1 - θ)) :=
    fun c => by
      simp only [noisyBit, PMF.ofFintype_apply, Bool.xor_not]
      exact flipMass_mul_not θ (xor c b)
  simp only [hc, List.map_const', List.prod_replicate]
  rw [← ENNReal.ofReal_pow hπ, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul
    (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  have hs : √((θ : ℝ) * (1 - θ)) ^ 2 = θ * (1 - θ) := Real.sq_sqrt (mul_nonneg hθ hθ')
  rw [show ∀ x y : ℝ, (x * y ^ s.toList.length) ^ 2 = x ^ 2 * (y ^ 2) ^ s.toList.length from
    fun x y => by ring, hs, mul_pow]

private theorem bc_not (lam : ℝ≥0) (θ : unitInterval) (b : Bool) :
    bc lam θ b (!b) = ENNReal.ofReal (Real.exp (-(lam * (1 - 2 * √(θ * (1 - θ)))))) := by
  set ρ := √(θ * (1 - θ)) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set F : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (-lam) * lam ^ k / k ! * ρ ^ k) with hF
  have h : ∀ s : SampleList Bool, (edgeMass lam θ b s * edgeMass lam θ (!b) s) ^ (1 / 2 : ℝ) =
      F s.toList.length := fun s => by
    rw [edgeMass_mul_not, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    rfl
  simp only [bc, h]
  rw [show ∑' s : SampleList Bool, F s.toList.length = ∑' l : List Bool, F l.length from
    sampleListEquiv.tsum_eq (fun l => F l.length), tsum_list_length]
  set r : ℝ≥0 := ⟨2 * lam * ρ, by positivity⟩ with hr
  have hsum : HasSum (fun k : ℕ => Real.exp (-lam) * (2 * lam * ρ) ^ k / k !)
      (Real.exp (-(lam * (1 - 2 * ρ)))) := by
    have := (hasSum_one_poissonMeasure r).mul_left (Real.exp (2 * lam * ρ - lam))
    have hrc : (r : ℝ) = 2 * lam * ρ := rfl
    rw [hrc, mul_one] at this
    convert this using 1
    · funext k
      rw [show Real.exp (-lam) = Real.exp (2 * lam * ρ - lam) * Real.exp (-(2 * lam * ρ)) by
        rw [← Real.exp_add]; ring_nf]
      ring
    · ring_nf
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable]
  refine tsum_congr fun k => ?_
  rw [hF, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, mul_pow]
  ring

/-! ### The error probability of the maximum-likelihood estimator -/

/-- The number of edges of `G` cut by the labelling `T`. -/
private noncomputable def cutCount (G : SimpleGraph V) [DecidableRel G.Adj] (T : V → Bool) : ℕ :=
  (Finset.univ.filter fun e : G.edgeSet => edgeParity T e = true).card

/-- The non-constant labellings. -/
private noncomputable def nonconst [DecidableEq V] : Finset (V → Bool) :=
  Finset.univ.filter fun T => ∃ i j, T i ≠ T j

/-- The sum over non-constant labellings `T` of `w ^ cutCount G T`. -/
private noncomputable def cutSum [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : ℝ) : ℝ :=
  ∑ T ∈ nonconst, w ^ cutCount G T

private theorem bc_eq (lam : ℝ≥0) (θ : unitInterval) (b b' : Bool) :
    bc lam θ b b' = if b = b' then 1 else
      ENNReal.ofReal (Real.exp (-(lam * (1 - 2 * √(θ * (1 - θ)))))) := by
  cases b <;> cases b'
  · simp [bc_self]
  · simpa using bc_not lam θ false
  · simpa using bc_not lam θ true
  · simp [bc_self]

omit [Fintype V] in
private theorem edgeParity_ne_iff (X x' : V → Bool) (e : Sym2 V) :
    ¬ edgeParity X e = edgeParity x' e ↔
      edgeParity (fun i => xor (X i) (x' i)) e = true := by
  induction e using Sym2.ind with
  | _ i j =>
    simp only [edgeParity, Sym2.lift_mk]
    cases X i <;> cases X j <;> cases x' i <;> cases x' j <;> decide

omit [Fintype V] in
private theorem recovers_iff (X x' : V → Bool) :
    RecoversUpToFlip X x' ↔ ¬ ∃ i j, xor (X i) (x' i) ≠ xor (X j) (x' j) := by
  push Not
  constructor
  · rintro (rfl | rfl) i j <;> simp [flipLabels]
  · intro h
    by_cases hV : Nonempty V
    · obtain ⟨i₀⟩ := hV
      cases hc : xor (X i₀) (x' i₀)
      · left
        funext j
        have := (h j i₀).trans hc
        cases hx : X j <;> cases hy : x' j <;> simp_all
      · right
        funext j
        have := (h j i₀).trans hc
        cases hx : X j <;> cases hy : x' j <;> simp_all [flipLabels]
    · left
      funext j
      exact (hV ⟨j⟩).elim

private theorem errorProb_mle_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ≥0) (θ : unitInterval) (X : V → Bool) :
    errorProb (pairwiseLaw G lam θ) (mle G lam θ) X ≤
      cutSum G (Real.exp (-(lam * (1 - 2 * √(θ * (1 - θ)))))) := by
  classical
  set w := Real.exp (-(lam * (1 - 2 * √(θ * (1 - θ))))) with hw
  have hw0 : 0 ≤ w := (Real.exp_pos _).le
  set S := Finset.univ.filter fun x' : V → Bool => ¬ RecoversUpToFlip X x'
  have hsub : {y | ¬ RecoversUpToFlip X (mle G lam θ y)} ⊆
      ⋃ x' ∈ S, {y | lik G lam θ X y ≤ lik G lam θ x' y} := by
    intro y hy
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨mle G lam θ y, by simpa [S] using hy, lik_le_mle G lam θ y X⟩
  have hprod : ∀ x' : V → Bool, ∏ e : G.edgeSet, bc lam θ (edgeParity X e) (edgeParity x' e) =
      ENNReal.ofReal w ^ cutCount G (fun i => xor (X i) (x' i)) := fun x' => by
    simp only [bc_eq, ← hw]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, cutCount]
    congr 2
    ext e
    simp [edgeParity_ne_iff]
  have hreindex : ∑ x' ∈ S, ENNReal.ofReal w ^ cutCount G (fun i => xor (X i) (x' i)) =
      ∑ T ∈ nonconst, ENNReal.ofReal w ^ cutCount G T := by
    refine Finset.sum_nbij' (fun x' i => xor (X i) (x' i)) (fun T i => xor (X i) (T i))
      ?_ ?_ ?_ ?_ ?_
    · intro x' hx'
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, recovers_iff, not_not] at hx'
      simpa [nonconst] using hx'
    · intro T hT
      simp only [nonconst] at hT
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, recovers_iff, not_not]
      simpa using hT
    · intro x' _
      funext i
      simp
    · intro T _
      funext i
      simp
    · intro x' _
      rfl
  have hmeas : pairwiseLaw G lam θ X {y | ¬ RecoversUpToFlip X (mle G lam θ y)} ≤
      ENNReal.ofReal (cutSum G w) := by
    calc pairwiseLaw G lam θ X {y | ¬ RecoversUpToFlip X (mle G lam θ y)}
        ≤ pairwiseLaw G lam θ X (⋃ x' ∈ S, {y | lik G lam θ X y ≤ lik G lam θ x' y}) :=
          measure_mono hsub
      _ ≤ ∑ x' ∈ S, pairwiseLaw G lam θ X {y | lik G lam θ X y ≤ lik G lam θ x' y} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ x' ∈ S, ∏ e : G.edgeSet, bc lam θ (edgeParity X e) (edgeParity x' e) :=
          Finset.sum_le_sum fun x' _ => pairwiseLaw_lik_le G lam θ X x'
      _ = ∑ T ∈ nonconst, ENNReal.ofReal w ^ cutCount G T := by
          simp only [hprod]
          exact hreindex
      _ = ENNReal.ofReal (cutSum G w) := by
          rw [cutSum, ENNReal.ofReal_sum_of_nonneg (fun T _ => pow_nonneg hw0 _)]
          simp only [ENNReal.ofReal_pow hw0]
  rw [errorProb, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (Finset.sum_nonneg fun T _ => pow_nonneg hw0 _) hmeas

/-! ### Blocks -/

section Blocks

variable {M : ℕ} [NeZero M]

/-- Cyclic block distance at most four. -/
private def near (i j : ZMod M) : Prop :=
  ∃ k : ℕ, k ≤ 4 ∧ (j = i + (k : ZMod M) ∨ i = j + (k : ZMod M))

private def nearSet (i : ZMod M) : Finset (ZMod M) :=
  (Finset.range 5).image (fun k : ℕ => i + (k : ZMod M)) ∪
    (Finset.range 5).image (fun k : ℕ => i - (k : ZMod M))

omit [NeZero M] in
private theorem mem_nearSet {i j : ZMod M} : j ∈ nearSet i ↔ near i j := by
  simp only [nearSet, near, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, by omega, Or.inl rfl⟩
    · exact ⟨k, by omega, Or.inr (sub_add_cancel i (k : ZMod M)).symm⟩
  · rintro ⟨k, hk, h | h⟩
    · exact Or.inl ⟨k, by omega, h.symm⟩
    · exact Or.inr ⟨k, by omega, by rw [h, add_sub_cancel_right]⟩

omit [NeZero M] in
private theorem card_nearSet_le (i : ZMod M) : (nearSet i).card ≤ 10 := by
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := Finset.range 5) (f := fun k : ℕ => i + (k : ZMod M))
  have h2 := Finset.card_image_le (s := Finset.range 5) (f := fun k : ℕ => i - (k : ZMod M))
  simp only [Finset.card_range] at h1 h2
  omega

omit [NeZero M] in
private theorem near_self (i : ZMod M) : near i i := ⟨0, by omega, Or.inl (by simp)⟩

omit [NeZero M] in
private theorem near_succ (i : ZMod M) : near (i + 1) i := ⟨1, by omega, Or.inr (by simp)⟩

/-- The double block `D j`: the vertices of the blocks `j` and `j + 1`. -/
private def dblock (blk : V → ZMod M) (j : ZMod M) : Finset V :=
  Finset.univ.filter fun u => blk u = j ∨ blk u = j + 1

/-- The majority label of the double block `j` (`true` when at most `s` labels are `false`). -/
private def lab (blk : V → ZMod M) (s : ℕ) (T : V → Bool) (j : ZMod M) : Bool :=
  decide (((dblock blk j).filter fun u => T u = false).card ≤ s)

/-- The number of minority labels of the double block `j`. -/
private def dev (blk : V → ZMod M) (s : ℕ) (T : V → Bool) (j : ZMod M) : ℕ :=
  ((dblock blk j).filter fun u => T u ≠ lab blk s T j).card

/-- The impure double blocks. -/
private def badSet (blk : V → ZMod M) (s : ℕ) (T : V → Bool) : Finset (ZMod M) :=
  Finset.univ.filter fun j => s < dev blk s T j

/-- The blocks near a set of blocks. -/
private def nbhd (B : Finset (ZMod M)) : Finset (ZMod M) :=
  Finset.univ.filter fun i => ∃ j ∈ B, j ∈ nearSet i

/-- The isolated defects: vertices far from impure blocks whose label is the minority one. -/
private def fset (blk : V → ZMod M) (s : ℕ) (T : V → Bool) : Finset V :=
  Finset.univ.filter fun u => blk u ∉ nbhd (badSet blk s T) ∧ T u ≠ lab blk s T (blk u)

private theorem mem_nbhd {B : Finset (ZMod M)} {i j : ZMod M} (hj : j ∈ B) (h : near i j) :
    i ∈ nbhd B := by
  simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, hj, mem_nearSet.mpr h⟩

omit [NeZero M] in
private theorem lab_succ {blk : V → ZMod M} {m s : ℕ}
    (hsize : ∀ j, m ≤ (Finset.univ.filter fun u => blk u = j).card) (hs : 2 * s < m)
    (T : V → Bool) (j : ZMod M) (hj : dev blk s T j ≤ s) (hj' : dev blk s T (j + 1) ≤ s) :
    lab blk s T (j + 1) = lab blk s T j := by
  classical
  by_contra hne
  have hsub : Finset.univ.filter (fun u => blk u = j + 1) ⊆
      (dblock blk j).filter (fun u => T u ≠ lab blk s T j) ∪
      (dblock blk (j + 1)).filter (fun u => T u ≠ lab blk s T (j + 1)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_union, Finset.mem_filter, dblock, Finset.mem_univ, true_and, hu,
      or_true, true_or]
    revert hne
    cases T u <;> cases lab blk s T j <;> cases lab blk s T (j + 1) <;> simp
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := hsize (j + 1)
  unfold dev at hj hj'
  omega

omit [NeZero M] in
private theorem lab_add {blk : V → ZMod M} {m s : ℕ}
    (hsize : ∀ j, m ≤ (Finset.univ.filter fun u => blk u = j).card) (hs : 2 * s < m)
    (T : V → Bool) (i : ZMod M) :
    ∀ k : ℕ, (∀ k' ≤ k, dev blk s T (i + (k' : ZMod M)) ≤ s) →
      lab blk s T (i + (k : ZMod M)) = lab blk s T i
  | 0, _ => by simp
  | k + 1, h => by
    have hk := h k (by omega)
    have hk1 : dev blk s T (i + (k : ZMod M) + 1) ≤ s := by
      have := h (k + 1) le_rfl
      rwa [Nat.cast_succ, ← add_assoc] at this
    rw [Nat.cast_succ, ← add_assoc, lab_succ hsize hs T (i + (k : ZMod M)) hk hk1,
      lab_add hsize hs T i k (fun k' hk' => h k' (by omega))]

/-- In the region far from impure blocks every nearby double block is pure, with the same
label. -/
private theorem good_of_near {blk : V → ZMod M} {m s : ℕ}
    (hsize : ∀ j, m ≤ (Finset.univ.filter fun u => blk u = j).card) (hs : 2 * s < m)
    (T : V → Bool) {b i : ZMod M} (hb : b ∉ nbhd (badSet blk s T)) (hi : near b i) :
    dev blk s T i ≤ s ∧ lab blk s T i = lab blk s T b := by
  have hpure : ∀ i, near b i → dev blk s T i ≤ s := fun i hi => by
    by_contra h
    exact hb (mem_nbhd (by simpa [badSet] using h) hi)
  refine ⟨hpure i hi, ?_⟩
  obtain ⟨k, hk, h | h⟩ := hi
  · rw [h]
    exact lab_add hsize hs T b k fun k' hk' => hpure _ ⟨k', by omega, Or.inl rfl⟩
  · have := lab_add hsize hs T i k fun k' hk' => hpure _ ⟨k - k', by omega, Or.inr (by
      rw [h, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hk'])⟩
    rw [← h] at this
    exact this.symm

private theorem bool_eq_of_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

section Cost

variable {G : SimpleGraph V} [DecidableRel G.Adj] {blk : V → ZMod M} {m s d : ℕ}

/-- An isolated defect has at least `d - 10 s` neighbours with the other label. -/
private theorem outdeg_fset
    (hsize : ∀ j, m ≤ (Finset.univ.filter fun u => blk u = j).card) (hs : 2 * s < m)
    (hnear : ∀ u v, G.Adj u v → near (blk u) (blk v))
    (hdeg : ∀ u, (G.neighborFinset u).card = d)
    (T : V → Bool) {u : V} (hu : u ∈ fset blk s T) :
    d - 10 * s ≤ ((G.neighborFinset u).filter fun v => T v ≠ T u).card := by
  classical
  simp only [fset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  obtain ⟨hb, hTu⟩ := hu
  have hsub : (G.neighborFinset u).filter (fun v => T v ≠ lab blk s T (blk u)) ⊆
      (nearSet (blk u)).biUnion fun i => (dblock blk i).filter fun v => T v ≠ lab blk s T i := by
    intro v hv
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv
    have hn := hnear u v hv.1
    have hg := good_of_near hsize hs T hb hn
    simp only [Finset.mem_biUnion, Finset.mem_filter, dblock, Finset.mem_univ, true_and]
    exact ⟨blk v, mem_nearSet.mpr hn, Or.inl rfl, by rw [hg.2]; exact hv.2⟩
  have hcard : ((G.neighborFinset u).filter fun v => T v ≠ lab blk s T (blk u)).card ≤
      10 * s := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ i ∈ nearSet (blk u), ((dblock blk i).filter fun v => T v ≠ lab blk s T i).card
        ≤ ∑ _i ∈ nearSet (blk u), s := Finset.sum_le_sum fun i hi =>
          (good_of_near hsize hs T hb (mem_nearSet.mp hi)).1
      _ ≤ 10 * s := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (card_nearSet_le _)
  have hsplit := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u)
    (fun v => T v ≠ lab blk s T (blk u))
  have heq : (G.neighborFinset u).filter (fun v => T v ≠ T u) =
      (G.neighborFinset u).filter (fun v => ¬ (T v ≠ lab blk s T (blk u))) := by
    refine Finset.filter_congr fun v _ => ?_
    revert hTu
    cases T u <;> cases T v <;> cases lab blk s T (blk u) <;> simp
  rw [heq]
  have := hdeg u
  omega

omit [DecidableRel G.Adj] in
/-- Two adjacent isolated defects carry the same label. -/
private theorem fset_adj
    (hsize : ∀ j, m ≤ (Finset.univ.filter fun u => blk u = j).card) (hs : 2 * s < m)
    (hnear : ∀ u v, G.Adj u v → near (blk u) (blk v))
    (T : V → Bool) {u v : V} (hu : u ∈ fset blk s T) (hv : v ∈ fset blk s T)
    (hadj : G.Adj u v) : T u = T v := by
  simp only [fset, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hg := good_of_near hsize hs T hu.1 (hnear u v hadj)
  have h2 := hv.2
  rw [hg.2] at h2
  exact bool_eq_of_ne hu.2 h2

/-- Twice the number of cut edges is the number of cut ordered pairs. -/
private theorem two_mul_cutCount (T : V → Bool) :
    2 * cutCount G T =
      (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2).card := by
  classical
  set P := Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2
  set E := Finset.univ.filter fun e : G.edgeSet => edgeParity T e = true
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V => (s(p.1, p.2) : Sym2 V))
    (t := E.map (Function.Embedding.subtype _))]
  · rw [cutCount, Finset.sum_map, Finset.card_eq_sum_ones, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    rintro ⟨e, he⟩ hmem
    revert he hmem
    refine Sym2.ind (fun a b => ?_) e
    intro he hmem
    have hab : G.Adj a b := he
    have hT : T a ≠ T b := by
      have h2 := (Finset.mem_filter.mp hmem).2
      simp only [edgeParity, Sym2.lift_mk] at h2
      intro h
      rw [h] at h2
      simp at h2
    have hne : a ≠ b := hab.ne
    have hfib : P.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · exact fun h => h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hab, hT⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hab.symm, Ne.symm hT⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [Function.Embedding.coe_subtype, hfib, Finset.card_pair]
    · simp
    · intro h
      exact hne (Prod.mk.inj h).1
  · rintro ⟨x, y⟩ hp
    have hp' := (Finset.mem_filter.mp hp).2
    refine Finset.mem_map.mpr ⟨⟨s(x, y), hp'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      rfl⟩
    simp only [edgeParity, Sym2.lift_mk]
    revert hp'
    cases T x <;> cases T y <;> simp

end Cost

omit [NeZero M] in
private theorem one_ne_zero_zmod (hM : 2 ≤ M) : (1 : ZMod M) ≠ 0 := by
  intro h
  have h1 := (ZMod.natCast_eq_zero_iff 1 M).mp (by exact_mod_cast h)
  have := Nat.le_of_dvd one_pos h1
  omega

omit [NeZero M] in
private theorem near_of_mem_dblock {blk : V → ZMod M} {j : ZMod M} {u : V}
    (hu : u ∈ dblock blk j) : near (blk u) j := by
  simp only [dblock, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with hu | hu
  · rw [hu]
    exact near_self j
  · rw [hu]
    exact near_succ j

private theorem not_mem_badSet_of_fset {blk : V → ZMod M} {s : ℕ} {T : V → Bool} {u : V}
    {j : ZMod M} (hu : u ∈ fset blk s T) (hj : u ∈ dblock blk j) : j ∉ badSet blk s T := by
  intro hbad
  simp only [fset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact hu.1 (mem_nbhd hbad (near_of_mem_dblock hj))

section Cost2

variable {G : SimpleGraph V} [DecidableRel G.Adj] {blk : V → ZMod M} {m s d : ℕ}

omit [DecidableRel G.Adj] [NeZero M] in
private theorem adj_of_dblock
    (hclique : ∀ u v, u ≠ v → (blk v = blk u ∨ blk v = blk u + 1 ∨ blk u = blk v + 1) →
      G.Adj u v)
    {j : ZMod M} {u v : V} (hu : u ∈ dblock blk j) (hv : v ∈ dblock blk j) (hne : u ≠ v) :
    G.Adj u v := by
  simp only [dblock, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  apply hclique u v hne
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (by rw [hu, hv])
  · exact Or.inr (Or.inl (by rw [hu, hv]))
  · exact Or.inr (Or.inr (by rw [hu, hv]))
  · exact Or.inl (by rw [hu, hv])

/-- The cost bound: impure double blocks and isolated defects force many cut ordered pairs. -/
private theorem cost_ge (hM : 2 ≤ M)
    (hsize : ∀ j, m ≤ (Finset.univ.filter fun u => blk u = j).card) (hs : 2 * s < m)
    (hclique : ∀ u v, u ≠ v → (blk v = blk u ∨ blk v = blk u + 1 ∨ blk u = blk v + 1) →
      G.Adj u v)
    (hnear : ∀ u v, G.Adj u v → near (blk u) (blk v))
    (hdeg : ∀ u, (G.neighborFinset u).card = d) (T : V → Bool) :
    2 * (d - 10 * s) * (fset blk s T).card + (s + 1) * m * (badSet blk s T).card ≤
      (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2).card := by
  classical
  set F := fset blk s T with hF
  set Bad := badSet blk s T with hBad
  obtain ⟨P, hP⟩ : ∃ P, P = Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ T p.1 ≠ T p.2 :=
    ⟨_, rfl⟩
  rw [← hP]
  obtain ⟨A, hAdef⟩ : ∃ A, A = P.filter fun p => p.1 ∈ F := ⟨_, rfl⟩
  obtain ⟨A', hA'def⟩ : ∃ A', A' = P.filter fun p => p.2 ∈ F := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = P.filter fun p =>
      ∃ j ∈ Bad, p.1 ∈ dblock blk j ∧ p.2 ∈ dblock blk j := ⟨_, rfl⟩
  have hA : (d - 10 * s) * F.card ≤ A.card := by
    have hmaps : ∀ p ∈ A, p.1 ∈ F := fun p hp => by
      rw [hAdef, Finset.mem_filter] at hp
      exact hp.2
    rw [Finset.card_eq_sum_card_fiberwise (s := A) (f := Prod.fst) (t := F) hmaps, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u hu => ?_
    refine (outdeg_fset hsize hs hnear hdeg T hu).trans (le_of_eq ?_)
    refine Finset.card_nbij' (fun v => (u, v)) (fun p => p.2) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv
      simp only [Finset.mem_coe, hAdef, hP, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨⟨hv.1, Ne.symm hv.2⟩, hu⟩, trivial⟩
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_coe, hAdef, hP, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      obtain ⟨⟨⟨h1, h2⟩, _⟩, rfl⟩ := hp
      simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨h1, Ne.symm h2⟩
    · intro v _
      rfl
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_coe, hAdef, hP, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      obtain ⟨_, rfl⟩ := hp
      rfl
  have hA' : A'.card = A.card := by
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      rw [Finset.mem_coe, hA'def, Finset.mem_filter, hP, Finset.mem_filter] at hp
      rw [Finset.mem_coe, hAdef, Finset.mem_filter, hP, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hp.1.2.1.symm, Ne.symm hp.1.2.2⟩, hp.2⟩
    · rintro ⟨x, y⟩ hp
      rw [Finset.mem_coe, hAdef, Finset.mem_filter, hP, Finset.mem_filter] at hp
      rw [Finset.mem_coe, hA'def, Finset.mem_filter, hP, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hp.1.2.1.symm, Ne.symm hp.1.2.2⟩, hp.2⟩
    · intro p _
      exact Prod.swap_swap p
    · intro p _
      exact Prod.swap_swap p
  have hdisj1 : Disjoint A A' := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hx hy
    simp only [hAdef, hA'def, hP, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hx.1.2 (fset_adj hsize hs hnear T hx.2 hy.2 hx.1.1)
  have hdisj2 : Disjoint (A ∪ A') B := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hx hy
    simp only [hBdef, Finset.mem_filter] at hy
    obtain ⟨j, hj, hxj, hyj⟩ := hy.2
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [hAdef, Finset.mem_filter] at hx
      exact not_mem_badSet_of_fset hx.2 hxj hj
    · rw [hA'def, Finset.mem_filter] at hx
      exact not_mem_badSet_of_fset hx.2 hyj hj
  have hPj : ∀ j ∈ Bad, 2 * ((s + 1) * m) ≤
      (B.filter fun p => p.1 ∈ dblock blk j ∧ p.2 ∈ dblock blk j).card := by
    intro j hj
    set D := dblock blk j with hD
    set Tj := D.filter fun u => T u = true
    set Fj := D.filter fun u => T u = false
    have hsplit : Tj.card + Fj.card = D.card := by
      have := Finset.card_filter_add_card_filter_not (s := D) (fun u => T u = true)
      simpa only [Bool.not_eq_true] using this
    have hDcard : 2 * m ≤ D.card := by
      have hne : j ≠ j + 1 := by
        intro h
        exact one_ne_zero_zmod hM (by simpa using h.symm)
      have hsub : (Finset.univ.filter fun u => blk u = j) ∪
          (Finset.univ.filter fun u => blk u = j + 1) ⊆ D := by
        intro u hu
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simpa [hD, dblock] using hu
      have hdj : Disjoint (Finset.univ.filter fun u => blk u = j)
          (Finset.univ.filter fun u => blk u = j + 1) := by
        rw [Finset.disjoint_filter]
        intro u _ h1 h2
        exact hne (h1.symm.trans h2)
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdj] at this
      have := hsize j
      have := hsize (j + 1)
      omega
    have hbad : s < dev blk s T j := by simpa [hBad, badSet] using hj
    have hcounts : s < Tj.card ∧ s < Fj.card := by
      by_cases h : Fj.card ≤ s
      · exfalso
        have hl : lab blk s T j = true := decide_eq_true h
        have : dev blk s T j = Fj.card := by
          simp only [dev, hl, ne_eq, Bool.not_eq_true]
          rfl
        omega
      · have hl : lab blk s T j = false := decide_eq_false h
        have : dev blk s T j = Tj.card := by
          simp only [dev, hl, ne_eq, Bool.not_eq_false]
          rfl
        omega
    have hprod : (s + 1) * m ≤ Tj.card * Fj.card := by
      rcases le_total m Tj.card with h | h
      · nlinarith
      · nlinarith
    have hsub : Tj ×ˢ Fj ∪ Fj ×ˢ Tj ⊆
        B.filter fun p => p.1 ∈ dblock blk j ∧ p.2 ∈ dblock blk j := by
      rintro ⟨x, y⟩ hxy
      have key : x ∈ D ∧ y ∈ D ∧ T x ≠ T y := by
        rcases Finset.mem_union.mp hxy with h | h <;>
          simp only [Finset.mem_product, Tj, Fj, Finset.mem_filter] at h <;>
          exact ⟨h.1.1, h.2.1, by rw [h.1.2, h.2.2]; decide⟩
      obtain ⟨hx, hy, hT⟩ := key
      have hadj := adj_of_dblock hclique hx hy (fun h => hT (by rw [h]))
      simp only [hBdef, hP, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨⟨hadj, hT⟩, j, hj, hx, hy⟩, hx, hy⟩
    have hdisj : Disjoint (Tj ×ˢ Fj) (Fj ×ˢ Tj) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Tj, Fj, Finset.mem_filter] at h1 h2
      rw [h1.1.2] at h2
      exact Bool.noConfusion h2.1.2
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product] at this
    nlinarith
  have hdc : ∑ j ∈ Bad, (B.filter fun p => p.1 ∈ dblock blk j ∧ p.2 ∈ dblock blk j).card ≤
      2 * B.card := by
    calc ∑ j ∈ Bad, (B.filter fun p => p.1 ∈ dblock blk j ∧ p.2 ∈ dblock blk j).card
        = ∑ j ∈ Bad, ∑ p ∈ B, if p.1 ∈ dblock blk j ∧ p.2 ∈ dblock blk j then 1 else 0 := by
          simp only [Finset.card_filter]
      _ = ∑ p ∈ B, ∑ j ∈ Bad, if p.1 ∈ dblock blk j ∧ p.2 ∈ dblock blk j then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ p ∈ B, (Bad.filter fun j => p.1 ∈ dblock blk j ∧ p.2 ∈ dblock blk j).card := by
          simp only [Finset.card_filter]
      _ ≤ ∑ _p ∈ B, 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          refine (Finset.card_le_card (t := {blk p.1, blk p.1 - 1}) ?_).trans
            Finset.card_le_two
          intro j hj
          simp only [Finset.mem_filter, dblock, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hj.2.1 with h | h
          · exact Or.inl h.symm
          · exact Or.inr (by rw [h, add_sub_cancel_right])
      _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hB : (s + 1) * m * Bad.card ≤ B.card := by
    have h1 : ∑ _j ∈ Bad, 2 * ((s + 1) * m) ≤
        ∑ j ∈ Bad, (B.filter fun p => p.1 ∈ dblock blk j ∧ p.2 ∈ dblock blk j).card :=
      Finset.sum_le_sum hPj
    rw [Finset.sum_const, smul_eq_mul] at h1
    nlinarith
  have hU : A ∪ A' ∪ B ⊆ P := by
    intro p hp
    simp only [Finset.mem_union] at hp
    rcases hp with (hp | hp) | hp
    · rw [hAdef] at hp
      exact (Finset.mem_filter.mp hp).1
    · rw [hA'def] at hp
      exact (Finset.mem_filter.mp hp).1
    · rw [hBdef] at hp
      exact (Finset.mem_filter.mp hp).1
  have hcard := Finset.card_le_card hU
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at hcard
  nlinarith

end Cost2

/-! ### Counting the labellings with given impure blocks and defects -/

section Count

omit [NeZero M] in
private theorem near_symm {i j : ZMod M} (h : near i j) : near j i := by
  obtain ⟨k, hk, h | h⟩ := h
  · exact ⟨k, hk, Or.inr h⟩
  · exact ⟨k, hk, Or.inl h⟩

private theorem card_nbhd_le (B : Finset (ZMod M)) : (nbhd B).card ≤ 10 * B.card := by
  have hsub : nbhd B ⊆ B.biUnion nearSet := by
    intro i hi
    simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨j, hj, hji⟩ := hi
    exact Finset.mem_biUnion.mpr ⟨j, hj, mem_nearSet.mpr (near_symm (mem_nearSet.mp hji))⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ j ∈ B, (nearSet j).card ≤ ∑ _j ∈ B, 10 := Finset.sum_le_sum fun j _ => card_nearSet_le j
    _ = 10 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Labellings of blocks that change only near `B`. -/
private def labSet (B : Finset (ZMod M)) : Finset (ZMod M → Bool) :=
  Finset.univ.filter fun L => ∀ j, L (j + 1) ≠ L j → j ∈ nbhd B ∨ j + 1 ∈ nbhd B

private theorem eq_of_changes {L L' : ZMod M → Bool} (h0 : L 0 = L' 0)
    (h : ∀ j, (L (j + 1) ≠ L j ↔ L' (j + 1) ≠ L' j)) : L = L' := by
  have hk : ∀ k : ℕ, L (k : ZMod M) = L' (k : ZMod M) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := h (k : ZMod M)
      rw [Nat.cast_succ]
      revert this ih
      cases L ((k : ZMod M) + 1) <;> cases L' ((k : ZMod M) + 1) <;> cases L (k : ZMod M) <;>
        cases L' (k : ZMod M) <;> simp
  funext j
  rw [← ZMod.natCast_zmod_val j]
  exact hk _

private theorem card_labSet_le (B : Finset (ZMod M)) :
    (labSet B).card ≤ 2 * 2 ^ (2 * (nbhd B).card) := by
  classical
  set C := nbhd B ∪ (nbhd B).image (fun i => i - 1)
  have hC : C.card ≤ 2 * (nbhd B).card := by
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := nbhd B) (f := fun i => i - 1)
    omega
  have hinj := Finset.card_le_card_of_injOn
    (s := labSet B) (t := (Finset.univ : Finset Bool) ×ˢ C.powerset)
    (fun L => (L 0, Finset.univ.filter fun j => L (j + 1) ≠ L j)) ?_ ?_
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_powerset] at hinj
    refine hinj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hC))
  · intro L hL
    simp only [Finset.mem_coe, labSet, Finset.mem_filter, Finset.mem_univ, true_and] at hL
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_powerset]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [C, Finset.mem_union, Finset.mem_image]
    rcases hL j hj with h | h
    · exact Or.inl h
    · exact Or.inr ⟨j + 1, h, by simp⟩
  · intro L _ L' _ hLL
    simp only [Prod.mk.injEq] at hLL
    refine eq_of_changes hLL.1 fun j => ?_
    have := congrArg (fun S : Finset (ZMod M) => j ∈ S) hLL.2
    simpa using this

/-- Labellings that vanish far from `B`. -/
private def qSet [DecidableEq V] (blk : V → ZMod M) (B : Finset (ZMod M)) : Finset (V → Bool) :=
  Finset.univ.filter fun Q => ∀ u, blk u ∉ nbhd B → Q u = false

private theorem card_qSet_le [DecidableEq V] {blk : V → ZMod M} {m : ℕ}
    (hsize : ∀ j, (Finset.univ.filter fun u => blk u = j).card ≤ 2 * m)
    (B : Finset (ZMod M)) : (qSet blk B).card ≤ 2 ^ (2 * m * (nbhd B).card) := by
  classical
  set S := Finset.univ.filter fun u => blk u ∈ nbhd B
  have hS : S.card ≤ 2 * m * (nbhd B).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := nbhd B) (f := blk)
      (fun u hu => (Finset.mem_filter.mp hu).2)]
    calc ∑ i ∈ nbhd B, (S.filter fun u => blk u = i).card
        ≤ ∑ _i ∈ nbhd B, 2 * m := Finset.sum_le_sum fun i _ =>
          (Finset.card_le_card (Finset.monotone_filter_left _ (Finset.subset_univ S))).trans
            (hsize i)
      _ = 2 * m * (nbhd B).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hinj := Finset.card_le_card_of_injOn (s := qSet blk B) (t := S.powerset)
    (fun Q => Finset.univ.filter fun u => Q u = true) ?_ ?_
  · rw [Finset.card_powerset] at hinj
    exact hinj.trans (Nat.pow_le_pow_right (by norm_num) hS)
  · intro Q hQ
    simp only [Finset.mem_coe, qSet, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    simp only [Finset.mem_coe, Finset.mem_powerset]
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    rw [hQ u h] at hu
    exact Bool.noConfusion hu
  · intro Q _ Q' _ hQQ
    funext u
    have := congrArg (fun S : Finset V => u ∈ S) hQQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    revert this
    cases Q u <;> cases Q' u <;> simp

end Count

/-! ### The block bound -/

section Main

variable [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {blk : V → ZMod M}
  {m s d : ℕ}

omit [DecidableEq V] in
/-- A labelling with no impure double block and no defect is constant. -/
private theorem const_of_empty
    (hsize : ∀ j, m ≤ (Finset.univ.filter fun u => blk u = j).card) (hs : 2 * s < m)
    (T : V → Bool) (hB : badSet blk s T = ∅) (hF : fset blk s T = ∅) (u v : V) :
    T u = T v := by
  have hpure : ∀ j, dev blk s T j ≤ s := fun j => by
    by_contra h
    have hj : j ∈ badSet blk s T := by simpa [badSet] using h
    rw [hB] at hj
    simp at hj
  have hlab : ∀ j, lab blk s T j = lab blk s T 0 := fun j => by
    have := lab_add hsize hs T 0 j.val (fun k' _ => hpure _)
    rwa [zero_add, ZMod.natCast_zmod_val] at this
  have hT : ∀ u, T u = lab blk s T 0 := fun u => by
    have hu : u ∉ fset blk s T := by
      rw [hF]
      simp
    simp only [fset, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hu
    rw [← hlab (blk u)]
    exact hu (by rw [hB]; simp [nbhd])
  rw [hT u, hT v]

private theorem card_fiber_le
    (hsize : ∀ j, m ≤ (Finset.univ.filter fun u => blk u = j).card ∧
      (Finset.univ.filter fun u => blk u = j).card ≤ 2 * m)
    (hs : 2 * s < m) (B : Finset (ZMod M)) (F : Finset V) :
    ((nonconst : Finset (V → Bool)).filter fun T =>
        (badSet blk s T, fset blk s T) = (B, F)).card ≤
      if (B, F) = (∅, ∅) then 0 else 2 * (2 ^ (20 + 20 * m)) ^ B.card := by
  have hsize1 := fun j => (hsize j).1
  split_ifs with h
  · simp only [Prod.mk.injEq] at h
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T hT hκ
    simp only [Prod.mk.injEq] at hκ
    simp only [nonconst, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨i, j, hij⟩ := hT
    exact hij (const_of_empty hsize1 hs T (hκ.1.trans h.1) (hκ.2.trans h.2) i j)
  · have hinj := Finset.card_le_card_of_injOn
      (s := (nonconst : Finset (V → Bool)).filter fun T =>
        (badSet blk s T, fset blk s T) = (B, F))
      (t := labSet B ×ˢ qSet blk B)
      (fun T => (lab blk s T, fun u => if blk u ∈ nbhd B then T u else false)) ?_ ?_
    · rw [Finset.card_product] at hinj
      refine hinj.trans ?_
      have h1 := card_labSet_le B
      have h2 := card_qSet_le (fun j => (hsize j).2) B
      have h3 := card_nbhd_le B
      calc (labSet B).card * (qSet blk B).card
          ≤ (2 * 2 ^ (2 * (nbhd B).card)) * 2 ^ (2 * m * (nbhd B).card) := Nat.mul_le_mul h1 h2
        _ = 2 * 2 ^ ((2 + 2 * m) * (nbhd B).card) := by
            rw [mul_assoc, ← pow_add]
            ring_nf
        _ ≤ 2 * 2 ^ ((2 + 2 * m) * (10 * B.card)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ h3))
        _ = 2 * (2 ^ (20 + 20 * m)) ^ B.card := by
            rw [← pow_mul]
            ring_nf
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Prod.mk.injEq] at hT
      obtain ⟨_, hB, -⟩ := hT
      simp only [Finset.mem_coe, Finset.mem_product, labSet, qSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro j hj
        by_contra hc
        rw [not_or, ← hB] at hc
        have hj0 := (good_of_near hsize1 hs T hc.1 (near_self j)).1
        have hj1 := (good_of_near hsize1 hs T hc.2 (near_self (j + 1))).1
        exact hj (lab_succ hsize1 hs T j hj0 hj1)
      · intro u hu
        simp [hu]
    · intro T hT T' hT' hTT
      simp only [Finset.mem_coe, Finset.mem_filter, Prod.mk.injEq] at hT hT'
      simp only [Prod.mk.injEq] at hTT
      obtain ⟨hl, hq⟩ := hTT
      funext u
      by_cases hu : blk u ∈ nbhd B
      · have := congrFun hq u
        simpa [hu] using this
      · have h1 : u ∈ fset blk s T ↔ u ∈ fset blk s T' := by rw [hT.2.2, hT'.2.2]
        simp only [fset, Finset.mem_filter, Finset.mem_univ, true_and, hT.2.1, hT'.2.1, hu,
          not_false_eq_true, hl] at h1
        revert h1
        cases T u <;> cases T' u <;> cases lab blk s T' (blk u) <;> simp

private theorem sum_pow_card (α : Type*) [Fintype α] (x : ℝ) :
    ∑ t : Finset α, x ^ t.card = (x + 1) ^ Fintype.card α := by
  classical
  have := Finset.sum_pow_mul_eq_add_pow x 1 (Finset.univ : Finset α)
  simp only [one_pow, mul_one, Finset.powerset_univ, Finset.card_univ] at this
  exact this

/-- **The block bound.** -/
private theorem cutSum_le_blocks (hM : 2 ≤ M)
    (hsize : ∀ j, m ≤ (Finset.univ.filter fun u => blk u = j).card ∧
      (Finset.univ.filter fun u => blk u = j).card ≤ 2 * m)
    (hs : 2 * s < m)
    (hclique : ∀ u v, u ≠ v → (blk v = blk u ∨ blk v = blk u + 1 ∨ blk u = blk v + 1) →
      G.Adj u v)
    (hnear : ∀ u v, G.Adj u v → near (blk u) (blk v))
    (hdeg : ∀ u, (G.neighborFinset u).card = d) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    cutSum G w ≤ 2 * ((1 + 2 ^ (20 + 20 * m) * w ^ ((s + 1) * m / 2)) ^ M *
      (1 + w ^ (d - 10 * s)) ^ Fintype.card V - 1) := by
  set c := (s + 1) * m / 2 with hc
  set Y : ℝ := 2 ^ (20 + 20 * m) with hY
  set z : ℝ := w ^ (d - 10 * s) with hz
  set κ : (V → Bool) → Finset (ZMod M) × Finset V := fun T => (badSet blk s T, fset blk s T)
  set g : Finset (ZMod M) × Finset V → ℝ := fun p => (w ^ c) ^ p.1.card * z ^ p.2.card
    with hg
  have hstep1 : ∀ T, w ^ cutCount G T ≤ g (κ T) := by
    intro T
    have h1 := cost_ge hM (fun j => (hsize j).1) hs hclique hnear hdeg T
    rw [← two_mul_cutCount] at h1
    have h2 : (d - 10 * s) * (fset blk s T).card + c * (badSet blk s T).card ≤
        cutCount G T := by
      have : c * 2 ≤ (s + 1) * m := Nat.div_mul_le_self _ _
      nlinarith
    calc w ^ cutCount G T
        ≤ w ^ ((d - 10 * s) * (fset blk s T).card + c * (badSet blk s T).card) :=
          pow_le_pow_of_le_one hw0 hw1 h2
      _ = g (κ T) := by
          simp only [hg, κ, hz]
          rw [pow_add, pow_mul, pow_mul]
          ring
  have hstep3 : ∀ p : Finset (ZMod M) × Finset V,
      (((nonconst : Finset (V → Bool)).filter fun T => κ T = p).card : ℝ) ≤
        2 * Y ^ p.1.card - (if p = (∅, ∅) then 2 else 0) := by
    intro p
    have h := card_fiber_le hsize hs p.1 p.2
    simp only [Prod.mk.eta] at h
    split_ifs at h ⊢ with hp
    · subst hp
      have : (((nonconst : Finset (V → Bool)).filter fun T => κ T = (∅, ∅)).card : ℝ) ≤ 0 := by
        exact_mod_cast h
      simp only [Finset.card_empty, pow_zero]
      linarith
    · rw [sub_zero, hY]
      exact_mod_cast h
  have hg0 : ∀ p, 0 ≤ g p := fun p => by positivity
  calc cutSum G w = ∑ T ∈ nonconst, w ^ cutCount G T := rfl
    _ ≤ ∑ T ∈ nonconst, g (κ T) := Finset.sum_le_sum fun T _ => hstep1 T
    _ = ∑ p, ∑ T ∈ nonconst with κ T = p, g p := (Finset.sum_fiberwise' nonconst κ g).symm
    _ = ∑ p, g p * (((nonconst : Finset (V → Bool)).filter fun T => κ T = p).card : ℝ) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p, g p * (2 * Y ^ p.1.card - (if p = (∅, ∅) then 2 else 0)) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hstep3 p) (hg0 p)
    _ = 2 * (∑ p : Finset (ZMod M) × Finset V, (Y * w ^ c) ^ p.1.card * z ^ p.2.card) - 2 := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun p _ => ?_
          simp only [hg]
          rw [mul_pow]
          ring
        · simp [hg]
    _ = 2 * ((1 + Y * w ^ c) ^ M * (1 + z) ^ Fintype.card V - 1) := by
        rw [Fintype.sum_prod_type]
        dsimp only
        rw [← Finset.sum_mul_sum, sum_pow_card, sum_pow_card, ZMod.card]
        ring

end Main

end Blocks

/-! ### The ring as a block structure -/

section Ring

private theorem val_sub_fin {n : ℕ} (a b : Fin n) :
    ((a - b : Fin n) : ℕ) =
      if (b : ℕ) ≤ (a : ℕ) then (a : ℕ) - (b : ℕ) else n + (a : ℕ) - (b : ℕ) := by
  split_ifs with h
  · exact Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr h)
  · exact Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))

private theorem card_fin_Ico {n a b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter fun u : Fin n => a ≤ (u : ℕ) ∧ (u : ℕ) < b).card = b - a := by
  rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨y, h, rfl⟩
    exact h
  · intro h
    exact ⟨⟨x, by omega⟩, h, rfl⟩

/-- The block index of `u`: `⌊u / m⌋`, capped at the index `L` of the last block. -/
private def bnat (m L u : ℕ) : ℕ := min (u / m) L

private theorem bnat_le (m L u : ℕ) : bnat m L u ≤ L := min_le_right _ _

private theorem mul_bnat_le (m L u : ℕ) : m * bnat m L u ≤ u :=
  (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le u m)

private theorem lt_mul_bnat {m L u : ℕ} (hm : 0 < m) (h : bnat m L u < L) :
    u < m * bnat m L u + m := by
  have he : bnat m L u = u / m := by
    unfold bnat at h ⊢
    omega
  rw [he]
  have := Nat.lt_mul_div_succ u hm
  rwa [mul_add, mul_one] at this

private theorem bnat_eq_of {m L u k : ℕ} (hm : 0 < m) (hk : k ≤ L) (h1 : m * k ≤ u)
    (h2 : u < m * k + m ∨ k = L) : bnat m L u = k := by
  unfold bnat
  rcases h2 with h2 | rfl
  · have : u / m = k := Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h1)
      (by rw [add_mul, one_mul, mul_comm]; exact h2)
    omega
  · have : k ≤ u / m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact h1)
    omega

private theorem bnat_mono {m L u v : ℕ} (h : u ≤ v) : bnat m L u ≤ bnat m L v :=
  min_le_min_right _ (Nat.div_le_div_right h)

/-- The block of a vertex of the ring, in `ZMod (L + 1)`. -/
private def ringBlk {n : ℕ} (m L : ℕ) (u : Fin n) : ZMod (L + 1) := (bnat m L u : ZMod (L + 1))

private theorem ringBlk_val {n : ℕ} (m L : ℕ) (u : Fin n) :
    (ringBlk m L u).val = bnat m L u := by
  rw [ringBlk, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (bnat_le _ _ _))]

variable {n r m L : ℕ}

private theorem lt_mul_bnat_two (hm : 0 < m) (hnL : n < m * (L + 2)) (u : Fin n) :
    (u : ℕ) < m * bnat m L u + 2 * m := by
  by_cases h : bnat m L u < L
  · have := lt_mul_bnat hm h
    omega
  · have hb : bnat m L u = L := le_antisymm (bnat_le _ _ _) (by omega)
    rw [hb]
    have := u.isLt
    rw [mul_add] at hnL
    omega

private theorem ring_hsize (hm : 0 < m) (hmL : m * (L + 1) ≤ n) (hnL : n < m * (L + 2))
    (j : ZMod (L + 1)) :
    m ≤ (Finset.univ.filter fun u : Fin n => ringBlk m L u = j).card ∧
      (Finset.univ.filter fun u : Fin n => ringBlk m L u = j).card ≤ 2 * m := by
  set k := j.val with hk
  have hkL : k ≤ L := Nat.lt_succ_iff.mp (ZMod.val_lt j)
  have hiff : ∀ u : Fin n, ringBlk m L u = j ↔ m * k ≤ (u : ℕ) ∧ ((u : ℕ) < m * k + m ∨ k = L) := by
    intro u
    constructor
    · intro h
      have hb : bnat m L u = k := by rw [← ringBlk_val, h]
      refine ⟨hb ▸ mul_bnat_le m L u, ?_⟩
      by_cases hkl : k < L
      · exact Or.inl (hb ▸ lt_mul_bnat hm (hb ▸ hkl))
      · exact Or.inr (by omega)
    · intro h
      have hb := bnat_eq_of hm hkL h.1 h.2
      rw [ringBlk, hb, hk, ZMod.natCast_zmod_val]
  by_cases hkl : k < L
  · have heq : (Finset.univ.filter fun u : Fin n => ringBlk m L u = j) =
        Finset.univ.filter fun u : Fin n => m * k ≤ (u : ℕ) ∧ (u : ℕ) < m * k + m := by
      refine Finset.filter_congr fun u _ => ?_
      rw [hiff]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨h1, h2⟩
        · omega
      · exact fun h => ⟨h.1, Or.inl h.2⟩
    have hle : m * k + m ≤ n := by
      have : m * (k + 1) ≤ m * (L + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add, mul_one] at this
      omega
    rw [heq, card_fin_Ico hle]
    omega
  · have hkL' : k = L := by omega
    have heq : (Finset.univ.filter fun u : Fin n => ringBlk m L u = j) =
        Finset.univ.filter fun u : Fin n => m * L ≤ (u : ℕ) ∧ (u : ℕ) < n := by
      refine Finset.filter_congr fun u _ => ?_
      rw [hiff, hkL']
      exact ⟨fun h => ⟨h.1, u.isLt⟩, fun h => ⟨h.1, Or.inr rfl⟩⟩
    rw [heq, card_fin_Ico le_rfl]
    rw [mul_add] at hmL hnL
    omega

private theorem ringBlk_succ {u v : Fin n} (h : ringBlk m L v = ringBlk m L u + 1) :
    (bnat m L v = bnat m L u + 1 ∧ bnat m L u < L) ∨ (bnat m L u = L ∧ bnat m L v = 0) := by
  have hv := congrArg ZMod.val h
  rw [ringBlk_val, show ringBlk m L u + 1 = ((bnat m L u + 1 : ℕ) : ZMod (L + 1)) by
    rw [ringBlk, Nat.cast_add, Nat.cast_one], ZMod.val_natCast] at hv
  have hle := bnat_le m L u
  by_cases hB : bnat m L u < L
  · left
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    exact ⟨hv, hB⟩
  · right
    have hBL : bnat m L u = L := by omega
    rw [hBL, Nat.mod_self] at hv
    exact ⟨hBL, hv⟩

private theorem ring_adj_same (hm : 0 < m) (hnL : n < m * (L + 2)) (h3 : 3 * m ≤ r + 1)
    {u v : Fin n} (hne : u ≠ v) (h : bnat m L u = bnat m L v) : (ringGraph n r).Adj u v := by
  have hu1 := mul_bnat_le m L u
  have hu2 := lt_mul_bnat_two hm hnL u
  have hv1 := mul_bnat_le m L v
  have hv2 := lt_mul_bnat_two hm hnL v
  rw [h] at hu1 hu2
  refine ⟨hne, ?_⟩
  rw [val_sub_fin, val_sub_fin]
  split_ifs <;> omega

private theorem ring_adj_next (hm : 0 < m) (hnL : n < m * (L + 2))
    (h3 : 3 * m ≤ r + 1) {u v : Fin n} (hne : u ≠ v)
    (h : (bnat m L v = bnat m L u + 1 ∧ bnat m L u < L) ∨ (bnat m L u = L ∧ bnat m L v = 0)) :
    (ringGraph n r).Adj u v := by
  have hu1 := mul_bnat_le m L u
  have hu2 := lt_mul_bnat_two hm hnL u
  have hv1 := mul_bnat_le m L v
  have hv2 := lt_mul_bnat_two hm hnL v
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hu3 := lt_mul_bnat hm h2
    rw [h1, mul_add, mul_one] at hv1 hv2
    refine ⟨hne, Or.inr ?_⟩
    rw [val_sub_fin]
    split_ifs <;> omega
  · by_cases hL0 : L = 0
    · exact ring_adj_same hm hnL h3 hne (by rw [h1, h2, hL0])
    · have hv3 := lt_mul_bnat hm (show bnat m L v < L by omega)
      rw [h2, mul_zero] at hv3
      rw [h1] at hu1
      have : m ≤ m * L := Nat.le_mul_of_pos_right m (by omega)
      rw [mul_add] at hnL
      refine ⟨hne, Or.inr ?_⟩
      rw [val_sub_fin]
      split_ifs <;> omega

private theorem ring_clique (hm : 0 < m) (hnL : n < m * (L + 2))
    (h3 : 3 * m ≤ r + 1) (u v : Fin n) (hne : u ≠ v)
    (h : ringBlk m L v = ringBlk m L u ∨ ringBlk m L v = ringBlk m L u + 1 ∨
      ringBlk m L u = ringBlk m L v + 1) : (ringGraph n r).Adj u v := by
  rcases h with h | h | h
  · refine ring_adj_same hm hnL h3 hne ?_
    rw [← ringBlk_val, ← ringBlk_val, h]
  · exact ring_adj_next hm hnL h3 hne (ringBlk_succ h)
  · exact (ring_adj_next hm hnL h3 (Ne.symm hne) (ringBlk_succ h)).symm

private theorem ring_near_of_lt (hm : 0 < m) (hmL : m * (L + 1) ≤ n) (u v : Fin n)
    (ht : ((v - u : Fin n) : ℕ) < 4 * m) : near (ringBlk m L u) (ringBlk m L v) := by
  have hu1 := mul_bnat_le m L u
  have hv1 := mul_bnat_le m L v
  have huL := bnat_le m L u
  have hvL := bnat_le m L v
  have hun := u.isLt
  rw [val_sub_fin] at ht
  split_ifs at ht with huv
  · have hmono := bnat_mono (m := m) (L := L) huv
    have hk : bnat m L v ≤ bnat m L u + 4 := by
      by_cases hB : bnat m L u < L
      · have hu3 := lt_mul_bnat hm hB
        have : m * bnat m L v < m * (bnat m L u + 5) := by
          rw [mul_add]
          omega
        have := Nat.lt_of_mul_lt_mul_left this
        omega
      · omega
    refine ⟨bnat m L v - bnat m L u, by omega, Or.inl ?_⟩
    rw [ringBlk, ringBlk, ← Nat.cast_add]
    congr 1
    omega
  · have hk : L + 1 - bnat m L u + bnat m L v ≤ 4 := by
      by_cases hB : bnat m L u < L
      · have hu3 := lt_mul_bnat hm hB
        have : m * (L + bnat m L v + 1) < m * (bnat m L u + 5) := by
          rw [mul_add, mul_add, mul_add, mul_one]
          rw [mul_add, mul_one] at hmL
          omega
        have := Nat.lt_of_mul_lt_mul_left this
        omega
      · have : m * bnat m L v < m * 4 := by omega
        have := Nat.lt_of_mul_lt_mul_left this
        omega
    refine ⟨L + 1 - bnat m L u + bnat m L v, hk, Or.inl ?_⟩
    rw [ringBlk, ringBlk, ← Nat.cast_add,
      show bnat m L u + (L + 1 - bnat m L u + bnat m L v) = (L + 1) + bnat m L v by omega,
      Nat.cast_add, ZMod.natCast_self, zero_add]

private theorem ring_near (hm : 0 < m) (hmL : m * (L + 1) ≤ n) (h4 : min r (n / 2) < 4 * m)
    (u v : Fin n) (hadj : (ringGraph n r).Adj u v) : near (ringBlk m L u) (ringBlk m L v) := by
  obtain ⟨hne, h⟩ := hadj
  have hsum : ((v - u : Fin n) : ℕ) + ((u - v : Fin n) : ℕ) = n := by
    have hne' : (u : ℕ) ≠ v := fun h => hne (Fin.ext h)
    rw [val_sub_fin, val_sub_fin]
    have := u.isLt
    have := v.isLt
    split_ifs <;> omega
  have : ((v - u : Fin n) : ℕ) < 4 * m ∨ ((u - v : Fin n) : ℕ) < 4 * m := by omega
  rcases this with h1 | h1
  · exact ring_near_of_lt hm hmL u v h1
  · exact near_symm (ring_near_of_lt hm hmL v u h1)

private theorem ringGraph_adj_iff {i j : Fin n} :
    (ringGraph n r).Adj i j ↔
      i ≠ j ∧ (((i - j : Fin n) : ℕ) ≤ r ∨ ((j - i : Fin n) : ℕ) ≤ r) := Iff.rfl

private theorem ring_deg_eq [NeZero n] (u : Fin n) :
    ((ringGraph n r).neighborFinset u).card = ((ringGraph n r).neighborFinset 0).card := by
  refine Finset.card_nbij' (fun v => v - u) (fun w => w + u) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ringGraph_adj_iff] at hv ⊢
    refine ⟨fun h => hv.1 ?_, ?_⟩
    · rw [eq_comm, ← sub_eq_zero, ← h]
    · rw [zero_sub, neg_sub, sub_zero]
      exact hv.2
  · intro w hw
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ringGraph_adj_iff] at hw ⊢
    refine ⟨fun h => hw.1 ?_, ?_⟩
    · have := congrArg (· - u) h
      simpa using this
    · rw [show u - (w + u) = 0 - w by abel, show w + u - u = w - 0 by abel]
      exact hw.2
  · intro v _
    simp
  · intro w _
    simp

private theorem ring_deg_ge (hn : 0 < n) :
    min r (n / 2) ≤ ((ringGraph n r).neighborFinset ⟨0, hn⟩).card := by
  have hsub : (Finset.univ.filter fun v : Fin n => 1 ≤ (v : ℕ) ∧ (v : ℕ) < min r (n / 2) + 1) ⊆
      (ringGraph n r).neighborFinset ⟨0, hn⟩ := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [SimpleGraph.mem_neighborFinset, ringGraph_adj_iff]
    refine ⟨fun h => by rw [← h] at hv; simp at hv, Or.inr ?_⟩
    rw [val_sub_fin]
    simp only [Nat.zero_le, ite_true]
    omega
  have := Finset.card_le_card hsub
  rw [card_fin_Ico (by omega)] at this
  omega

private theorem ring_deg_le (hn : 0 < n) :
    ((ringGraph n r).neighborFinset ⟨0, hn⟩).card ≤ 2 * min r (n / 2) := by
  have hsub : (ringGraph n r).neighborFinset ⟨0, hn⟩ ⊆
      (Finset.univ.filter fun v : Fin n => 1 ≤ (v : ℕ) ∧ (v : ℕ) < min r (n / 2) + 1) ∪
      (Finset.univ.filter fun v : Fin n => n - min r (n / 2) ≤ (v : ℕ) ∧ (v : ℕ) < n) := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset, ringGraph_adj_iff] at hv
    obtain ⟨hne, h⟩ := hv
    have hv0 : (v : ℕ) ≠ 0 := fun h => hne (Fin.ext h.symm)
    have h0 : ((⟨0, hn⟩ : Fin n) : ℕ) = 0 := rfl
    rw [val_sub_fin, val_sub_fin, h0] at h
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have := v.isLt
    split_ifs at h <;> omega
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [card_fin_Ico (by omega), card_fin_Ico le_rfl] at this
  omega

/-- The block bound for the ring. -/
private theorem ring_cutSum_le (hn : 0 < n) (hm3 : 3 ≤ m) (hmL : m * (L + 1) ≤ n)
    (hnL : n < m * (L + 2)) (h3 : 3 * m ≤ min r (n / 2) + 1) (h4 : min r (n / 2) < 4 * m)
    (hL : 1 ≤ L) {s : ℕ} (hs : 2 * s < m) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    cutSum (ringGraph n r) w ≤ 2 * ((1 + 2 ^ (20 + 20 * m) * w ^ ((s + 1) * m / 2)) ^ (L + 1) *
      (1 + w ^ (((ringGraph n r).neighborFinset ⟨0, hn⟩).card - 10 * s)) ^ n - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hm : 0 < m := by omega
  have h3' : 3 * m ≤ r + 1 := by omega
  have hdeg : ∀ u : Fin n, ((ringGraph n r).neighborFinset u).card =
      ((ringGraph n r).neighborFinset ⟨0, hn⟩).card := fun u => ring_deg_eq u
  have := cutSum_le_blocks (M := L + 1) (G := ringGraph n r) (blk := ringBlk m L) (by omega)
    (ring_hsize hm hmL hnL) hs (ring_clique hm hnL h3') (ring_near hm hmL h4) hdeg hw0 hw1
  simpa only [Fintype.card_fin] using this

end Ring

/-! ### Asymptotics -/

private theorem one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k ≤ Real.exp (k * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k

/-- The explicit bound on the cut sum of the ring, for `n` large. -/
private theorem key_bound {n r K : ℕ} {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hK : 7 ≤ K)
    (hKε : 20 * (1 + ε) ≤ 3 * ε * K) (hn : 0 < n) (hm : 128 * K ≤ min r (n / 2) / 3)
    (hlogn : 1344 * K ≤ Real.log n)
    (hd : (1 + ε) * Real.log n ≤ a * ((ringGraph n r).neighborFinset ⟨0, hn⟩).card) :
    cutSum (ringGraph n r) (Real.exp (-a)) ≤
      2 * (Real.exp (Real.exp (-Real.log n) + Real.exp (-(ε / 2) * Real.log n)) - 1) := by
  set r' := min r (n / 2) with hr'
  set m := r' / 3 with hmdef
  set d := ((ringGraph n r).neighborFinset ⟨0, hn⟩).card with hddef
  set s := m / K with hsdef
  set L := n / m - 1 with hLdef
  have hK0 : 0 < K := by omega
  have hm896 : 896 ≤ m := by omega
  have hm0 : 0 < m := by omega
  have h3 : 3 * m ≤ r' := by omega
  have h3' : r' ≤ 3 * m + 2 := by omega
  have hmn : 2 * m ≤ n := by omega
  have hnm : 2 ≤ n / m := (Nat.le_div_iff_mul_le hm0).mpr (by omega)
  have hL1 : L + 1 = n / m := by omega
  have hmL : m * (L + 1) ≤ n := by
    rw [hL1]
    exact Nat.mul_div_le n m
  have hnL : n < m * (L + 2) := by
    rw [show L + 2 = n / m + 1 by omega]
    exact Nat.lt_mul_div_succ n hm0
  have hLn : L + 1 ≤ n := by
    rw [hL1]
    exact Nat.div_le_self n m
  have hsK : s * K ≤ m := Nat.div_mul_le_self m K
  have hmK : m < (s + 1) * K := by
    have := Nat.lt_div_mul_add (a := m) hK0
    rw [add_mul, one_mul]
    exact this
  have hs2 : 2 * s < m := by nlinarith
  have hdge : r' ≤ d := ring_deg_ge hn
  have hdle : d ≤ 2 * r' := ring_deg_le hn
  have h10 : 10 * s ≤ d := by nlinarith
  have hw0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hw1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcut := ring_cutSum_le (r := r) hn (by omega : 3 ≤ m) hmL hnL (by omega) (by omega)
    (by omega) hs2 hw0 hw1
  set c := (s + 1) * m / 2 with hc
  set y : ℝ := 2 ^ (20 + 20 * m) * Real.exp (-a) ^ c with hy
  set z : ℝ := Real.exp (-a) ^ (d - 10 * s) with hz
  have hy0 : 0 ≤ y := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hlog0 : 0 ≤ Real.log n := le_trans (by positivity) hlogn
  have hnexp : (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log (by exact_mod_cast hn)).symm
  have hK' : (7 : ℝ) ≤ K := by exact_mod_cast hK
  have hd' : (d : ℝ) ≤ 8 * m := by
    have : d ≤ 8 * m := by omega
    exact_mod_cast this
  have hz' : n * z ≤ Real.exp (-(ε / 2) * Real.log n) := by
    have hzexp : z = Real.exp (-(a * ((d - 10 * s : ℕ) : ℝ))) := by
      rw [hz, ← Real.exp_nat_mul]
      ring_nf
    have hcast : ((d - 10 * s : ℕ) : ℝ) = d - 10 * s := by
      rw [Nat.cast_sub h10]
      push_cast
      ring
    have key : (1 + ε / 2) * Real.log n ≤ a * ((d : ℝ) - 10 * s) := by
      have hsK' : (s : ℝ) * K ≤ m := by exact_mod_cast hsK
      have h3m : 3 * (m : ℝ) ≤ d := by exact_mod_cast (h3.trans hdge)
      have h1 : (s : ℝ) * (3 * K) ≤ d := by linarith
      have h2 : a * (10 * s) * (3 * K) ≤ 10 * (a * d) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 10 * a)
        linarith
      have h4 : (1 + ε) * Real.log n * (3 * K - 10) ≤ a * d * (3 * K - 10) :=
        mul_le_mul_of_nonneg_right hd (by linarith)
      have h5 : (1 + ε / 2) * Real.log n * (3 * K) ≤ (1 + ε) * Real.log n * (3 * K - 10) := by
        have := mul_le_mul_of_nonneg_left hKε hlog0
        linarith
      have h6 : (1 + ε / 2) * Real.log n * (3 * K) ≤ a * ((d : ℝ) - 10 * s) * (3 * K) := by
        linarith
      exact le_of_mul_le_mul_right h6 (by linarith)
    rw [hzexp, hcast]
    conv_lhs => rw [hnexp]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hy' : n * y ≤ Real.exp (-Real.log n) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hyexp : y = Real.exp ((20 + 20 * m : ℕ) * Real.log 2 - a * c) := by
      have h2 : (2 : ℝ) ^ (20 + 20 * m) = Real.exp ((20 + 20 * m : ℕ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have h3 : Real.exp (-a) ^ c = Real.exp (c * (-a)) := (Real.exp_nat_mul _ _).symm
      rw [hy, h2, h3, ← Real.exp_add]
      ring_nf
    have hcnat : (s + 1) * m ≤ 4 * c := by
      have : m ≤ (s + 1) * m := Nat.le_mul_of_pos_left m (by omega)
      omega
    have hcR : ((s : ℝ) + 1) * m ≤ 4 * c := by exact_mod_cast hcnat
    have hmKR : (m : ℝ) ≤ (s + 1) * K := by exact_mod_cast hmK.le
    have hm0R : (0 : ℝ) ≤ m := by positivity
    have hK0R : (0 : ℝ) ≤ K := by positivity
    have ham : Real.log n ≤ a * (8 * m) := by
      have : a * d ≤ a * (8 * m) := mul_le_mul_of_nonneg_left hd' ha
      have : Real.log n ≤ (1 + ε) * Real.log n := by nlinarith
      linarith
    have hmR : (128 : ℝ) * K ≤ m := by exact_mod_cast (show 128 * K ≤ m by omega)
    have hm20 : (20 : ℝ) ≤ m := by exact_mod_cast (show 20 ≤ m by omega)
    have hmm : (m : ℝ) * m ≤ 4 * K * c := by
      have h1 := mul_le_mul_of_nonneg_right hmKR hm0R
      have h2 := mul_le_mul_of_nonneg_left hcR hK0R
      linarith
    have hac1 : Real.log n * m ≤ 32 * K * (a * c) := by
      have h1 := mul_le_mul_of_nonneg_right ham hm0R
      have h2 := mul_le_mul_of_nonneg_left hmm (by positivity : (0 : ℝ) ≤ 8 * a)
      linarith
    have hac2 : 32 * K * (2 * Real.log n + 20 + 20 * m) ≤ Real.log n * m := by
      have h1 := mul_le_mul_of_nonneg_left hmR hlog0
      have h2 := mul_le_mul_of_nonneg_right hlogn hm0R
      have h3 := mul_le_mul_of_nonneg_left hm20 hK0R
      linarith
    have hac : 2 * Real.log n + 20 + 20 * m ≤ a * c := by
      have : 32 * K * (2 * Real.log n + 20 + 20 * m) ≤ 32 * K * (a * c) := hac2.trans hac1
      exact le_of_mul_le_mul_left this (by positivity)
    rw [hyexp]
    conv_lhs => rw [hnexp]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have : ((20 : ℝ) + 20 * m) * Real.log 2 ≤ 20 + 20 * m :=
      mul_le_of_le_one_right (by positivity) hlog2
    linarith
  have hLR : ((L + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hLn
  calc cutSum (ringGraph n r) (Real.exp (-a))
      ≤ 2 * ((1 + y) ^ (L + 1) * (1 + z) ^ n - 1) := hcut
    _ ≤ 2 * (Real.exp (n * y) * Real.exp (n * z) - 1) := by
        have h1 : (1 + y) ^ (L + 1) ≤ Real.exp (n * y) :=
          (one_add_pow_le_exp hy0 _).trans (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hLR hy0))
        have h2 : (1 + z) ^ n ≤ Real.exp (n * z) := one_add_pow_le_exp hz0 n
        have h3 : 0 ≤ (1 + z) ^ n := by positivity
        have := mul_le_mul h1 h2 h3 (Real.exp_pos _).le
        linarith
    _ ≤ 2 * (Real.exp (Real.exp (-Real.log n) + Real.exp (-(ε / 2) * Real.log n)) - 1) := by
        rw [← Real.exp_add]
        have : Real.exp (n * y + n * z) ≤
            Real.exp (Real.exp (-Real.log n) + Real.exp (-(ε / 2) * Real.log n)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith

/-! ### The theorem -/

/-- **Achievability of the information limit on rings.** Fix an error rate `θ` with
`0 < θ < 1/2`, `ε > 0`, `c > 0`, locality radii `r n` and sampling rates `λ n ≥ 0`. If eventually
`r n ≥ c (log n) ^ 3` and the expected sample size `m = λ |E(R_r)|` of the ring
`ringGraph n (r n)` is at least `(1 + ε) m*`, with `m* = ringThreshold n θ`, then there are
estimators `ψ n` whose worst-case error probability `P_e(ψ n)` tends to `0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 1 (achievability part), equations (5)–(6). -/
public theorem ringGraph_exists_worstCaseError_tendsto_zero {θ : unitInterval}
    (hθ₀ : 0 < (θ : ℝ)) (hθ₁ : (θ : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε) {c : ℝ} (hc : 0 < c)
    (r : ℕ → ℕ) (lam : ℕ → ℝ≥0) (hr : ∀ᶠ n : ℕ in atTop, c * Real.log n ^ 3 ≤ r n)
    (hm : ∀ᶠ n in atTop, (1 + ε) * ringThreshold n θ ≤ sampleSize (ringGraph n (r n)) (lam n)) :
    ∃ ψ : ∀ n : ℕ, ((ringGraph n (r n)).edgeSet → SampleList Bool) → Fin n → Bool,
      Tendsto (fun n => worstCaseError (pairwiseLaw (ringGraph n (r n)) (lam n) θ) (ψ n))
        atTop (𝓝 0)
    := by
  set D := 1 - 2 * √((θ : ℝ) * (1 - θ)) with hD
  have hD0 : 0 < D := by
    have h1 : (θ : ℝ) * (1 - θ) < 1 / 4 := by nlinarith
    have h2 : √((θ : ℝ) * (1 - θ)) < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = √(1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by nlinarith) h1
    linarith
  obtain ⟨K, hK7, hKε⟩ : ∃ K : ℕ, 7 ≤ K ∧ 20 * (1 + ε) ≤ 3 * ε * K := by
    refine ⟨⌈20 * (1 + ε) / (3 * ε)⌉₊ + 7, by omega, ?_⟩
    have h := Nat.le_ceil (20 * (1 + ε) / (3 * ε))
    have h' : 20 * (1 + ε) / (3 * ε) * (3 * ε) = 20 * (1 + ε) :=
      div_mul_cancel₀ _ (by positivity)
    push_cast
    nlinarith
  refine ⟨fun n => mle (ringGraph n (r n)) (lam n) θ, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set β : ℕ → ℝ := fun n =>
    2 * (Real.exp (Real.exp (-Real.log n) + Real.exp (-(ε / 2) * Real.log n)) - 1) with hβdef
  have hβ : Tendsto β atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-Real.log n)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlog
    have h2 : Tendsto (fun n : ℕ => Real.exp (-(ε / 2) * Real.log n)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hlog.const_mul_atTop (show 0 < ε / 2 by positivity))
      refine h.congr fun n => ?_
      simp [neg_mul]
    have h3 := (((Real.continuous_exp.tendsto 0).comp (by simpa using h1.add h2)).sub_const
      1).const_mul 2
    simpa [hβdef] using h3
  have hbound : ∀ᶠ n : ℕ in atTop,
      worstCaseError (pairwiseLaw (ringGraph n (r n)) (lam n) θ)
        (mle (ringGraph n (r n)) (lam n) θ) ≤ β n := by
    filter_upwards [hr, hm, hlog.eventually_ge_atTop (max 1 (max (1344 * K) (384 * K / c))),
      Filter.eventually_ge_atTop (768 * K + 2)] with n hrn hmn hlogn hn
    have hn0 : 0 < n := by omega
    have hlog1 : 1 ≤ Real.log n := le_trans (le_max_left _ _) hlogn
    have hlogK : 1344 * (K : ℝ) ≤ Real.log n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogn
    have hlogc : 384 * (K : ℝ) / c ≤ Real.log n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogn
    have hrK : 384 * K ≤ r n := by
      have h1 : Real.log n ≤ Real.log n ^ 3 := le_self_pow₀ hlog1 (by norm_num)
      have h2 : 384 * (K : ℝ) ≤ c * Real.log n := by
        rw [div_le_iff₀ hc] at hlogc
        linarith
      have h3 : c * Real.log n ≤ c * Real.log n ^ 3 := mul_le_mul_of_nonneg_left h1 hc.le
      have : (384 * K : ℝ) ≤ r n := by linarith
      exact_mod_cast this
    have hm' : 128 * K ≤ min (r n) (n / 2) / 3 := by omega
    set d := ((ringGraph n (r n)).neighborFinset ⟨0, hn0⟩).card with hd
    have hE : 2 * ((ringGraph n (r n)).edgeFinset.card : ℝ) = n * d := by
      have : NeZero n := ⟨by omega⟩
      have h := (ringGraph n (r n)).sum_degrees_eq_twice_card_edges
      have hdeg : ∀ u : Fin n, (ringGraph n (r n)).degree u = d := fun u => ring_deg_eq u
      simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
      exact_mod_cast h.symm
    have hdR : (1 + ε) * Real.log n ≤ (lam n * D) * d := by
      rw [ringThreshold_eq n hθ₀ (by linarith), ← hD] at hmn
      unfold sampleSize at hmn
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      have h1 : (1 + ε) * (n * Real.log n / (2 * D)) * (2 * D) = (1 + ε) * Real.log n * n := by
        field_simp
      have h2 := mul_le_mul_of_nonneg_right hmn (by positivity : (0 : ℝ) ≤ 2 * D)
      rw [h1] at h2
      have h3 : (lam n : ℝ) * (ringGraph n (r n)).edgeFinset.card * (2 * D) =
          (lam n * D) * d * n := by
        rw [show (lam n : ℝ) * (ringGraph n (r n)).edgeFinset.card * (2 * D) =
          lam n * D * (2 * (ringGraph n (r n)).edgeFinset.card) by ring, hE]
        ring
      rw [h3] at h2
      exact le_of_mul_le_mul_right h2 hnR
    have hwce : worstCaseError (pairwiseLaw (ringGraph n (r n)) (lam n) θ)
        (mle (ringGraph n (r n)) (lam n) θ) ≤
          cutSum (ringGraph n (r n)) (Real.exp (-(lam n * D))) :=
      ciSup_le fun X => errorProb_mle_le _ _ _ X
    exact hwce.trans (key_bound (by positivity) hε hK7 hKε hn0 hm' hlogK hdR)
  exact squeeze_zero' (Eventually.of_forall fun n => (worstCaseError_mem_Icc _).1) hbound hβ

end WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

end
