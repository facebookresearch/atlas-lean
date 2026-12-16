/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomWalkTailMeasurability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Sparre Andersen's universal survival law

Split at the unique maximum. The reversed increments before it and the negated increments
after it form two independent walks with the original step law. Summing over the possible
locations identifies the self-convolution of the survival sequence, including its zeroth term.
-/

noncomputable section
namespace ProbabilityTheory.SparreAndersen
open MeasureTheory ProbabilityTheory Filter Set Finset Topology
open scoped ENNReal NNReal ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)
private abbrev S := @randomWalkPartialSum Ω
private abbrev path {n : ℕ} (x : Fin n → ℝ) (m : ℕ) :=
  ∑ i ∈ range m, if h : i < n then x ⟨i, h⟩ else 0
private def pos (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ j : Fin n, 0 < path x (j.val + 1)}
private abbrev M (μ : Measure ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n ↦ μ)
private abbrev q (μ : Measure ℝ) (n : ℕ) := (M μ n).real (pos n)
private abbrev peak (X : ℕ → Ω → ℝ) (n k : ℕ) := {ω | ∀ j ≤ n, j ≠ k → S X j ω < S X k ω}
private lemma mpos (n : ℕ) : MeasurableSet (pos n) := by
  have hm (i : ℕ) : Measurable (fun x : Fin n → ℝ ↦ if h : i < n then x ⟨i, h⟩ else 0) := by
    split <;> first | exact measurable_pi_apply _ | exact measurable_const
  unfold pos; simp only [Set.ofPred_forall]; apply MeasurableSet.iInter
  exact fun j : Fin n ↦ measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun i _ ↦ hm i)
private lemma path_coord {n m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) :
    path (fun i : Fin n ↦ f i.val) m = ∑ i ∈ range m, f i := by
  apply Finset.sum_congr rfl; intro i hi; simp [lt_of_lt_of_le (mem_range.1 hi) hm]

private abbrev idx (k s : ℕ) : Fin k ⊕ Fin s → ℕ :=
  Sum.elim (fun j ↦ k - 1 - j.val) (fun j ↦ k + j.val)
private abbrev tr {k s : ℕ} : Fin k ⊕ Fin s → ℝ → ℝ := Sum.elim (fun _ ↦ id) (fun _ ↦ Neg.neg)
private lemma inj (k s : ℕ) : Function.Injective (idx k s) := by
  intro a b; cases a with
  | inl i => cases b with
    | inl j => intro h; congr 1; apply Fin.ext; change k - 1 - i.val = k - 1 - j.val at h; omega
    | inr j => intro h; change k - 1 - i.val = k + j.val at h; omega
  | inr i => cases b with
    | inl j => intro h; change k + i.val = k - 1 - j.val at h; omega
    | inr j => intro h; congr 1; apply Fin.ext; exact Nat.add_left_cancel h

variable (hl : ∀ i, HasLaw (X i) μ P) (hi : iIndepFun X P) (hs : μ.map Neg.neg = μ)
include hl hi hs in
omit [IsProbabilityMeasure P] in
private lemma blocks (k s : ℕ) : HasLaw
    (fun ω ↦ (fun i : Fin k ↦ X (k - 1 - i.val) ω, fun j : Fin s ↦ -X (k + j.val) ω))
    ((M μ k).prod (M μ s)) P := by
  have htr (a : Fin k ⊕ Fin s) : Measurable (@tr k s a) := by
    cases a <;> first | exact measurable_id | exact measurable_neg
  have htl (a : Fin k ⊕ Fin s) : HasLaw (tr a) μ μ := by
    cases a with
    | inl i => exact (MeasurePreserving.id μ).hasLaw
    | inr j => exact ⟨measurable_neg.aemeasurable, hs⟩
  have h := ((hi.precomp (inj k s)).comp tr htr).hasLaw_pi fun a ↦ (htl a).comp (hl (idx k s a))
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin s ↦ μ)).hasLaw.comp h

omit [MeasurableSpace Ω] in
private lemma before (k : ℕ) (ω : Ω) (j : Fin k) :
    path (fun i : Fin k ↦ X (k - 1 - i.val) ω) (j.val + 1) = S X k ω - S X (k - 1 - j.val) ω := by
  rw [path_coord (Nat.succ_le_of_lt j.isLt) (fun i ↦ X (k - 1 - i) ω)]
  let a := k - 1 - j.val
  have ha : a + (j.val + 1) = k := by dsimp [a]; omega
  have he : (∑ i ∈ range (j.val + 1), X (k - 1 - i) ω) = ∑ i ∈ range (j.val + 1), X (a + i) ω := by
    rw [← sum_range_reflect (fun i ↦ X (a + i) ω)]
    apply Finset.sum_congr rfl; intro i hi'; have hh := mem_range.1 hi'; congr 1; dsimp [a]; omega
  rw [he]; have h := sum_range_add (fun i ↦ X i ω) a (j.val + 1); rw [ha] at h
  change _ = (∑ i ∈ range k, X i ω) - ∑ i ∈ range a, X i ω; linarith

omit [MeasurableSpace Ω] in
private lemma after' (k s : ℕ) (ω : Ω) (j : Fin s) :
    path (fun i : Fin s ↦ -X (k + i.val) ω) (j.val + 1) = S X k ω - S X (k + (j.val + 1)) ω := by
  rw [path_coord (Nat.succ_le_of_lt j.isLt) (fun i ↦ -X (k + i) ω), Finset.sum_neg_distrib]
  dsimp only [S, randomWalkPartialSum]; rw [sum_range_add (fun i ↦ X i ω) k (j.val + 1)]; ring

include hl hi hs in
omit [IsProbabilityMeasure P] in
private lemma factor (k s : ℕ) : P.real (peak X (k + s) k) = q μ k * q μ s := by
  -- The maximizer is strict on both sides: reverse the past and reflect the future.
  have hb := (blocks hl hi hs k s).measureReal_eq (p := fun z ↦ z ∈ (pos k) ×ˢ (pos s))
    ((mpos k).prod (mpos s))
  let E := {ω | (fun i : Fin k ↦ X (k - 1 - i.val) ω) ∈ pos k ∧
    (fun j : Fin s ↦ -X (k + j.val) ω) ∈ pos s}
  change P.real E = _ at hb
  suffices he : peak X (k + s) k = E by
    rw [he, hb]; exact measureReal_prod_prod (pos k) (pos s)
  ext ω; change (∀ j ≤ k + s, j ≠ k → _) ↔ (∀ i : Fin k, 0 < _) ∧ (∀ j : Fin s, 0 < _)
  simp only [before, after', sub_pos]; constructor
  · intro hp; exact ⟨fun i ↦ hp _ (by omega) (by omega), fun j ↦ hp _ (by omega) (by omega)⟩
  · rintro ⟨h₁, h₂⟩ j hj hne; rcases lt_or_gt_of_ne hne with h | h
    · have he := h₁ ⟨k - 1 - j, by omega⟩
      simpa only [show k - 1 - (k - 1 - j) = j by omega] using he
    · have he := h₂ ⟨j - 1 - k, by omega⟩
      simpa only [show k + (j - 1 - k + 1) = j by omega] using he

variable (hm : ∀ i, AEMeasurable (X i) P) [NullSingletonClass μ]
include hl hi hm in
private lemma block_null (i j : ℕ) (hij : i ≤ j) (a : ℝ) :
    P {ω | S X (j + 1) ω - S X i ω = a} = 0 := by
  let A (ω : Ω) := ∑ t ∈ Finset.Ico i j, X t ω
  have hA : AEMeasurable A P := Finset.aemeasurable_fun_sum _ fun t _ ↦ hm t
  have hind : IndepFun A (X j) P := by
    have he : A = ∑ t ∈ Finset.Ico i j, X t := by funext ω; simp [A, Finset.sum_apply]
    rw [he]; exact hi.indepFun_finsetSum_of_notMem₀ hm (by simp)
  -- Condition on the sum up to the last increment; each equality fiber is a singleton.
  have hj := hind.hasLaw_prod (show HasLaw A (P.map A) P from ⟨hA, rfl⟩) (hl j)
  let E := {p : ℝ × ℝ | p.1 + p.2 = a}
  have hE : MeasurableSet E := (measurable_fst.add measurable_snd) (measurableSet_singleton a)
  have he : {ω | S X (j + 1) ω - S X i ω = a} = {ω | (A ω, X j ω) ∈ E} := by
    ext ω; change (_ - _ = a) ↔ (_ + _ = a)
    simp only [S, randomWalkPartialSum, A, sum_range_succ, sum_Ico_eq_sub _ hij]; ring_nf
  rw [he, hj.measure_eq (p := (· ∈ E)) hE]; change ((P.map A).prod μ) E = 0
  rw [Measure.prod_apply hE]; have hzero (x : ℝ) : μ (Prod.mk x ⁻¹' E) = 0 := by
    rw [show Prod.mk x ⁻¹' E = {a - x} from ?_, measure_singleton]
    ext y; change x + y = a ↔ y = a - x; constructor <;> intro <;> linarith
  simp_rw [hzero]; simp

include hl hi hm in
private lemma distinct : ∀ᵐ ω ∂P, Function.Injective (fun j ↦ S X j ω) := by
  have hb (i j : ℕ) : ∀ᵐ ω ∂P, i < j → S X i ω ≠ S X j ω := by
    by_cases h : i < j
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      have hh : ∀ᵐ ω ∂P, S X (t + 1) ω - S X i ω ≠ 0 := by
        rw [ae_iff]; simpa using block_null hl hi hm i t (by omega) 0
      filter_upwards [hh] with ω hh _ he; exact hh (sub_eq_zero.2 he.symm)
    · exact ae_of_all _ fun _ hh ↦ (h hh).elim
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hb i)] with ω hω
  intro i j he; by_contra hn; rcases lt_or_gt_of_ne hn with h | h
  · exact hω i j h he
  · exact hω j i h he.symm

include hl hi hs hm in
private lemma convolution (n : ℕ) : ∑ k ∈ range (n + 1), q μ k * q μ (n - k) = 1 := by
  have hmS (i) : AEMeasurable (S X i) P := Finset.aemeasurable_fun_sum _ fun _ _ ↦ hm _
  have hp (k) : NullMeasurableSet (peak X n k) P := by
    unfold peak; simp only [Set.ofPred_forall]; exact NullMeasurableSet.iInter fun j ↦
      NullMeasurableSet.iInter fun _ ↦ NullMeasurableSet.iInter fun _ ↦
        nullMeasurableSet_lt (hmS j) (hmS k)
  have hd : (↑(range (n + 1)) : Set ℕ).PairwiseDisjoint (peak X n) := by
    intro i hi' j hj' hij; rw [Function.onFun, Set.disjoint_left]; intro ω h₁ h₂
    exact (h₁ j (by simpa using mem_range.1 hj') hij.symm).not_gt
      (h₂ i (by simpa using mem_range.1 hi') hij)
  have hu : (⋃ k ∈ range (n + 1), peak X n k) =ᵐ[P] Set.univ := by
    filter_upwards [distinct hl hi hm] with ω hω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hk, h⟩ := (range (n + 1)).exists_max_image (fun j ↦ S X j ω) ⟨0, by simp⟩
    exact ⟨k, hk, fun j hj hne ↦
      lt_of_le_of_ne (h _ (mem_range.2 (by omega))) (fun he ↦ hne (hω he))⟩
  rw [← probReal_univ (μ := P), ← measureReal_congr hu,
    measureReal_biUnion_finset₀ hd.aedisjoint (fun k _ ↦ hp k)]
  apply Finset.sum_congr rfl; intro k hk; have hle : k ≤ n := by simpa using mem_range.1 hk
  simpa only [Nat.add_sub_of_le hle] using (factor hl hi hs k (n - k)).symm

private abbrev surv (X : ℕ → Ω → ℝ) (n : ℕ) := {ω | ∀ j, 0 < j → j ≤ n → 0 < S X j ω}
private abbrev τ (X : ℕ → Ω → ℝ) := hittingAfter (S X) (Iic 0) 1
omit [MeasurableSpace Ω] in
private lemma survive (n : ℕ) : {ω | (n : WithTop ℕ) < τ X ω} = surv X n := by
  ext ω; change (n : WithTop ℕ) < hittingAfter (S X) (Iic 0) 1 ω ↔ ∀ j, 0 < j → j ≤ n → 0 < S X j ω
  rw [← not_le]; have hh := hittingAfter_le_iff (u := S X) (s := Iic 0) (n := 1) (i := n) (ω := ω)
  constructor
  · intro h j hj hjn; exact lt_of_not_ge fun he ↦ h (hh.2 ⟨j, ⟨hj, hjn⟩, he⟩)
  · intro h he; obtain ⟨j, hj, hbad⟩ := hh.1 he; exact (h j hj.1 hj.2).not_ge hbad

include hl hi in
omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [NullSingletonClass μ] in
private lemma surv_prob (n : ℕ) : P.real (surv X n) = q μ n := by
  have hh := (hi.precomp Fin.val_injective).hasLaw_pi (fun i : Fin n ↦ hl i.val)
  have he := hh.measureReal_eq (p := (· ∈ pos n)) (mpos n)
  apply Eq.trans _ he; congr 1; ext ω; change (∀ j, 0 < j → j ≤ n → _) ↔ ∀ i : Fin n, _
  change (∀ j, 0 < j → j ≤ n → 0 < S X j ω) ↔
    ∀ j : Fin n, 0 < path (fun i : Fin n ↦ X i.val ω) (j.val + 1)
  simp_rw [fun (j : Fin n) ↦ path_coord (Nat.succ_le_of_lt j.isLt) (fun i ↦ X i ω)]
  constructor
  · exact fun h i ↦ h _ (by omega) (by omega)
  · intro h j hj hn; obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'; exact h ⟨i, by omega⟩

private abbrev C (z : ℂ) (n : ℕ) := (-1 : ℂ) ^ n * Ring.choose z n
private abbrev u (n : ℕ) : ℝ := n.centralBinom / 4 ^ n
private lemma Cstep (z : ℂ) (n : ℕ) : (n + 1 : ℂ) * C z (n + 1) = ((n : ℂ) - z) * C z n := by
  have hh := Ring.choose_smul_choose z (Nat.le_succ n)
  simp only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_succ,
    show n + 1 - n = 1 by omega, Ring.choose_one_right] at hh
  simp only [C, pow_succ]; linear_combination - (-1 : ℂ) ^ n * hh
private lemma chalf (n : ℕ) : C (-(1 / 2)) n = (u n : ℂ) := by
  induction n with
  | zero => simp [C, u, Nat.centralBinom]
  | succ n ih =>
    have h := Cstep (-(1 / 2)) n; rw [ih] at h
    have hh : ((n : ℂ) + 1) * (n + 1).centralBinom = 2 * (2 * (n : ℂ) + 1) * n.centralBinom :=
      by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    simp only [u, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_ofNat] at h ⊢
    apply mul_left_cancel₀ (a := (n : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero n)
    rw [h, pow_succ]; field_simp; linear_combination - 2 * hh
private lemma cunit (n : ℕ) : C (-1) n = 1 := by
  rw [C, Ring.choose_neg']
  simp [Ring.multichoose_one, Units.smul_def, zsmul_eq_mul, ← mul_pow]
private lemma cconv (n : ℕ) : ∑ k ∈ range (n + 1), (u k : ℂ) * u (n - k) = 1 := by
  have h := Ring.add_choose_eq (R := ℂ) n (Commute.refl (-(1 / 2 : ℂ)))
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  calc _ = ∑ k ∈ range (n + 1), (-1 : ℂ) ^ n *
           (Ring.choose (-(1 / 2) : ℂ) k * Ring.choose (-(1 / 2) : ℂ) (n - k)) := by
         apply Finset.sum_congr rfl; intro k hk; rw [← chalf, ← chalf]
         have hle : k ≤ n := by simpa using mem_range.1 hk
         dsimp only [C]; have hp : (-1 : ℂ) ^ k * (-1) ^ (n - k) = (-1) ^ n := by
           rw [← pow_add, Nat.add_sub_of_le hle]
         rw [← hp]; ring
       _ = 1 := by
         rw [← Finset.mul_sum, ← h, show -(1 / 2 : ℂ) + -(1 / 2) = -1 by norm_num]; exact cunit n

include hl hi hm hs in
private lemma exact_q (n : ℕ) : q μ n = u n := by
  have h0 : q μ 0 = 1 := by
    unfold q; rw [show pos 0 = univ from Set.eq_univ_of_forall fun x j ↦ j.elim0]
    exact probReal_univ
  -- The two endpoint terms of the convolution determine the next coefficient.
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa [u, Nat.centralBinom] using h0
    | succ n =>
      have h₁ := convolution hl hi hs hm (n + 1)
      have h₂ : ∑ k ∈ range (n + 1 + 1), u k * u (n + 1 - k) = 1 := by exact_mod_cast cconv (n + 1)
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h₁ h₂
      have he : (∑ k ∈ range n, q μ (k + 1) * q μ (n + 1 - (k + 1))) =
          ∑ k ∈ range n, u (k + 1) * u (n + 1 - (k + 1)) := by
        apply Finset.sum_congr rfl; intro k hk; have := mem_range.1 hk
        rw [ih _ (by omega), ih _ (by omega)]
      simp only [he, Nat.sub_self, Nat.sub_zero, h0, one_mul, mul_one] at h₁
      simp only [Nat.sub_self, Nat.sub_zero, show u 0 = 1 by norm_num [u, Nat.centralBinom],
        one_mul, mul_one] at h₂
      linarith

private lemma gen (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n ↦ (u n : ℂ) * z ^ n) ((1 - z) ^ (-(1 / 2) : ℂ)) := by
  have hb : -z ∈ Metric.eball (0 : ℂ) 1 := by
    simpa [Metric.mem_eball, eDist_eq_eNorm_sub, ← ofReal_norm] using
      (ENNReal.ofReal_lt_one.2 hz : ENNReal.ofReal ‖z‖ < 1)
  have hh := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℂ))).hasSum_sub hb
  convert hh using 1
  · funext n; rw [← chalf]; simp only [sub_zero, binomialSeries,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, C]
    rw [show -z = (-1) * z by ring, mul_pow]; ring

private lemma first_gen (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((u n : ℂ) - u (n + 1)) * z ^ (n + 1)) (1 - Complex.sqrt (1 - z)) := by
  let w := (1 - z) ^ (-(1 / 2) : ℂ)
  have hh : HasSum (fun n ↦ (u n : ℂ) * z ^ n) w := gen z hz
  have htail : HasSum (fun n ↦ (u (n + 1) : ℂ) * z ^ (n + 1)) (w - 1) := by
    apply (hasSum_nat_add_iff (f := fun n ↦ (u n : ℂ) * z ^ n) 1).2
    simpa [u, Nat.centralBinom] using hh
  have hne : 1 - z ≠ 0 := sub_ne_zero.2 fun h ↦ by rw [← h] at hz; norm_num at hz
  have hpow : (1 - z) * w = Complex.sqrt (1 - z) := by
    change (1 - z) * (1 - z) ^ (-(1 / 2) : ℂ) = (1 - z) ^ (2⁻¹ : ℂ)
    nth_rw 1 [← Complex.cpow_one (1 - z)]; rw [← Complex.cpow_add _ _ hne]; congr 1; norm_num
  have hh' := (hh.mul_right z).sub htail
  rw [show w * z - (w - 1) = 1 - Complex.sqrt (1 - z) by rw [← hpow]; ring] at hh'
  apply hh'.congr_fun; intro n; rw [pow_succ]; ring

private lemma u_diff (n : ℕ) : u n - u (n + 1) = u (n + 1) / (2 * (n : ℝ) + 1) := by
  have hh : ((n : ℝ) + 1) * (n + 1).centralBinom = 2 * (2 * (n : ℝ) + 1) * n.centralBinom :=
    by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  dsimp [u]; rw [pow_succ]; field_simp; linear_combination - 2 * hh

include hm in
private lemma first_mass (n : ℕ) : P.real {ω | τ X ω = (↑(n + 1) : WithTop ℕ)} =
    P.real (surv X n) - P.real (surv X (n + 1)) := by
  have he : {ω | τ X ω = (↑(n + 1) : WithTop ℕ)} = surv X n \ surv X (n + 1) := by
    rw [← survive, ← survive]; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
    induction τ X ω using WithTop.recTopCoe with
    | top =>
      exact iff_of_false WithTop.top_ne_coe (fun h ↦ WithTop.top_ne_coe (le_antisymm h.2 le_top))
    | coe j =>
      change WithTop.some j = WithTop.some (n + 1) ↔
        WithTop.some n < WithTop.some j ∧ WithTop.some j ≤ WithTop.some (n + 1)
      simp only [WithTop.coe_eq_coe, WithTop.coe_lt_coe, WithTop.coe_le_coe]; omega
  rw [he]; have hsub : surv X (n + 1) ⊆ surv X n := fun ω hh j hj hjn ↦ hh j hj (by omega)
  have hn : NullMeasurableSet (surv X (n + 1)) P := by
    unfold surv; simp only [Set.ofPred_forall]; apply NullMeasurableSet.iInter; intro j
    apply NullMeasurableSet.iInter; intro _; apply NullMeasurableSet.iInter; intro _
    exact nullMeasurableSet_lt aemeasurable_const (Finset.aemeasurable_fun_sum _ fun _ _ ↦ hm _)
  rw [measureReal_def, measure_sdiff hsub hn (measure_ne_top _ _), ENNReal.toReal_sub_of_le
    (measure_mono hsub) (measure_ne_top _ _)]
  rfl

include hi hl hs in
omit [NullSingletonClass μ] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
private lemma symm_sum (n : ℕ) : IdentDistrib (S X n) (fun ω ↦ -S X n ω) P P := by
  let V (i : ℕ) (ω : Ω) := -X i ω
  have hv : iIndepFun V P := hi.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hneg : HasLaw Neg.neg μ μ := ⟨measurable_neg.aemeasurable, hs⟩
  have h₁ := (hi.precomp Fin.val_injective).hasLaw_pi (fun j : Fin n ↦ hl j.val)
  have h₂ := (hv.precomp Fin.val_injective).hasLaw_pi (fun j : Fin n ↦ hneg.comp (hl j.val))
  have hm' : Measurable (fun x : Fin n → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
  have h := (h₁.identDistrib h₂).comp hm'
  convert h using 1
  · funext ω; exact (Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) n).symm
  · funext ω; change - (∑ i ∈ range n, X i ω) = ∑ i : Fin n, -X i.val ω
    rw [Finset.sum_neg_distrib, Fin.sum_univ_eq_sum_range (fun j ↦ X j ω)]

include hi hl hs hm in
private lemma marginal (n : ℕ) (hn : 0 < n) :
    (∀ a, P {ω | S X n ω = a} = 0) ∧ IdentDistrib (S X n) (fun ω ↦ -S X n ω) P P ∧
      P.real {ω | 0 < S X n ω} = 1 / 2 := by
  have hat (a : ℝ) : P {ω | S X n ω = a} = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa only [S, randomWalkPartialSum, range_zero, sum_empty, sub_zero] using
      block_null hl hi hm 0 j (Nat.zero_le _) a
  have hsym := symm_sum hl hi hs n
  refine ⟨hat, hsym, ?_⟩
  have h₁ := congrArg ENNReal.toReal (hsym.measure_mem_eq (s := Ioi 0) measurableSet_Ioi)
  change P.real {ω | 0 < S X n ω} = P.real {ω | 0 < -S X n ω} at h₁
  have hne : ∀ᵐ ω ∂P, S X n ω ≠ 0 := by rw [ae_iff]; simpa using hat 0
  have he : {ω | 0 < -S X n ω} =ᵐ[P] {ω | 0 < S X n ω}ᶜ := by
    filter_upwards [hne] with ω hω; change 0 < -_ ↔ ¬0 < _; grind
  have hn : NullMeasurableSet {ω | 0 < S X n ω} P :=
    nullMeasurableSet_lt aemeasurable_const (Finset.aemeasurable_fun_sum _ fun _ _ ↦ hm _)
  rw [measureReal_congr he, measureReal_compl₀ hn, probReal_univ] at h₁; linarith

/-- **Sparre Andersen's universal survival theorem.** For a walk started at zero with i.i.d.
symmetric atomless real steps, each positive-time partial sum is atomless and symmetric and
is positive with probability $1/2$. Write $q_n=4^{-n}\binom{2n}{n}$ and let $\tau$ be the
first positive time at which the partial sum is nonpositive. Then $\Pr(\tau>n)=q_n$ for
$n\ge0$ and
$\Pr(\tau=m)=q_m/(2m-1)$ for $m\ge1$. On the complex unit disk the two generating functions
are $(1-z)^{-1/2}$ and $1-\sqrt{1-z}$, respectively, with the principal square root.

Sources:
- E. Sparre Andersen, *On the fluctuations of sums of random variables II* (1954),
  [Theorem 1, (3.6)–(3.7), pp. 197–198](https://journals.msp.org/mscand/article/download/2916/2915#page=3), for the survival generating
  function on $|s|<1$, and
  [Theorem 2, (4.1), its proof, (4.10), and Remark, pp. 200–201](https://journals.msp.org/mscand/article/download/2916/2915#page=6),
  for the survival coefficient (the case in which all partial sums are positive) and, with
  $a=1/2$ from the Remark, for $\sum_n\Pr(\tau>n)s^n=(1-s)^{-1/2}$ on $|s|<1$ and the
  first-passage differences in binomial form. The Remark covers continuous symmetric
  distribution functions, without a density assumption.
- S. N. Majumdar, *Universal first-passage properties of discrete-time random walks and Lévy
  flights on a line*, [§III.B, (35)–(36), p. 8](https://arxiv.org/pdf/0912.2586#page=8),
  [(39)–(42) and the following paragraph, p. 9](https://arxiv.org/pdf/0912.2586#page=9)
  and [§V, (66)–(68), p. 14](https://arxiv.org/pdf/0912.2586#page=14), for continuous symmetric
  jump densities; (67)–(68) give the first-passage series $1-\sqrt{1-s}$. The atomless result
  is proved here beyond Majumdar's continuous-density presentation. Writing the first-passage
  mass as $q_m/(2m-1)$, and stating both series for complex $z$ with the principal square
  root, are derived here. -/
public theorem _root_.ProbabilityTheory.sparre_andersen_survival
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X P)
    (μ : Measure ℝ) [NullSingletonClass μ]
    (hl : ∀ i, HasLaw (X i) μ P) (hs : μ.map Neg.neg = μ) :
    let T := randomWalkPartialSum X
    let t := hittingAfter T (Iic 0) 1
    let b (n : ℕ) : ℝ := n.centralBinom / 4 ^ n
    (∀ n > 0, (∀ a, P {ω | T n ω = a} = 0) ∧ IdentDistrib (T n) (fun ω ↦ -T n ω) P P ∧
      P.real {ω | 0 < T n ω} = 1 / 2) ∧
    (∀ n : ℕ, P.real {ω | (n : WithTop ℕ) < t ω} = b n) ∧
    (∀ n : ℕ, P.real {ω | t ω = (↑(n + 1) : WithTop ℕ)} = b (n + 1) / (2 * (n : ℝ) + 1)) ∧
    ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun n : ℕ ↦ (P.real {ω | (n : WithTop ℕ) < t ω} : ℂ) * z ^ n)
        (1 / Complex.sqrt (1 - z)) ∧
      HasSum (fun n : ℕ ↦ (P.real {ω | t ω = (↑(n + 1) : WithTop ℕ)} : ℂ) * z ^ (n + 1))
        (1 - Complex.sqrt (1 - z)) := by
  let _ : IsProbabilityMeasure μ := (hl 0).isProbabilityMeasure_iff.mp inferInstance
  have hm := fun i ↦ (hl i).aemeasurable
  intro T t b
  have hq (n) : P.real (surv X n) = u n := (surv_prob hl hi n).trans (exact_q hl hi hs hm n)
  have htail (n : ℕ) : P.real {ω | (n : WithTop ℕ) < t ω} = u n := by rw [survive, hq]
  have hh (n : ℕ) : P.real {ω | t ω = (↑(n + 1) : WithTop ℕ)} = u n - u (n + 1) := by
    rw [first_mass hm, hq, hq]
  refine ⟨marginal hl hi hs hm, htail, fun n ↦ (hh n).trans (u_diff n), ?_⟩
  intro z hz; simp_rw [htail, hh, Complex.ofReal_sub]
  exact ⟨by simpa only [Complex.cpow_neg, Complex.sqrt, one_div] using gen z hz, first_gen z hz⟩

/-- **Location of the unique maximum of a symmetric atomless random walk.** For i.i.d. real
steps of an atomless symmetric law, almost surely all partial sums are distinct, including zero.
At horizon $n$ the probability
that step $k$ is the unique maximizer is $q_k q_{n-k}$ for every $0\le k\le n$, where
$q_j=4^{-j}\binom{2j}{j}$.

Sources:
- E. Sparre Andersen, *On the fluctuations of sums of random variables II* (1954),
  [Theorem 2, (4.1) and Remark, pp. 200–201](https://journals.msp.org/mscand/article/download/2916/2915#page=6),
  for the first time of the maximum when the common distribution function is continuous and
  symmetric. In this setting there are almost surely no ties.
- S. N. Majumdar, *Universal first-passage properties of discrete-time random walks and Lévy
  flights on a line*, [§IV.B, (64), p. 13](https://arxiv.org/pdf/0912.2586#page=13), for
  continuous symmetric jump densities. The atomless result is proved here beyond Majumdar's
  continuous-density presentation. -/
public theorem _root_.ProbabilityTheory.sparre_andersen_unique_maximum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X P)
    (μ : Measure ℝ) [NullSingletonClass μ]
    (hl : ∀ i, HasLaw (X i) μ P) (hs : μ.map Neg.neg = μ) :
    let T := randomWalkPartialSum X
    (∀ᵐ ω ∂P, Function.Injective (fun j ↦ T j ω)) ∧ ∀ n k : ℕ, k ≤ n →
      P.real {ω | ∀ j ≤ n, j ≠ k → T j ω < T k ω} =
        (k.centralBinom / 4 ^ k : ℝ) * ((n - k).centralBinom / 4 ^ (n - k)) := by
  let _ : IsProbabilityMeasure μ := (hl 0).isProbabilityMeasure_iff.mp inferInstance
  have hm := fun i ↦ (hl i).aemeasurable
  intro T; refine ⟨distinct hl hi hm, ?_⟩; intro n k hkn
  have hh := factor hl hi hs k (n - k)
  rw [Nat.add_sub_of_le hkn, exact_q hl hi hs hm, exact_q hl hi hs hm] at hh; exact hh

end ProbabilityTheory.SparreAndersen
