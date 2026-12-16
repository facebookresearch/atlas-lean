/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB.RegretBound

/-!
# Best-arm identification by Successive Rejects

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3 and
Theorem 2 (p. 5).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Cslib.MachineLearning.Bandit.SuccessiveRejects

variable {K : ℕ}

/-- **Harmonic normalizer for Successive Rejects.** For $K\ge2$ the phase normalizer is
$h_K=1/2+\sum_{r=2}^K1/r$, with the sum indexed in descending order of the survivor count.
For $K=0,1$ the sum is empty.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3. -/
noncomputable def normalizer (K : ℕ) : ℝ :=
  1 / 2 + ∑ t ∈ range (K - 1), 1 / ((K - t : ℕ) : ℝ)

private theorem normalizer_pos (K : ℕ) : 0 < normalizer K := by
  unfold normalizer
  positivity

/-- **Cumulative sample size in a phase.** With budget $n$ and $K$ arms, each surviving arm has
zero observations initially, and at the end of phase $s=1,\ldots,K-1$ it has
$\lceil (n-K)/(h_K(K+1-s))\rceil$ observations. The numerator is truncated at zero when $n<K$;
a zero denominator gives zero.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3. -/
noncomputable def phaseSize (K n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => ⌈((n - K : ℕ) : ℝ) / normalizer K / ((K - t : ℕ) : ℝ)⌉₊

private theorem phaseSize_mono {n t : ℕ} (ht : t < K) :
    phaseSize K n t ≤ phaseSize K n (t + 1) := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t =>
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (normalizer_pos _).le)
      (by exact_mod_cast (show 0 < K - (t+1) by omega))
      (by exact_mod_cast (show K - (t+1) ≤ K - t by omega))

/-- **Least-index selection.** Given a finite set of numbered arms, select its least element, or
arm zero if the set is empty. This is a deterministic convention; it does not read reward values.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3.
The source does not specify this selector and randomizes ties during rejection. -/
def pick [NeZero K] (S : Finset (Fin K)) : Fin K :=
  if h : S.Nonempty then S.min' h else 0

private lemma pick_mem [NeZero K] {S : Finset (Fin K)} (h : S.Nonempty) : pick S ∈ S := by
  simpa only [pick, dite_eq_left h] using S.min'_mem h

/-- **Arms attaining a minimum.** For a finite set of arms with real scores, return precisely
those arms in the set whose score does not exceed any other member's score. All ties are retained.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3,
step 2 (arms tied for the smallest empirical mean). -/
noncomputable def minima (S : Finset (Fin K)) (f : Fin K → ℝ) : Finset (Fin K) :=
  S.filter fun i ↦ ∀ j ∈ S, f i ≤ f j

private theorem minima_nonempty {S : Finset (Fin K)} (hS : S.Nonempty) (f : Fin K → ℝ) :
    (minima S f).Nonempty := by
  obtain ⟨i, hi, hf⟩ := S.exists_min_image f hS
  exact ⟨i, mem_filter.mpr ⟨hi, hf⟩⟩

/-- **Arm dismissed from a phase.** In a nonempty finite active set, select the least-index arm
among the minimizers of the supplied scores. Return arm zero for an empty set.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3,
step 2. The source chooses randomly among tied minimizers. -/
noncomputable def reject [NeZero K] (S : Finset (Fin K)) (f : Fin K → ℝ) : Fin K :=
  pick (minima S f)

private theorem reject_spec [NeZero K] {S : Finset (Fin K)} (hS : S.Nonempty) (f : Fin K → ℝ) :
    reject S f ∈ S ∧ ∀ j ∈ S, f (reject S f) ≤ f j :=
  mem_filter.mp (pick_mem (minima_nonempty hS f))

/-- **Cumulative empirical score.** Given each arm's reward sequence, score an arm by the mean
of its first $s$ observations; the score is zero for $s=0$. Earlier phases' observations count.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3,
step 2 (empirical mean at the cumulative phase quota). -/
noncomputable abbrev score (X : ℕ → Fin K → ℝ) (s : ℕ) (i : Fin K) :=
  UCB.empMean (fun u ↦ X u i) s

/-- **Successive Rejects survivor set.** Begin with all $K\ge1$ arms. At each of the first
$K-1$ phases, sample each survivor up to the phase's cumulative quota and discard one whose
empirical mean is smallest. Ties are resolved by discarding the least-index minimizer.
The definition continues to erase an arm whenever the set is nonempty past the final phase.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3.
The source chooses randomly among tied minima. -/
noncomputable def survivors [NeZero K] (n : ℕ) (X : ℕ → Fin K → ℝ) : ℕ → Finset (Fin K)
  | 0 => univ
  | t + 1 => let S := survivors n X t; S.erase (reject S (score X (phaseSize K n (t+1))))

private theorem card_survivors [NeZero K] (n : ℕ) (X : ℕ → Fin K → ℝ) (t : ℕ) (ht : t ≤ K) :
    (survivors n X t).card = K - t := by
  induction t with
  | zero => simp [survivors]
  | succ t ih =>
    have hc := ih (by omega)
    have hS : (survivors n X t).Nonempty := card_pos.mp (by omega)
    rw [survivors, card_erase_of_mem (reject_spec hS _).1, hc]
    omega

/-- **Recommendation of Successive Rejects.** Given $K\ge1$ arms, a budget $n$, and reward
stacks, recommend the survivor after $K-1$ successive dismissals with least-index tie breaking.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3. -/
noncomputable def recommendation [NeZero K] (n : ℕ) (X : ℕ → Fin K → ℝ) : Fin K :=
  pick (survivors n X (K-1))

private theorem final_singleton [NeZero K] (n : ℕ) (X : ℕ → Fin K → ℝ) :
    survivors n X (K-1) = {recommendation n X} := by
  have hK := NeZero.pos K
  have hc : (survivors n X (K-1)).card = 1 := by rw [card_survivors n X _ (by omega)]; omega
  obtain ⟨i, hi⟩ := card_eq_one.mp hc
  simp [recommendation, hi, pick]

/-- **Traffic used by successive rejection.** At each phase, each survivor receives the increase in
its cumulative quota since the previous phase. The total over the first $t$ phases starts at zero.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3. -/
noncomputable def pulls [NeZero K] (n : ℕ) (X : ℕ → Fin K → ℝ) : ℕ → ℕ
  | 0 => 0
  | t+1 => pulls n X t + (survivors n X t).card * (phaseSize K n (t+1) - phaseSize K n t)

private lemma pulls_eq [NeZero K] (n : ℕ) (X : ℕ → Fin K → ℝ) (t : ℕ) (ht : t ≤ K) :
    pulls n X t = (∑ u ∈ range t, phaseSize K n (u+1)) + (K-t) * phaseSize K n t := by
  induction t with
  | zero => simp [pulls, phaseSize]
  | succ t ih =>
    rw [pulls, ih (by omega), card_survivors n X t (by omega), sum_range_succ]
    have hstep := phaseSize_mono (n := n) (t := t) (by omega : t < K)
    have hsum := Nat.sub_add_cancel hstep
    have hcount : K-t = (K-(t+1))+1 := by omega
    rw [hcount, Nat.add_mul, Nat.add_mul]
    simp only [one_mul]
    nlinarith [congrArg (fun m ↦ (K-(t+1)) * m) hsum]

/-- **Traffic budget of Successive Rejects.** For $2\le K\le n$ arms and pulls, the total
number of additional observations requested across the $K-1$ phases, summing the quota increments
for every surviving arm, is at most $n$ for every reward realization, including ties.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), §4, budget
calculation preceding Theorem 2. -/
theorem pulls_le [NeZero K] (hK : 2 ≤ K) {n : ℕ} (hn : K ≤ n) (X : ℕ → Fin K → ℝ) :
    pulls n X (K-1) ≤ n := by
  let b : ℝ := ((n-K : ℕ) : ℝ) / normalizer K
  have hb : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) (normalizer_pos K).le
  have hbK : b * normalizer K = (n : ℝ) - K := by
    dsimp [b]; rw [div_mul_cancel₀ _ (normalizer_pos K).ne', Nat.cast_sub hn]
  have bounds (t : ℕ) : (phaseSize K n (t+1) : ℝ) ≤ b * (1 / ((K-t : ℕ) : ℝ)) + 1 := by
    simpa [phaseSize, b, div_eq_mul_inv] using
      (Nat.ceil_lt_add_one (div_nonneg hb (Nat.cast_nonneg (K-t)))).le
  have hsum := sum_le_sum (s := range (K-1)) (fun t _ ↦ bounds t)
  rw [sum_add_distrib, ← mul_sum] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
  have hlast : (phaseSize K n (K-1) : ℝ) ≤ b * (1/2) + 1 := by
    have ht : K-2+1 = K-1 := by omega
    simpa only [ht, show K-(K-2) = 2 by omega, Nat.cast_ofNat] using bounds (K-2)
  rw [pulls_eq n X _ (by omega), show K-(K-1) = 1 by omega, one_mul]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast [show 1 ≤ K by omega] at *
  unfold normalizer at hbK
  linarith [show b * (1 / 2 + ∑ t ∈ range (K-1), 1 / ((K-t : ℕ) : ℝ)) =
    b * (1/2) + b * (∑ t ∈ range (K-1), 1 / ((K-t : ℕ) : ℝ)) by ring]

private theorem measurable_survivors [NeZero K] (n t : ℕ) :
    Measurable (fun X : ℕ → Fin K → ℝ ↦ survivors n X t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    let S := fun X : ℕ → Fin K → ℝ ↦ survivors n X t
    let f := fun X : ℕ → Fin K → ℝ ↦ score X (phaseSize K n (t+1))
    have hm (i : Fin K) : Measurable fun X ↦ f X i := UCB.measurable_empMean_entry _ _
    have hs (i : Fin K) : Measurable fun X ↦ i ∈ S X := measurable_finset_iff.mp ih i
    have hmin : Measurable fun X ↦ minima (S X) (f X) := by
      refine measurable_finset_iff.mpr fun i ↦ ?_
      simp only [minima, mem_filter]
      exact (hs i).and (Measurable.forall fun j ↦ (hs j).imp
        (measurableSet_setOfPred.mp (measurableSet_le (hm i) (hm j))))
    have hr : Measurable fun X ↦ reject (S X) (f X) := (measurable_of_finite pick).comp hmin
    exact (measurable_of_finite (fun p : Finset (Fin K) × Fin K ↦ p.1.erase p.2)).comp
      (ih.prodMk hr)

private theorem measurable_recommendation [NeZero K] (n : ℕ) :
    Measurable (recommendation (K := K) n) :=
  (measurable_of_finite pick).comp (measurable_survivors n (K-1))

/-- **Rank-weighted gap complexity.** For $K\ge1$, enumerate the arms as $a_1,\ldots,a_K$ and
let $d_j=\mu_{a_1}-\mu_{a_j}$. This is the maximum of $j/d_j^2$ over $1\le j\le K$, with a
zero denominator contributing zero. The first entry therefore contributes zero, irrespective of
the enumeration. The enumeration is a parameter of the analysis, not a tie rule or a policy input.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), §2, ranked gaps
and the definition of $H_2$. For decreasing means and a unique best arm the source uses
$\Delta_{(1)}=\Delta_{(2)}$, the smallest positive gap. Here the ordinary best arm gap is zero;
for $K\ge2$ the two conventions give the same maximum. -/
noncomputable def gapComplexity [NeZero K] (ν : StochasticBandit K)
    (order : Equiv.Perm (Fin K)) : ℝ :=
  univ.sup' univ_nonempty fun i : Fin K ↦ (i.val + 1 : ℝ) / (ν.mean (order 0) - ν.mean (order i))^2

/-- **Best-arm gap convention in ranked complexity.** Enumerate $K\ge2$ arms as $a_1,\ldots,a_K$.
In the maximum of $j/(\mu_{a_1}-\mu_{a_j})^2$, replacing the zero gap of the first arm by the
gap of the second arm leaves the maximum unchanged. A zero denominator is evaluated as zero.
For decreasing means and a unique best arm the second arm's gap is the smallest positive gap.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), §2, the ranked gaps
and the display defining $H_2$. The source uses the smallest positive gap for the best arm;
the equality with the zero-gap convention is not stated there. -/
theorem gapComplexity_eq_source [NeZero K] (hK : 2 ≤ K) (ν : StochasticBandit K)
    (order : Equiv.Perm (Fin K)) : gapComplexity ν order = univ.sup' univ_nonempty
      (fun i : Fin K ↦ (i.val + 1 : ℝ) /
        (ν.mean (order 0) - ν.mean (order (if i = 0 then 1 else i))) ^ 2) := by
  let f (i : Fin K) := (i.val + 1 : ℝ) / (ν.mean (order 0) - ν.mean (order i)) ^ 2
  let g (i : Fin K) := (i.val + 1 : ℝ) /
    (ν.mean (order 0) - ν.mean (order (if i = 0 then 1 else i))) ^ 2
  have h1 : (1 : Fin K).val = 1 := by change 1 % K = 1; exact Nat.mod_eq_of_lt (by omega)
  change univ.sup' univ_nonempty f = univ.sup' univ_nonempty g
  apply le_antisymm <;> apply sup'_le <;> intro i _
  · apply le_trans _ (le_sup' g (mem_univ i))
    by_cases h : i = 0
    · subst i
      have hzero : f 0 = 0 := by simp [f]
      rw [hzero]
      exact div_nonneg (by positivity) (sq_nonneg _)
    · simp [f, g, h]
  · by_cases h : i = 0
    · subst i
      apply le_trans _ (le_sup' f (mem_univ (1 : Fin K)))
      simp only [g, f, ite_true, Fin.val_zero, Nat.cast_zero, zero_add, h1, Nat.cast_one]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    · have he : g i = f i := by simp only [g, f, ite_eq_right h]
      rw [he]; exact le_sup' f (mem_univ i)

private def fromWorst (K : ℕ) [NeZero K] (d : ℕ) : Fin K :=
  ⟨K-1-d, by have := NeZero.pos K; omega⟩

private lemma high_survivor [NeZero K] (order : Equiv.Perm (Fin K)) (n : ℕ)
    (X : ℕ → Fin K → ℝ) {t : ℕ} (ht : t < K - 1) :
    ∃ d < t + 1, order (fromWorst K d) ∈ survivors n X t := by
  let S := survivors n X t
  have hc : S.card = K - t := card_survivors n X t (by omega)
  have hx : ∃ i ∈ S, K - t - 1 ≤ (order.symm i).val := by
    by_contra! h
    have hle : S.card ≤ (range (K - t - 1)).card :=
      card_le_card_of_injOn (fun i ↦ (order.symm i).val) (fun i hi ↦ mem_range.mpr (h i hi))
        (fun _ _ _ _ e ↦ order.symm.injective (Fin.ext e))
    simp only [card_range] at hle
    omega
  obtain ⟨i, hi, hi'⟩ := hx
  let j := order.symm i
  have hj : j.val < K := j.isLt
  refine ⟨K - 1 - j.val, by dsimp [j] at *; omega, ?_⟩
  have he : fromWorst K (K - 1 - j.val) = j := Fin.ext (by
    change K - 1 - (K - 1 - j.val) = j.val; omega)
  simpa only [he, j, Equiv.apply_symm_apply] using hi

private def upset [NeZero K] (order : Equiv.Perm (Fin K)) (n t d : ℕ) : Set (ℕ → Fin K → ℝ) :=
  {X | score X (phaseSize K n (t+1)) (order 0) ≤
    score X (phaseSize K n (t+1)) (order (fromWorst K d))}

private theorem wrong_subset [NeZero K] (order : Equiv.Perm (Fin K)) (n : ℕ) :
    {X | recommendation (K := K) n X ≠ order 0} ⊆
      ⋃ t ∈ range (K-1), ⋃ d ∈ range (t+1), upset order n t d := by
  intro X hX
  by_contra hn
  have keep (t : ℕ) (ht : t ≤ K-1) : order 0 ∈ survivors n X t := by
    induction t with
    | zero => simp [survivors]
    | succ t ih =>
      have hi := ih (by omega)
      refine mem_erase.mpr ⟨?_, hi⟩
      intro he
      obtain ⟨d, hd, hw⟩ := high_survivor order n X (by omega : t < K-1)
      have hscore := (reject_spec ⟨order 0, hi⟩ (score X (phaseSize K n (t+1)))).2 _ hw
      rw [← he] at hscore
      exact hn (Set.mem_iUnion₂.mpr ⟨t, mem_range.mpr (by omega),
        Set.mem_iUnion₂.mpr ⟨d, mem_range.mpr hd, hscore⟩⟩)
  have h := keep (K-1) le_rfl
  rw [final_singleton] at h
  exact hX (mem_singleton.mp h).symm

private theorem score_upset {ν : StochasticBandit K}
    (hν : ∀ i, ∀ᵐ r ∂ν.law i, r ∈ Set.Icc 0 1) {a i : Fin K} (hi : i ≠ a)
    (hgap : 0 ≤ ν.mean a - ν.mean i) {s : ℕ} (hs : 0 < s) :
    (UCB.stackLaw ν).real {X | score X s a ≤ score X s i} ≤
      Real.exp (-(s : ℝ) * (ν.mean a - ν.mean i)^2) := by
  let D := ν.mean a - ν.mean i
  let Z := fun (m : ℕ) (X : ℕ → Fin K → ℝ) ↦ (X m i - ν.mean i) - (X m a - ν.mean a)
  have hg (j : Fin K) : HasSubgaussianMGF (fun r ↦ r - ν.mean j) (1/4) (ν.law j) := by
    have H := hasSubgaussianMGF_of_mem_Icc (μ := ν.law j) (X := id) (a := 0) (b := 1)
      measurable_id.aemeasurable (hν j)
    convert H using 1 <;> norm_num [StochasticBandit.mean]
  have hsub (m : ℕ) : HasSubgaussianMGF (Z m) (1/2) (UCB.stackLaw ν) := by
    have hind := (iIndepFun_stack ν).indepFun (show (m,i) ≠ (m,a) by simp [hi])
    have H := (UCB.hasSubgaussianMGF_entry_sub hg m i).sub_of_indepFun
      (UCB.hasSubgaussianMGF_entry_sub hg m a) (hind.comp (measurable_id.sub_const _)
        (measurable_id.sub_const _))
    convert H using 1; norm_num
  have hind : iIndepFun Z (UCB.stackLaw ν) := iIndepFun_infinitePi
    (X := fun (_ : ℕ) (v : Fin K → ℝ) ↦ (v i - ν.mean i) - (v a - ν.mean a)) (by fun_prop)
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have H := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind
    (n := s) (fun m _ ↦ hsub m) (ε := (s : ℝ)*D) (mul_nonneg hsr.le hgap)
  refine (measureReal_mono (s₂ := {X | (s : ℝ)*D ≤ ∑ m ∈ range s, Z m X}) ?_).trans
    (H.trans_eq ?_)
  · intro X hX
    change (∑ m ∈ range s, X m a) / (s : ℝ) ≤ (∑ m ∈ range s, X m i) / s at hX
    have h := (div_le_div_iff_of_pos_right hsr).mp hX
    change (s : ℝ)*D ≤ ∑ m ∈ range s, ((X m i - ν.mean i) - (X m a - ν.mean a))
    rw [sum_sub_distrib, UCB.sum_range_sub, UCB.sum_range_sub]
    dsimp [D]; linarith
  · congr 1
    change -((s : ℝ)*D)^2 / (2 * s * ((1/2 : ℝ≥0) : ℝ)) = -(s : ℝ)*D^2
    push_cast; field_simp

private lemma triangular (l : ℕ) : (∑ t ∈ range l, ((t+1 : ℕ) : ℝ)) = (l : ℝ)*(l+1)/2 := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **Error probability of Successive Rejects.** Let $n\ge K\ge2$, with independent arm reward
stacks supported on $[0,1]$. Let $a_0,\ldots,a_{K-1}$ enumerate the arms with their unique best
arm first. Write $J$ for the final survivor, $H=\max_{i>0}(i+1)/(\mu_{a_0}-\mu_{a_i})^2$ and
$h_K=1/2+\sum_{j=2}^K1/j$. Then

$$\Pr(J\ne a_0)\le\tfrac{K(K-1)}{2}\exp\!\left(-\tfrac{n-K}{h_K H}\right).$$

The bound concerns the final recommendation under the independent reward-stack law, not the
cumulative regret of sampling. For an enumeration by decreasing mean, $H$ is the source's $H_2$;
here the first arm contributes zero instead of the source's redundant smallest-gap term.

Source: J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed
Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), p. 5, Theorem 2
and its proof. The source uses decreasing means and random tie breaking; this version also allows
other best-first enumerations and uses least-index dismissal at equal empirical means. -/
theorem measureReal_error_le [NeZero K] (hK : 2 ≤ K) {n : ℕ} (hn : K ≤ n)
    {ν : StochasticBandit K} (hν : ∀ i, ∀ᵐ r ∂ν.law i, r ∈ Set.Icc 0 1)
    (order : Equiv.Perm (Fin K)) (hbest : ∀ i ≠ order 0, ν.mean i < ν.mean (order 0)) :
    (UCB.stackLaw ν).real {X | recommendation n X ≠ order 0} ≤
      (K : ℝ)*(K-1)/2 * Real.exp (-((n : ℝ)-K) / (normalizer K * gapComplexity ν order)) := by
  classical
  rcases eq_or_lt_of_le hn with e | hn
  · subst n
    simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    apply (show (UCB.stackLaw ν).real {X | recommendation K X ≠ order 0} ≤ 1 by simp).trans
    have hk : (2 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show (0 : ℝ) ≤ K + 1 by positivity)]
  let b := ((n : ℝ)-K) / normalizer K
  let H := gapComplexity ν order
  let E := Real.exp (-((n : ℝ)-K) / (normalizer K * H))
  have hb : 0 < b := div_pos (sub_pos.mpr (by exact_mod_cast hn)) (normalizer_pos K)
  have heach (t : ℕ) (ht : t ∈ range (K-1)) (d : ℕ) (hd : d ∈ range (t+1)) :
      (UCB.stackLaw ν).real (upset order n t d) ≤ E := by
    have ht' := mem_range.mp ht
    have hd' := mem_range.mp hd
    let i := fromWorst K d
    have hi : i ≠ 0 := by
      intro hz
      have := congrArg Fin.val hz
      change K-1-d = 0 at this; omega
    let D := ν.mean (order 0) - ν.mean (order i)
    have hD : 0 < D := sub_pos.mpr (hbest (order i) (order.injective.ne hi))
    have hR : (0:ℝ) < ((K-t : ℕ):ℝ) := by exact_mod_cast (show 0 < K-t by omega)
    have hRank : ((K-t : ℕ):ℝ) ≤ (i.val : ℝ)+1 := by
      exact_mod_cast (show K-t ≤ (K-1-d)+1 by omega)
    have hcomp : ((i.val:ℝ)+1) / D^2 ≤ H :=
      le_sup' (fun j : Fin K ↦ (j.val + 1 : ℝ) / (ν.mean (order 0) - ν.mean (order j))^2)
        (mem_univ i)
    have hH : 0 < H := (div_pos (by positivity) (sq_pos_of_pos hD)).trans_le hcomp
    have hden := (div_le_iff₀ (sq_pos_of_pos hD)).mp hcomp
    let s := phaseSize K n (t+1)
    have hs : b / ((K-t : ℕ):ℝ) ≤ (s:ℝ) := by
      dsimp [b, s, phaseSize]; rw [← Nat.cast_sub hn.le]; exact Nat.le_ceil _
    have hsp : 0 < s := by exact_mod_cast (div_pos hb hR).trans_le hs
    refine (score_upset hν (order.injective.ne hi) hD.le hsp).trans (Real.exp_le_exp.mpr ?_)
    change -(s:ℝ)*D^2 ≤ -((n:ℝ)-K) / (normalizer K * H)
    rw [neg_mul, neg_div, neg_le_neg_iff, ← div_div, div_le_iff₀ hH]
    have hmul := mul_le_mul_of_nonneg_left (hRank.trans hden) (Nat.cast_nonneg s : (0:ℝ) ≤ s)
    have hlower := (div_le_iff₀ hR).mp hs
    dsimp [b] at hlower
    nlinarith
  refine (measureReal_mono (μ := UCB.stackLaw ν) (wrong_subset order n)
    (measure_ne_top _ _)).trans ?_
  calc
    _ ≤ ∑ t ∈ range (K-1), (UCB.stackLaw ν).real (⋃ d ∈ range (t+1), upset order n t d) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ range (K-1), ∑ _d ∈ range (t+1), E := by
      refine sum_le_sum fun t ht ↦ (measureReal_biUnion_finset_le _ _).trans ?_
      exact sum_le_sum (heach t ht)
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, ← sum_mul, triangular,
        Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring

end Cslib.MachineLearning.Bandit.SuccessiveRejects
