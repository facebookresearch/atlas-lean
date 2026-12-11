/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RecordTimes
import all MathlibExt.Probability.RecordTimes
public import MathlibExt.Analysis.SpecialFunctions.DickmanDeBruijn
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import all MathlibExt.Analysis.SpecialFunctions.DickmanDeBruijnExistsUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Durations of strict upper records in an independent sample

Rényi’s record-to-cycle bijection gives the distributional link with permutation cycles.
The finite Dickman bounds are Ford’s cycle bounds in this model; the longest-cycle limit
is due to Goncharov. The proof here works directly with the record indicators.

The last record is still in progress: its duration ends at the observation horizon.
We store durations newest first. Removing the newest one of length $a$ leaves the age
partition at horizon $n-a$. Its joint probability with any event on those earlier ages
is the probability of that event at horizon $n-a$, divided by $n$.
-/

noncomputable section
open MeasureTheory MeasurableSpace Filter Finset Topology
namespace ProbabilityTheory

/-- **Ages of the strict upper records, newest first.**
For the first $n$ real observations, list how many observations each successive record holds
its position, in reverse chronological order. A new strict upper record starts at age one;
a tie does not start a record. The last duration includes the final observation, and the list
at horizon zero is empty.

Sources:
- A. Rényi, *Théorie des éléments saillants d’une suite d’observations* (1962),
  [§4, p. 11](https://www.numdam.org/item/ASCFM_1962__8_2_7_0.pdf#page=6), cuts a uniform rank permutation at successive
  records; the last block ends at the observation horizon.
- C. Godrèche, S. N. Majumdar and G. Schehr, *Record statistics of a strongly correlated time
  series*, [Fig. 1, p. 5 and §2.2, (14), p. 7](https://arxiv.org/pdf/1702.00586v1#page=7),
  use chronological order. The list here has the current age first. -/
@[expose] public def upperRecordAges {Ω : Type*} (X : ℕ → Ω → ℝ) : ℕ → Ω → List ℕ
  | 0, _ => []
  | n + 1, ω => by
    classical
    exact if ω ∈ upperRecord X n then 1 :: upperRecordAges X n ω
      else (upperRecordAges X n ω).modifyHead (· + 1)

variable {Ω : Type*} {X : ℕ → Ω → ℝ}
private lemma ages_spec (n : ℕ) (ω : Ω) :
    (upperRecordAges X n ω).sum = n ∧ ∀ a ∈ upperRecordAges X n ω, 0 < a := by
  induction n with
  | zero => simp [upperRecordAges]
  | succ n ih =>
    rw [upperRecordAges]; split
    · simpa [ih.1, Nat.add_comm] using ih.2
    · rename_i h
      cases he : upperRecordAges X n ω with
      | nil =>
        have hn : n = 0 := by simpa [he] using ih.1.symm
        subst n; simp [upperRecord] at h
      | cons a l =>
        rw [he] at ih; simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp] at ih
        change (a + 1) + l.sum = n + 1 ∧ ∀ b ∈ (a + 1) :: l, 0 < b
        constructor
        · omega
        · simpa using ih.2.2

private abbrev starts (A : ℕ) (Q : List ℕ → Prop) (l : List ℕ) := ∃ t, l = A :: t ∧ Q t

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
private abbrev space (X : ℕ → Ω → ℝ) (n : ℕ) := generateFrom ({upperRecord X n} : Set (Set Ω))
private abbrev hist (X : ℕ → Ω → ℝ) (n : ℕ) := ⨆ i ∈ Set.Iio n, space X i
omit mΩ in
private lemma hmeas (n : ℕ) (Q : List ℕ → Prop) :
    MeasurableSet[hist X n] {ω | Q (upperRecordAges X n ω)} := by
  classical
  induction n generalizing Q with
  | zero => simp only [upperRecordAges]; exact MeasurableSet.const _
  | succ n ih =>
    have hnm : hist X n ≤ hist X (n + 1) := iSup_le fun i ↦ iSup_le fun hi ↦
      le_iSup_of_le i (le_iSup_of_le (show i ∈ Set.Iio (n + 1) from Nat.lt_succ_of_lt hi) le_rfl)
    have hA : MeasurableSet[hist X (n + 1)] (upperRecord X n) :=
      (show space X n ≤ hist X (n + 1) from
        le_iSup_of_le n (le_iSup_of_le (Nat.lt_succ_self n) le_rfl))
        _ (measurableSet_generateFrom (Set.mem_singleton _))
    have he : {ω | Q (upperRecordAges X (n + 1) ω)} =
        (upperRecord X n ∩ {ω | Q (1 :: upperRecordAges X n ω)}) ∪
        ((upperRecord X n)ᶜ ∩ {ω | Q ((upperRecordAges X n ω).modifyHead (· + 1))}) := by
      ext ω; by_cases h : ω ∈ upperRecord X n <;> simp [upperRecordAges, h]
    rw [he]; exact (hA.inter (hnm _ (ih (fun l ↦ Q (1 :: l))))).union
      (hA.compl.inter (hnm _ (ih (fun l ↦ Q (l.modifyHead (· + 1))))))

private lemma factor (hX : ∀ k, MeasurePreserving (X k) μ ν) (hi : iIndepFun X μ)
    (hc : Continuous (cdf ν)) (n : ℕ) (Q : List ℕ → Prop) :
    let A := upperRecord X n
    let E := {ω | Q (upperRecordAges X n ω)}
    μ.real (E ∩ A) = μ.real E / (n + 1) ∧ μ.real (E ∩ Aᶜ) = μ.real E * n / (n + 1) := by
  have := hi.isProbabilityMeasure
  obtain ⟨hI, hp⟩ := iIndepSet_upperRecord_and_probability hX hi hc
  have hm (i) := measurableSet_upperRecord (fun j ↦ (hX j).measurable) i
  have hle (i) : space X i ≤ mΩ := generateFrom_le (by simpa using hm i)
  have h := indep_biSup_compl hle ((iIndepSet_iff_iIndep _ _).1 hI) (Set.Iio n)
  have hg : MeasurableSet[⨆ i ∈ (Set.Iio n)ᶜ, space X i] (upperRecord X n) :=
    (show space X n ≤ ⨆ i ∈ (Set.Iio n)ᶜ, space X i from
      le_iSup_of_le n (le_iSup_of_le (show n ∈ (Set.Iio n)ᶜ from by simp) le_rfl)) _
      (measurableSet_generateFrom (Set.mem_singleton _))
  have h₁ := (h.indepSet_of_measurableSet (hmeas n Q) hg).measure_inter_eq_mul
  have h₂ := (h.indepSet_of_measurableSet (hmeas n Q) hg.compl).measure_inter_eq_mul
  intro A E; constructor
  · rw [measureReal_def, h₁, ENNReal.toReal_mul]
    change μ.real E * μ.real (upperRecord X n) = _; rw [hp, div_eq_mul_inv]
  · rw [measureReal_def, h₂, ENNReal.toReal_mul]
    change μ.real E * μ.real (upperRecord X n)ᶜ = _
    rw [measureReal_compl (hm n), probReal_univ, hp]
    field_simp; ring

/-- **Deleting the current record duration.**
In an i.i.d. real sample with continuous CDF at horizon $j+a+1$, the probability that the
newest record has age $a+1$ and the remaining list satisfies $Q$ is the probability of $Q$
at horizon $j$, divided by $j+a+1$. In particular the current age is uniform on the positive
integers up to the horizon, but deleting it changes the horizon for all the earlier ages.

Sources:
- A. Rényi, *Théorie des éléments saillants d’une suite d’observations* (1962),
  [§4, p. 11](https://www.numdam.org/item/ASCFM_1962__8_2_7_0.pdf#page=6), gives the record blocks as cycles in a
  continuous-CDF sample; Lemma 1 on p. 8 gives independent record indicators.
- C. Godrèche, S. N. Majumdar and G. Schehr, *Record statistics of a strongly correlated time
  series*, [§2.2, (16), p. 7](https://arxiv.org/pdf/1702.00586v1#page=7), give the point masses
  in chronological order. Summing those masses over the allowed tails gives this deletion
  formula for an arbitrary event; it is proved here directly from record indicators. -/
public theorem upperRecordAges_delete_latest (hX : ∀ k, MeasurePreserving (X k) μ ν)
    (hi : iIndepFun X μ)
    (hc : Continuous (cdf ν)) (j a : ℕ) (Q : List ℕ → Prop) :
    μ.real {ω | ∃ l, upperRecordAges X (j + a + 1) ω = (a + 1) :: l ∧ Q l} =
      μ.real {ω | Q (upperRecordAges X j ω)} / (j + a + 1) := by
  classical
  change μ.real {ω | starts (a + 1) Q (upperRecordAges X (j + a + 1) ω)} = _
  induction a with
  | zero =>
    simp only [Nat.cast_zero, add_zero, zero_add]
    let E := {ω | Q (upperRecordAges X j ω)}
    have he : {ω | starts 1 Q (upperRecordAges X (j + 1) ω)} = E ∩ upperRecord X j := by
      ext ω; by_cases hw : ω ∈ upperRecord X j
      · simp [upperRecordAges, hw, starts, E]
      · cases hl : upperRecordAges X j ω with
        | nil => simp [upperRecordAges, hw, hl, starts]
        | cons u l =>
          have hu : 0 < u := (ages_spec (X := X) j ω).2 u (by simp [hl])
          simp [upperRecordAges, hw, hl, starts, hu.ne']
    rw [he]; exact (factor hX hi hc j Q).1
  | succ a ih =>
    let k := j + a + 1
    let E := {ω | starts (a + 1) Q (upperRecordAges X k ω)}
    have he : {ω | starts (a + 2) Q (upperRecordAges X (k + 1) ω)} = E ∩ (upperRecord X k)ᶜ := by
      ext ω; by_cases hw : ω ∈ upperRecord X k
      · simp [upperRecordAges, hw, starts, E]
      · cases hl : upperRecordAges X k ω <;> simp [upperRecordAges, hw, hl, starts, E]
    change μ.real {ω | starts (a + 2) Q (upperRecordAges X (k + 1) ω)} = _
    rw [he, (factor hX hi hc k (starts (a + 1) Q)).2]; dsimp only [k] at *
    rw [ih]; push_cast; field_simp; ring

/-- **Joint law of the ordered record ages.**
For independent real observations with a common continuous CDF, prescribe positive record
durations $a_1,\ldots,a_r$ from newest to oldest and take $n=\sum_i a_i$ observations.
The probability of exactly this list is $\prod_{i=1}^r(a_i+\cdots+a_r)^{-1}$. In particular,
changing the order of the same durations can change the probability.

Sources:
- A. Rényi, *Théorie des éléments saillants d’une suite d’observations* (1962),
  [§4, p. 11](https://www.numdam.org/item/ASCFM_1962__8_2_7_0.pdf#page=6), identifies the record blocks with cycles
  of the uniform rank permutation under a continuous CDF.
- C. Godrèche, S. N. Majumdar and G. Schehr, *Record statistics of a strongly correlated time
  series*, [§2.2, (16), p. 7](https://arxiv.org/pdf/1702.00586v1#page=7), state the ordered joint
  mass for continuous densities. Reversing their chronological list gives the suffix sums. -/
public theorem upperRecordAges_joint (hX : ∀ k, MeasurePreserving (X k) μ ν) (hi : iIndepFun X μ)
    (hc : Continuous (cdf ν)) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) :
    μ.real {ω | upperRecordAges X l.sum ω = l} =
      ∏ i : Fin l.length, (((l.drop i.val).sum : ℝ))⁻¹ := by
  have := hi.isProbabilityMeasure
  induction l with
  | nil => simp [upperRecordAges]
  | cons a l ih =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ((hl a (by simp)).ne')
    have h := upperRecordAges_delete_latest hX hi hc l.sum b (· = l)
    have he : {ω | ∃ t, upperRecordAges X (l.sum + b + 1) ω = (b + 1) :: t ∧ t = l} =
        {ω | upperRecordAges X (l.sum + b + 1) ω = (b + 1) :: l} := by ext; simp
    rw [he] at h
    rw [List.length_cons, Fin.prod_univ_succ]
    simp only [Fin.val_zero, List.drop_zero, List.sum_cons, Fin.val_succ, List.drop_succ_cons]
    rw [show b + 1 + l.sum = l.sum + b + 1 by omega, h, ih (fun a ha ↦ hl a (by simp [ha]))]
    push_cast; ring

private abbrev ageCDF (X : ℕ → Ω → ℝ) (μ : Measure Ω) (b n : ℕ) :=
  μ.real {ω | ∀ k ∈ upperRecordAges X n ω, k ≤ b}

private lemma short (hμ : IsProbabilityMeasure μ) {n b : ℕ} (h : n ≤ b) : ageCDF X μ b n = 1 := by
  have e : {ω | ∀ k ∈ upperRecordAges X n ω, k ≤ b} = Set.univ := by
    apply Set.eq_univ_of_forall; intro ω k hk
    exact (List.le_sum_of_mem hk).trans ((ages_spec n ω).1.le.trans h)
  rw [ageCDF, e, probReal_univ]

private lemma recursion (hX : ∀ k, MeasurePreserving (X k) μ ν) (hi : iIndepFun X μ)
    (hc : Continuous (cdf ν)) (b n : ℕ) (hn : 0 < n) :
    (n : ℝ) * ageCDF X μ b n = ∑ j ∈ Finset.Ico (n - b) n, ageCDF X μ b j := by
  classical
  have := hi.isProbabilityMeasure
  let Q (l : List ℕ) := ∀ k ∈ l, k ≤ b
  let E (j : ℕ) := {ω | starts (n - j) Q (upperRecordAges X n ω)}
  let J := Finset.Ico (n - b) n
  have p (j : ℕ) (hj : j ∈ J) : μ.real (E j) = ageCDF X μ b j / n := by
    have hlt := (Finset.mem_Ico.1 hj).2
    have h := upperRecordAges_delete_latest hX hi hc j (n - j - 1) Q
    rw [show j + (n - j - 1) + 1 = n by omega, show n - j - 1 + 1 = n - j by omega] at h
    rw [show (j : ℝ) + ↑(n - j - 1) + 1 = n by
      exact_mod_cast (show j + (n - j - 1) + 1 = n by omega)] at h
    exact h
  have he : {ω | Q (upperRecordAges X n ω)} = ⋃ j ∈ J, E j := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
    · intro hω; have hs := (ages_spec (X := X) n ω).1
      cases hl : upperRecordAges X n ω with
      | nil => simp [hl] at hs; omega
      | cons a l =>
        rw [hl, List.sum_cons] at hs
        rw [hl] at hω
        have hpos := (ages_spec (X := X) n ω).2 a (by simp [hl])
        have hb := hω a (by simp)
        refine ⟨l.sum, Finset.mem_Ico.2 ⟨by omega, by omega⟩, l, ?_, fun k hk ↦ hω k (by simp [hk])⟩
        rw [hl, show n - l.sum = a by omega]
    · rintro ⟨j, hj, l, hl, hq⟩; have hb := (Finset.mem_Ico.1 hj).1
      rw [hl]; intro k hk; rcases List.mem_cons.1 hk with rfl | hk
      · omega
      · exact hq _ hk
  have hd : (↑J : Set ℕ).PairwiseDisjoint E := by
    intro i hi j hj hne; rw [Function.onFun, Set.disjoint_left]; rintro ω ⟨l, hl, _⟩ ⟨t, ht, _⟩
    rw [hl] at ht; have ha := (List.cons.inj ht).1
    have hi' := (Finset.mem_Ico.1 hi).2; have hj' := (Finset.mem_Ico.1 hj).2; omega
  have hm (j) : MeasurableSet (E j) := by
    have H : hist X n ≤ mΩ := iSup_le fun i ↦ iSup_le fun _ ↦ generateFrom_le (by
      simpa using measurableSet_upperRecord (fun k ↦ (hX k).measurable) i)
    exact H _ (hmeas n (starts (n - j) Q))
  change (n : ℝ) * μ.real {ω | Q (upperRecordAges X n ω)} = _
  rw [he, measureReal_biUnion_finset hd (fun j _ ↦ hm j), Finset.sum_congr rfl p, ← Finset.sum_div]
  dsimp only [J]; field_simp

section Quadrature
variable {ρ : ℝ → ℝ}

-- Extend by the value at zero, rather than using the discontinuous zero extension at the origin.
private abbrev rfun (ρ : ℝ → ℝ) (x : ℝ) := ρ (max x 0)
private lemma rcont (h : Real.IsDickmanDeBruijn ρ) : Continuous (rfun ρ) :=
  h.continuousOn_Ici.comp_continuous (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0)

private lemma rmono (h : Real.IsDickmanDeBruijn ρ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ρ y ≤ ρ x := by
  by_cases hx1 : x ≤ 1
  · rw [h.eq_one_of_nonneg_of_le_one hx hx1]; exact h.le_one_of_nonneg (hx.trans hxy)
  have hanti : AntitoneOn ρ (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (h.continuousOn_Ici.mono (Set.Ici_subset_Ici.mpr zero_le_one))
    · rw [interior_Ici]; exact fun z hz ↦ (h.differentiableAt_of_one_lt hz).differentiableWithinAt
    · rw [interior_Ici]; intro z hz
      rw [(h.hasDerivAt_of_one_lt hz).deriv]
      exact neg_nonpos.mpr (div_nonneg (h.nonneg_of_nonneg (by linarith [show 1 < z from hz]))
        (zero_le_one.trans (le_of_lt hz)))
  exact hanti (le_of_not_ge hx1) ((le_of_not_ge hx1).trans hxy) hxy

private lemma integral_eq (h : Real.IsDickmanDeBruijn ρ) {u : ℝ} (hu : 1 ≤ u) :
    (∫ t in u - 1..u, rfun ρ t) = u * ρ u := by
  calc
    _ = ∫ t in u - 1..u, ρ t := by
      apply intervalIntegral.integral_congr; rw [Set.uIcc_of_le (by linarith)]
      intro x hx; exact congrArg ρ (max_eq_left ((sub_nonneg.mpr hu).trans hx.1))
    _ = _ := by
      rw [Real.dick_unique ρ Real.dickRho h Real.dickRho_spec]
      exact (Real.dickRho_avg hu).symm

-- Left and right rectangle sums bracket the same moving-window integral. In the right sum
-- the last endpoint term cancels; this explains the shifts by one in the upper bound.
private lemma rectangles (h : Real.IsDickmanDeBruijn ρ) (m n b : ℕ) (hm : m ≤ n) (hb : 0 < b) :
    let t (j : ℕ) := (j : ℝ) / b
    let V := (b : ℝ) * ∫ x in t m..t n, rfun ρ x
    (∑ j ∈ Finset.Ico m n, ρ (t (j + 1))) ≤ V ∧ V ≤ ∑ j ∈ Finset.Ico m n, ρ (t j) := by
  intro t V
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hpos (k) : 0 ≤ t k := div_nonneg (Nat.cast_nonneg _) hb'.le
  have hstep (k) : t (k + 1) - t k = (b : ℝ)⁻¹ := by dsimp [t]; push_cast; ring
  have hcell (j : ℕ) :
      (ρ (t (j + 1)) / b ≤ ∫ x in t j..t (j + 1), rfun ρ x) ∧
      (∫ x in t j..t (j + 1), rfun ρ x) ≤ ρ (t j) / b := by
    have hab : t j ≤ t (j + 1) := by linarith [hstep j, inv_pos.2 hb']
    have hr (x) (hx : x ∈ Set.Icc (t j) (t (j + 1))) : rfun ρ x = ρ x := by
      simp [rfun, max_eq_left ((hpos j).trans hx.1)]
    have h₁ := intervalIntegral.integral_mono_on (μ := volume) hab
      (f := fun _ ↦ ρ (t (j + 1))) intervalIntegrable_const ((rcont h).intervalIntegrable ..)
      (fun x hx ↦ (hr x hx).symm ▸ rmono h ((hpos j).trans hx.1) hx.2)
    have h₂ := intervalIntegral.integral_mono_on (μ := volume) hab ((rcont h).intervalIntegrable ..)
      (g := fun _ ↦ ρ (t j)) intervalIntegrable_const
        (fun x hx ↦ (hr x hx).symm ▸ rmono h (hpos j) hx.1)
    simpa only [intervalIntegral.integral_const, hstep, smul_eq_mul, div_eq_inv_mul]
      using And.intro h₁ h₂
  have h₁ := Finset.sum_le_sum (s := Finset.Ico m n) (fun j _ ↦ (hcell j).1)
  have h₂ := Finset.sum_le_sum (s := Finset.Ico m n) (fun j _ ↦ (hcell j).2)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume) (a := t) hm
    (fun k _ ↦ (rcont h).intervalIntegrable (t k) (t (k + 1)))
  rw [← Finset.sum_div, hsum] at h₁; rw [← Finset.sum_div, hsum] at h₂
  exact ⟨by simpa only [V, mul_comm (b : ℝ)] using (div_le_iff₀ hb').1 h₁,
    by simpa only [V, mul_comm (b : ℝ)] using (le_div_iff₀ hb').1 h₂⟩
end Quadrature

/-- **Finite Dickman bounds for the longest record age.**
Let $M_n$ be the longest duration among the strict upper records of $n$ i.i.d. real
observations with continuous CDF, including the unfinished record. For any integer $b\ge1$,
$\rho(n/b)\le\Pr(M_n\le b)\le\rho((n+1)/(b + 1))$, where $\rho$ is the Dickman function.
At horizon zero the event is certain.

Sources:
- K. Ford, *Cycle type of random permutations: a toolkit*,
  [Theorem 1.17, (6), p. 10](https://par.nsf.gov/servlets/purl/10440639#page=10), gives both bounds, with the same shifts,
  for the longest uniform permutation cycle when $n\ge b\ge1$. Its proof in §7, pp. 24–25,
  compares the cycle recurrence with the Dickman integral.
- A. Rényi, *Théorie des éléments saillants d’une suite d’observations* (1962),
  [§4, p. 11](https://www.numdam.org/item/ASCFM_1962__8_2_7_0.pdf#page=6), identifies record block lengths with cycle
  lengths. Here the bounds follow from the record recurrence; for $n<b$ both are $1$. -/
public theorem upperRecordAges_dickman_bounds (hX : ∀ k, MeasurePreserving (X k) μ ν)
    (hi : iIndepFun X μ) (hc : Continuous (cdf ν)) {ρ : ℝ → ℝ} (hρ : Real.IsDickmanDeBruijn ρ)
    (b n : ℕ) (hb : 0 < b) :
    let p := μ.real {ω | ∀ a ∈ upperRecordAges X n ω, a ≤ b}
    ρ ((n : ℝ) / b) ≤ p ∧ p ≤ ρ (((n : ℝ) + 1) / (b + 1)) := by
  change _ ≤ ageCDF X μ b n ∧ ageCDF X μ b n ≤ _
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ b
    · have hn' : (n : ℝ) ≤ b := by exact_mod_cast hn
      rw [short hi.isProbabilityMeasure hn, hρ.eq_one_of_nonneg_of_le_one (by positivity)
        ((div_le_one hb').2 hn'), hρ.eq_one_of_nonneg_of_le_one (by positivity)
        ((div_le_one (by positivity)).2 (by linarith))]
      exact ⟨le_rfl, le_rfl⟩
    have hnb : b ≤ n := by omega
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnb' : (b : ℝ) ≤ n := by exact_mod_cast hnb
    have hf := recursion hX hi hc b n (by omega)
    have hlow := (rectangles hρ (n - b) n b (by omega) hb).2
    dsimp only at hlow
    rw [Nat.cast_sub hnb, show ((n : ℝ) - b) / b = n / b - 1 by field_simp,
      integral_eq hρ ((one_le_div hb').2 hnb')] at hlow
    have hsum := Finset.sum_le_sum (s := Finset.Ico (n - b) n)
      (fun j hj ↦ (ih j (Finset.mem_Ico.1 hj).2).1)
    have hup := (rectangles hρ (n - b) (n + 1) (b + 1) (by omega) (by omega)).1
    have hsub : ((n : ℝ) - b) / (b + 1) = (n + 1) / (b + 1) - 1 := by field_simp; ring
    simp only [Nat.cast_sub hnb, Nat.cast_add_one, hsub] at hup
    rw [integral_eq hρ ((one_le_div (by positivity)).2 (by linarith)),
      Finset.sum_Ico_succ_top (Nat.sub_le ..)] at hup
    have hsum' := Finset.sum_le_sum (s := Finset.Ico (n - b) n)
      (fun j hj ↦ (ih j (Finset.mem_Ico.1 hj).2).2)
    have hid (a d y : ℝ) (hd : d ≠ 0) : d * (a / d * y) = a * y := by field_simp
    rw [hid _ _ _ hb'.ne'] at hlow
    rw [hid _ _ _ (by positivity)] at hup
    constructor
    · apply (le_of_mul_le_mul_left _ hn'); rw [hf]; exact hlow.trans hsum
    · apply (le_of_mul_le_mul_left _ hn'); rw [hf]; linarith

/-- **Dickman limit for the longest record age.**
For i.i.d. real observations with continuous CDF, let $M_n$ be the largest record duration
through observation $n$, including the duration still in progress. For each $x>0$,
$\Pr(M_n\le nx)\to\rho(1/x)$, with $\rho$ the Dickman function. This is a result about
records of the observations, not records of their partial sums.

Sources:
- A. Rényi, *Théorie des éléments saillants d’une suite d’observations* (1962),
  [§4, p. 11](https://www.numdam.org/item/ASCFM_1962__8_2_7_0.pdf#page=6), gives the record-block/cycle correspondence
  for continuous CDFs, so the longest record age has the longest-cycle law.
- V. L. Goncharov’s longest-cycle limit, in Dickman form in E. Manstavičius and R. Petuchovas,
  [§1, (8), p. 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i1p58/pdf/#page=4).
- L. A. Shepp and S. P. Lloyd, *Ordered cycle lengths in a random permutation*,
  [§4, pp. 348–349](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Ordered-cycle-lengths-in-a-random-permutation.pdf#page=10),
  give the ranked-cycle limit and credit the longest-cycle case to Goncharov. -/
public theorem upperRecordAges_longest_limit (hX : ∀ k, MeasurePreserving (X k) μ ν)
    (hi : iIndepFun X μ) (hc : Continuous (cdf ν)) {ρ : ℝ → ℝ} (hρ : Real.IsDickmanDeBruijn ρ)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | ∀ a ∈ upperRecordAges X n ω, (a : ℝ) ≤ x * n})
      atTop (𝓝 (ρ (1 / x))) := by
  let b (n : ℕ) := ⌊x * n⌋₊
  have htop := tendsto_natCast_atTop_atTop (R := ℝ)
  have hbn := tendsto_nat_floor_mul_atTop x hx
  have hbt : Tendsto (fun n ↦ (b n : ℝ)) atTop atTop := htop.comp hbn
  have hxs : Tendsto (fun n : ℕ ↦ x * n) atTop atTop := htop.const_mul_atTop hx
  have hratio : Tendsto (fun n : ℕ ↦ (b n : ℝ) / n) atTop (𝓝 x) := by
    have h := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hxs
    have H := h.mul_const x; rw [one_mul] at H; apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (b n : ℝ) / (x * n) * x = (b n : ℝ) / n; field_simp
  have hL : Tendsto (fun n : ℕ ↦ (n : ℝ) / b n) atTop (𝓝 (1 / x)) := by
    simpa [one_div] using hratio.inv₀ hx.ne'
  have hsmall : Tendsto (fun n : ℕ ↦ 1 / (b n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hbt
  have hU : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (b n + 1)) atTop (𝓝 (1 / x)) := by
    have h := (hL.add hsmall).div ((tendsto_const_nhds (x := (1 : ℝ))).add hsmall) (by norm_num)
    simp only [add_zero, div_one] at h; apply h.congr'
    filter_upwards [hbt.eventually_gt_atTop 0] with n hn
    change ((n : ℝ) / b n + 1 / b n) / (1 + 1 / b n) = (n + 1) / (b n + 1); field_simp
  have hcont := hρ.continuousOn_Ici.continuousAt (Ici_mem_nhds (one_div_pos.2 hx))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hcont.tendsto.comp hL) (hcont.tendsto.comp hU)
  all_goals
    filter_upwards [hbn.eventually_ge_atTop 1] with n hn
    have h := upperRecordAges_dickman_bounds hX hi hc hρ (b n) n hn
    have he : {ω | ∀ a ∈ upperRecordAges X n ω, (a : ℝ) ≤ x * n} =
        {ω | ∀ a ∈ upperRecordAges X n ω, a ≤ b n} := by
      ext ω
      simp only [b, Set.mem_ofPred_eq, Nat.le_floor_iff (mul_nonneg hx.le (Nat.cast_nonneg n))]
    rw [he]; first | exact h.1 | exact h.2

end ProbabilityTheory
