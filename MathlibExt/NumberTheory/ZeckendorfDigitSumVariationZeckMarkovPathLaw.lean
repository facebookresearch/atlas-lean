/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.NumberTheory.ZeckendorfOdometer
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.ZeckendorfRenewal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic


/-!
# Law of the Zeckendorf Markov chain

This module defines the Zeckendorf Markov path and identifies its law on a probability
space under independent measurable inputs uniformly distributed on `[0, 1]` with any
odometer-invariant probability measure carried by the Zeckendorf-adic integers.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, Lemma 20 (`jis-2024-24.3.2-lem-20`).
-/

namespace MetaMathlibExt

@[expose] public section

open MeasureTheory

/-- **The Zeckendorf Markov chain.** Let $\varphi$ be the golden ratio, and let $\psi(0, t) = 1$
if $t < 1/\varphi^2$, $\psi(0, t) = 0$ otherwise, and $\psi(1, t) = 0$. For a real sequence
$(u_n)_{n \ge 0}$, written $u_n = U_{n+2}$, the chain $(y_j)_{j \in \mathbb{N}}$ is the sequence in
$\{0, 1\}$ with $y_0 = y_1 = 0$ and $y_j = \psi(y_{j-1}, U_j)$ for $j \ge 2$; that is,
$y_{n+2} = 1$ exactly when $y_{n+1} = 0$ and $u_n < 1/\varphi^2$.

The paper starts the chain at $y_1 = 0$; the extra digit $y_0 = 0$ matches the indexing of
Zeckendorf-adic digit sequences.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 3.3 (the maps `ψ` and `(y_j)`). -/
public noncomputable def zeckMarkovPath (u : ℕ → ℝ) : ℕ → Bool
  | 0 => false
  | 1 => false
  | j + 2 => !zeckMarkovPath u (j + 1) && decide (u j < 1 / Real.goldenRatio ^ 2)

private lemma threshold_algebra (g : ℝ) (hg : 1 < g) (hs : g ^ 2 = g + 1) :
    0 < 1 / g ^ 2 ∧ 1 / g ^ 2 < 1 ∧ (1 / g ^ 2) ^ 2 - 3 * (1 / g ^ 2) + 1 = 0 := by
  have hg0 : 0 < g := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · apply (div_lt_one (by positivity)).mpr
    nlinarith
  · field_simp
    linear_combination (g ^ 2 + g - 1) * hs

private lemma path_measurable : Measurable zeckMarkovPath := by
  apply Measurable.of_eval
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · exact measurable_const
    · exact measurable_const
    · exact (measurable_of_countable (fun b : Bool × Bool => !b.1 && b.2)).comp
        ((ih (n + 1) (by omega)).prodMk (measurable_to_bool (by
          change MeasurableSet {u : ℕ → ℝ | decide (u n < 1 / Real.goldenRatio ^ 2) = true}
          simp only [decide_eq_true_eq]
          exact measurableSet_lt (measurable_pi_apply n) measurable_const)))

private lemma path_admissible (u : ℕ → ℝ) : zeckMarkovPath u ∈ zeckAdic := by
  refine ⟨rfl, rfl, fun k => ?_⟩
  rcases k with _ | k
  · exact Or.inl rfl
  · cases h : zeckMarkovPath u (k + 1)
    · exact Or.inl rfl
    · exact Or.inr (by simp [zeckMarkovPath, h])

private def digit (k : ℕ) (b : Bool) : Set (ℕ → Bool) := {x | x k = b}

private lemma measurable_digit (k : ℕ) (b : Bool) : MeasurableSet (digit k b) :=
  measurableSet_eq_fun (measurable_pi_apply k) measurable_const

private lemma zero_admissible : (fun _ : ℕ => false) ∈ zeckAdic := by
  simp [zeckAdic]

private lemma odometer_two (x : ℕ → Bool) :
    zeckOdometer x 2 = true ↔ x 2 = false ∧ x 3 = false := by
  rw [zeckOdometer_apply_eq_true_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, i, hi, hi'⟩)
    · exact h.2
    · omega
  · intro h
    exact Or.inl ⟨⟨le_rfl, h⟩, fun i hi h' => by omega⟩

private lemma odometer_three (x : ℕ → Bool) :
    zeckOdometer x 3 = true ↔ x 2 = true ∧ x 3 = false ∧ x 4 = false := by
  rw [zeckOdometer_apply_eq_true_iff]
  constructor
  · rintro (⟨h, hm⟩ | ⟨h, i, hi, hi'⟩)
    · refine ⟨?_, h.2⟩
      cases h2 : x 2
      · exact False.elim (hm 2 (by omega) ⟨le_rfl, h2, h.2.1⟩)
      · rfl
    · have he : i = 2 := by omega
      subst i
      simp_all
  · rintro ⟨h2, h3, h4⟩
    refine Or.inl ⟨⟨by omega, h3, h4⟩, fun i hi hi' => ?_⟩
    have he : i = 2 := by omega
    subst i
    simp_all

private lemma odometer_four_of_two_zeros (x : ℕ → Bool)
    (h2 : x 2 = false) (h3 : x 3 = false) : zeckOdometer x 4 = x 4 := by
  apply Bool.eq_iff_iff.mpr
  rw [zeckOdometer_apply_eq_true_iff]
  constructor
  · rintro (⟨_, hm⟩ | ⟨h4, _⟩)
    · exact False.elim (hm 2 (by omega) ⟨le_rfl, h2, h3⟩)
    · exact h4
  · intro h4
    exact Or.inr ⟨h4, 2, by omega, le_rfl, h2, h3⟩

private lemma first_digit_mass (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) :
    μ.real (digit 2 true) = 1 / Real.goldenRatio ^ 2 := by
  let B := digit 2 true
  let A := digit 2 false
  let C := digit 3 true
  let Z := A ∩ digit 3 false
  let Q := Z ∩ digit 4 false
  have mA : MeasurableSet A := measurable_digit _ _
  have mB : MeasurableSet B := measurable_digit _ _
  have mC : MeasurableSet C := measurable_digit _ _
  have mZ : MeasurableSet Z := mA.inter (measurable_digit _ _)
  have aeq : μ.real A = 1 - μ.real B := by
    have he : A = Bᶜ := by ext x; cases x 2 <;> simp [A, B, digit]
    rw [he, measureReal_compl mB]
    simp
  have z_eq : μ.real Z = μ.real B := by
    have he : zeckOdometer ⁻¹' B = Z := by
      ext x
      exact odometer_two x
    have hh := hT.measure_preimage mB.nullMeasurableSet
    rw [he] at hh
    exact congrArg ENNReal.toReal hh
  have q_eq : μ.real Q = μ.real C := by
    let D := B ∩ digit 4 false
    have he : zeckOdometer ⁻¹' D = Q := by
      ext x
      constructor
      · rintro ⟨h2, h4⟩
        obtain ⟨h2', h3'⟩ := (odometer_two x).mp h2
        exact ⟨⟨h2', h3'⟩, by simpa [digit, odometer_four_of_two_zeros x h2' h3'] using h4⟩
      · rintro ⟨⟨h2, h3⟩, h4⟩
        exact ⟨(odometer_two x).mpr ⟨h2, h3⟩,
          by simpa [digit, odometer_four_of_two_zeros x h2 h3] using h4⟩
    have hd := hT.measure_preimage (mB.inter (measurable_digit 4 false)).nullMeasurableSet
    rw [he] at hd
    have hc := hT.measure_preimage mC.nullMeasurableSet
    have hc' : zeckOdometer ⁻¹' C =ᵐ[μ] D := by
      filter_upwards [ae_iff.mpr hX] with x hx
      change (zeckOdometer x 3 = true) ↔ x 2 = true ∧ x 4 = false
      rw [odometer_three x]
      have hh := hx.2.2 2
      grind
    have hh := measure_congr hc'
    exact (congrArg ENNReal.toReal hd).trans
      ((congrArg ENNReal.toReal hh).symm.trans (congrArg ENNReal.toReal hc))
  have split : μ.real A = μ.real Z + μ.real C := by
    have he : A =ᵐ[μ] Z ∪ C := by
      filter_upwards [ae_iff.mpr hX] with x hx
      have hh := hx.2.2 2
      cases h2 : x 2 <;> cases h3 : x 3 <;> simp_all [A, Z, C, digit]
    have hd : Disjoint Z C := by
      apply Set.disjoint_left.mpr
      intro x hx hz
      simp_all [Z, C, digit]
    rw [measureReal_congr he, measureReal_union hd mC]
  have renewal : μ.real Q = μ.real A * μ.real Z := by
    have hr := (zeckOdometer_invariant_measure_renewal μ hX hT (k := 2) (ℓ₀ := 2)
      le_rfl zero_admissible zero_admissible).1
    have eZ : {x : ℕ → Bool | x 3 = false ∧ ∀ i, 2 ≤ i → i ≤ 2 → x i = false} = Z := by
      ext x
      simp [Z, A, digit, ← and_imp, ← le_antisymm_iff, and_comm]
    have eA : {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ 2 → x i = false} = A := by
      ext x
      simp [A, digit, ← and_imp, ← le_antisymm_iff]
    have e4 : {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ 2 → x (i + 2) = false} = digit 4 false := by
      ext x
      simp [digit, ← and_imp, ← le_antisymm_iff]
    rw [eZ, eA, e4] at hr
    have hp := ProbabilityTheory.cond_mul_eq_inter mZ (digit 4 false) μ
    rw [hr] at hp
    exact (congrArg ENNReal.toReal hp).symm.trans (by simp [measureReal_def])
  have hb0 : 0 ≤ μ.real B := measureReal_nonneg
  have hb1 : μ.real B ≤ 1 := measureReal_le_one
  obtain ⟨hinv, hinv1, hinveq⟩ := threshold_algebra Real.goldenRatio
    Real.one_lt_goldenRatio Real.goldenRatio_sq
  have he : (μ.real B - 1 / Real.goldenRatio ^ 2) *
      (μ.real B + 1 / Real.goldenRatio ^ 2 - 3) = 0 := by
    nlinarith [renewal, split, z_eq, q_eq, aeq]
  rcases mul_eq_zero.mp he with h | h
  · exact sub_eq_zero.mp h
  · nlinarith

private def digitCylinder (n : ℕ) (y : ℕ → Bool) : Set (ℕ → Bool) :=
  {x | ∀ i < n, x (i + 2) = y (i + 2)}

private lemma measurable_prefix (n : ℕ) (y : ℕ → Bool) : MeasurableSet (digitCylinder n y) := by
  simp only [digitCylinder, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurable_digit (i + 2) _

private lemma prefix_succ (n : ℕ) (y : ℕ → Bool) :
    digitCylinder (n + 1) y = digitCylinder n y ∩ digit (n + 2) (y (n + 2)) := by
  ext x
  exact Nat.forall_lt_succ_right

private noncomputable def weight (y : ℕ → Bool) (i : ℕ) : ℝ :=
  if y (i + 1) then 1 else if y (i + 2) then 1 / Real.goldenRatio ^ 2
    else 1 - 1 / Real.goldenRatio ^ 2

private noncomputable def inputSet (y : ℕ → Bool) (i : ℕ) : Set ℝ :=
  if y (i + 1) then Set.univ else if y (i + 2) then Set.Iio (1 / Real.goldenRatio ^ 2)
    else Set.Ici (1 / Real.goldenRatio ^ 2)

private lemma measurable_inputSet (y : ℕ → Bool) (i : ℕ) : MeasurableSet (inputSet y i) := by
  unfold inputSet
  split <;> try exact MeasurableSet.univ
  split
  · exact measurableSet_Iio
  · exact measurableSet_Ici

private lemma path_prefix (u : ℕ → ℝ) (y : ℕ → Bool) (hy : y ∈ zeckAdic) (n : ℕ) :
    zeckMarkovPath u ∈ digitCylinder n y ↔ ∀ i < n, u i ∈ inputSet y i := by
  constructor
  · intro h i hi
    have hp : zeckMarkovPath u (i + 1) = y (i + 1) := by
      cases i with
      | zero => exact hy.2.1.symm
      | succ i => exact h i (by omega)
    have hc := h i hi
    have ha := hy.2.2 (i + 1)
    cases hprev : y (i + 1) <;> cases hnext : y (i + 2) <;>
      simp_all [inputSet, zeckMarkovPath]
  · intro h i hi
    have digits (j : ℕ) (hj : j ≤ i + 2) : zeckMarkovPath u j = y j := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        rcases j with _ | _ | j
        · exact hy.1.symm
        · exact hy.2.1.symm
        · have hp := ih (j + 1) (by omega) (by omega)
          have hc := h j (by omega)
          have ha := hy.2.2 (j + 1)
          cases hprev : y (j + 1) <;> cases hnext : y (j + 2) <;>
            simp_all [inputSet, zeckMarkovPath]
    exact digits _ le_rfl

private lemma uniform_threshold {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Ω → ℝ) (hf : Measurable f)
    (hunif : ν.map f = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ν.real {ω | f ω < 1 / Real.goldenRatio ^ 2} = 1 / Real.goldenRatio ^ 2 := by
  obtain ⟨hb0, hb1, _⟩ := threshold_algebra Real.goldenRatio
    Real.one_lt_goldenRatio Real.goldenRatio_sq
  have hi : Set.Iio (1 / Real.goldenRatio ^ 2) ∩ Set.Icc (0 : ℝ) 1 =
      Set.Ico 0 (1 / Real.goldenRatio ^ 2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨hlt, hlo, _⟩
      exact ⟨hlo, hlt⟩
    · rintro ⟨hlo, hlt⟩
      exact ⟨hlt, hlo, by linarith⟩
  have hh := congrArg (fun m : Measure ℝ => m (Set.Iio (1 / Real.goldenRatio ^ 2))) hunif
  rw [Measure.map_apply hf measurableSet_Iio,
    Measure.restrict_apply measurableSet_Iio, hi, Real.volume_Ico] at hh
  simpa only [sub_zero, ENNReal.toReal_ofReal hb0.le, measureReal_def,
    Set.preimage, Set.mem_Iio] using
    congrArg ENNReal.toReal hh

private lemma input_mass {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (U : ℕ → Ω → ℝ) (hU : ∀ i, Measurable (U i))
    (hunif : ∀ i, ν.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (y : ℕ → Bool) (i : ℕ) : ν.real (U i ⁻¹' inputSet y i) = weight y i := by
  have ht := uniform_threshold ν (U i) (hU i) (hunif i)
  cases hprev : y (i + 1) <;> cases hnext : y (i + 2)
  · have he : U i ⁻¹' Set.Ici (1 / Real.goldenRatio ^ 2) =
        {ω | U i ω < 1 / Real.goldenRatio ^ 2}ᶜ := by ext ω; simp
    simp only [inputSet, weight, hprev, hnext, Bool.false_eq_true, ↓reduceIte]
    rw [he, measureReal_compl (measurableSet_lt (hU i) measurable_const), ht]
    simp
  · simpa only [inputSet, weight, hprev, hnext, Bool.false_eq_true, ↓reduceIte,
      Set.preimage, Set.mem_Iio] using ht
  · simp [inputSet, weight, hprev]
  · simp [inputSet, weight, hprev]

private lemma path_prefix_mass {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (U : ℕ → Ω → ℝ) (hU : ∀ i, Measurable (U i))
    (hind : ProbabilityTheory.iIndepFun U ν)
    (hunif : ∀ i, ν.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (y : ℕ → Bool) (hy : y ∈ zeckAdic) (n : ℕ) :
    ν.real {ω | zeckMarkovPath (fun i => U i ω) ∈ digitCylinder n y} =
      ∏ i ∈ Finset.range n, weight y i := by
  have he : {ω | zeckMarkovPath (fun i => U i ω) ∈ digitCylinder n y} =
      ⋂ i ∈ Finset.range n, U i ⁻¹' inputSet y i := by
    ext ω
    simpa only [Set.mem_iInter, Set.mem_preimage, Finset.mem_range, Set.mem_ofPred_eq] using
      path_prefix (fun i => U i ω) y hy n
  have hh := hind.measure_inter_preimage_eq_mul (Finset.range n)
    (sets := inputSet y) (fun i _ => measurable_inputSet y i)
  rw [measureReal_def, he, hh, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => input_mass ν U hU hunif y i

private def initialWord (b : Bool) : ℕ → Bool := fun i => if i = 2 then b else false

private lemma initialWord_admissible (b : Bool) : initialWord b ∈ zeckAdic := by
  refine ⟨by simp [initialWord], by simp [initialWord], fun i => ?_⟩
  by_cases hi : i = 2
  · exact Or.inr (by simp [initialWord, hi])
  · exact Or.inl (by simp [initialWord, hi])

private lemma invariant_digit_mass (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) (b : Bool) :
    μ.real (digit 2 b) = if b then 1 / Real.goldenRatio ^ 2 else 1 - 1 / Real.goldenRatio ^ 2 := by
  have ht := first_digit_mass μ hX hT
  cases b with
  | false =>
    have he : digit 2 false = (digit 2 true)ᶜ := by ext x; cases x 2 <;> simp [digit]
    rw [he, measureReal_compl (measurable_digit _ _), ht]
    simp
  | true => exact ht

private lemma invariant_prefix_step (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    (y : ℕ → Bool) (hy : y ∈ zeckAdic) (n : ℕ) (hn : 2 ≤ n) :
    μ.real (digitCylinder (n + 1) y) = μ.real (digitCylinder n y) * weight y n := by
  cases hb : y (n + 1) with
  | true =>
    have hy' : y (n + 2) = false := (hy.2.2 (n + 1)).resolve_left (by simp [hb])
    have he : digitCylinder (n + 1) y =ᵐ[μ] digitCylinder n y := by
      filter_upwards [ae_iff.mpr hX] with x hx
      rw [prefix_succ]
      change (x ∈ digitCylinder n y ∧ x (n + 2) = y (n + 2)) ↔ x ∈ digitCylinder n y
      constructor
      · exact And.left
      · intro hp
        have hlast := hp (n - 1) (by omega)
        have he : n - 1 + 2 = n + 1 := by omega
        rw [he, hb] at hlast
        exact ⟨hp, hy' ▸ (hx.2.2 (n + 1)).resolve_left (by simp [hlast])⟩
    rw [measureReal_congr he]
    simp [weight, hb]
  | false =>
    have hr := (zeckOdometer_invariant_measure_renewal μ hX hT (k := n) (ℓ₀ := 2)
      hn hy (initialWord_admissible (y (n + 2)))).1
    have ep : {x : ℕ → Bool | x (n + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ n → x i = y i} =
        digitCylinder n y := by
      ext x
      constructor
      · rintro ⟨hlast, hp⟩ i hi
        rcases lt_or_eq_of_le (show i + 2 ≤ n + 1 by omega) with hi' | he
        · exact hp (i + 2) (by omega) (by omega)
        · simpa [he, hb] using hlast
      · intro hp
        refine ⟨?_, fun i hi hi' => ?_⟩
        · simpa [show n - 1 + 2 = n + 1 by omega, hb] using hp (n - 1) (by omega)
        · simpa [Nat.sub_add_cancel hi] using hp (i - 2) (by omega)
    have e0 : {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ 2 → x i = initialWord (y (n + 2)) i} =
        digit 2 (y (n + 2)) := by
      ext x
      simp [digit, initialWord, ← and_imp, ← le_antisymm_iff]
    have en : {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ 2 → x (i + n) = initialWord (y (n + 2)) i} =
        digit (n + 2) (y (n + 2)) := by
      ext x
      simp [digit, initialWord, ← and_imp, ← le_antisymm_iff, Nat.add_comm]
    rw [ep, e0, en] at hr
    have hp := ProbabilityTheory.cond_mul_eq_inter (measurable_prefix n y)
      (digit (n + 2) (y (n + 2))) μ
    rw [hr, ← prefix_succ] at hp
    have hh := congrArg ENNReal.toReal hp
    simp only [ENNReal.toReal_mul, ← measureReal_def] at hh
    rw [invariant_digit_mass μ hX hT] at hh
    simpa only [weight, hb, Bool.false_eq_true, ↓reduceIte, mul_comm] using hh.symm

private lemma invariant_prefix_two (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    (y : ℕ → Bool) (hy : y ∈ zeckAdic) :
    μ.real (digitCylinder 2 y) = weight y 0 * weight y 1 := by
  have h0 := hy.2.1
  have ht := first_digit_mass μ hX hT
  obtain ⟨_, _, hp⟩ := threshold_algebra Real.goldenRatio
    Real.one_lt_goldenRatio Real.goldenRatio_sq
  have hz : μ.real (digit 2 false ∩ digit 3 false) = 1 / Real.goldenRatio ^ 2 := by
    have he : zeckOdometer ⁻¹' digit 2 true = digit 2 false ∩ digit 3 false := by
      ext x
      exact odometer_two x
    have hh := hT.measure_preimage (measurable_digit 2 true).nullMeasurableSet
    rw [he] at hh
    exact (congrArg ENNReal.toReal hh).trans ht
  have hprefix : digitCylinder 2 y = digit 2 (y 2) ∩ digit 3 (y 3) := by
    ext x
    simp only [digitCylinder, digit, Set.mem_ofPred_eq, Nat.forall_lt_succ_right,
      Nat.not_lt_zero, false_implies, implies_true, true_and, Nat.zero_add, Nat.reduceAdd,
      Set.mem_inter_iff]
  rw [hprefix]
  cases h2 : y 2 with
  | true =>
    have h3 : y 3 = false := (hy.2.2 2).resolve_left (by simp [h2])
    have he : digit 2 true ∩ digit 3 false =ᵐ[μ] digit 2 true := by
      filter_upwards [ae_iff.mpr hX] with x hx
      change (x 2 = true ∧ x 3 = false) ↔ x 2 = true
      have hh := hx.2.2 2
      grind
    rw [h3, measureReal_congr he, ht]
    simp [weight, h0, h2]
  | false =>
    cases h3 : y 3 with
    | false =>
      rw [hz]
      simp only [weight, h0, h2, h3, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      nlinarith
    | true =>
      have he : digit 2 false ∩ digit 3 true =
          digit 2 false \ (digit 2 false ∩ digit 3 false) := by
        ext x
        cases h : x 3 <;> simp [digit, h]
      rw [he, measureReal_sdiff Set.inter_subset_left
        ((measurable_digit 2 false).inter (measurable_digit 3 false)), hz,
        invariant_digit_mass μ hX hT]
      simp only [weight, h0, h2, h3, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      nlinarith

private lemma invariant_prefix_mass (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    (y : ℕ → Bool) (hy : y ∈ zeckAdic) (n : ℕ) :
    μ.real (digitCylinder n y) = ∏ i ∈ Finset.range n, weight y i := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simp [digitCylinder]
    · have he : digitCylinder 1 y = digit 2 (y 2) := by ext x; simp [digitCylinder, digit]
      rw [he, invariant_digit_mass μ hX hT]
      simp [weight, hy.2.1]
    · simpa [Finset.prod_range_succ] using invariant_prefix_two μ hX hT y hy
    · rw [invariant_prefix_step μ hX hT y hy (n + 2) (by omega),
        ih (n + 2) (by omega)]
      simp only [Finset.prod_range_succ]

private lemma restricted_prefix (n : ℕ) (x y : ℕ → Bool)
    (hx : x ∈ zeckAdic) (hy : y ∈ zeckAdic) :
    (Finset.range (n + 2)).restrict y = (Finset.range (n + 2)).restrict x ↔
      y ∈ digitCylinder n x := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i + 2, Finset.mem_range.mpr (by omega)⟩
  · intro h
    funext i
    change y i = x i
    have hi : (i : ℕ) < n + 2 := Finset.mem_range.mp i.property
    by_cases h0 : (i : ℕ) = 0
    · simpa only [h0] using hy.1.trans hx.1.symm
    by_cases h1 : (i : ℕ) = 1
    · simpa only [h1] using hy.2.1.trans hx.2.1.symm
    have hi2 : 2 ≤ (i : ℕ) := by omega
    simpa only [Nat.sub_add_cancel hi2] using h ((i : ℕ) - 2) (by omega)

private lemma measures_eq_of_prefix (ρ μ : Measure (ℕ → Bool))
    [IsFiniteMeasure ρ] [IsFiniteMeasure μ]
    (hρ : ∀ᵐ x ∂ρ, x ∈ zeckAdic) (hμ : ∀ᵐ x ∂μ, x ∈ zeckAdic)
    (hmass : ∀ (n : ℕ) (y : ℕ → Bool), y ∈ zeckAdic →
      ρ (digitCylinder n y) = μ (digitCylinder n y)) : ρ = μ := by
  classical
  have hblocks (n : ℕ) :
      ρ.map (Finset.range (n + 2)).restrict = μ.map (Finset.range (n + 2)).restrict := by
    apply Measure.ext_of_singleton
    intro word
    rw [Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _),
      Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _)]
    by_cases hw : ∃ x ∈ zeckAdic, (Finset.range (n + 2)).restrict x = word
    · obtain ⟨x, hx, rfl⟩ := hw
      have heρ : (Finset.restrict (π := fun _ : ℕ => Bool) (Finset.range (n + 2)))
          ⁻¹' {(Finset.range (n + 2)).restrict x} =ᵐ[ρ] digitCylinder n x := by
        filter_upwards [hρ] with y hy
        exact restricted_prefix n x y hx hy
      have heμ : (Finset.restrict (π := fun _ : ℕ => Bool) (Finset.range (n + 2)))
          ⁻¹' {(Finset.range (n + 2)).restrict x} =ᵐ[μ] digitCylinder n x := by
        filter_upwards [hμ] with y hy
        exact restricted_prefix n x y hx hy
      exact (measure_congr heρ).trans ((hmass n x hx).trans (measure_congr heμ).symm)
    · have heρ : (Finset.restrict (π := fun _ : ℕ => Bool) (Finset.range (n + 2)))
          ⁻¹' {word} =ᵐ[ρ] ∅ := by
        filter_upwards [hρ] with x hx
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun h => hw ⟨x, hx, h⟩
      have heμ : (Finset.restrict (π := fun _ : ℕ => Bool) (Finset.range (n + 2)))
          ⁻¹' {word} =ᵐ[μ] ∅ := by
        filter_upwards [hμ] with x hx
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun h => hw ⟨x, hx, h⟩
      simp only [measure_congr heρ, measure_congr heμ, measure_empty]
  refine IsProjectiveLimit.unique (P := fun I : Finset ℕ => μ.map I.restrict) ?_ (fun _ => rfl)
  intro I
  let n := I.sup id
  have hI : I ⊆ Finset.range (n + 2) := by
    intro i hi
    exact Finset.mem_range.mpr (by
      have hle : i ≤ n := Finset.le_sup (f := id) hi
      omega)
  have he : (I.restrict : (ℕ → Bool) → (I → Bool)) =
      Finset.restrict₂ hI ∘ (Finset.range (n + 2)).restrict := rfl
  change ρ.map I.restrict = μ.map I.restrict
  rw [he, ← Measure.map_map (Finset.measurable_restrict₂ hI) (Finset.measurable_restrict _),
    ← Measure.map_map (Finset.measurable_restrict₂ hI) (Finset.measurable_restrict _), hblocks]

/-- **The Zeckendorf Markov chain has the invariant law.** Let $\mathbb{X}$ be the set of
Zeckendorf-adic integers: the digit sequences $x \in \{0, 1\}^{\mathbb{N}}$ with $x_0 = x_1 = 0$
and no two consecutive digits equal to $1$. Let $\mu$ be a probability measure on
$\{0, 1\}^{\mathbb{N}}$ with $\mu(\mathbb{X}^c) = 0$ that is preserved by the odometer $T$. Let
$(\Omega, \nu)$ be a probability space and let $(U_n)_{n \ge 0}$ be independent measurable real
random variables on $\Omega$, each uniformly distributed on $[0, 1]$. Then the law under $\nu$ of
the digit sequence $\omega \mapsto (y_j(\omega))_{j \in \mathbb{N}}$ of the Zeckendorf Markov chain
driven by $(U_n(\omega))_{n \ge 0}$ is $\mu$.

The paper indexes the uniform variables from $2$, writing $U_{n+2}$ for the $U_n$ here; the
measure $\mu$ is the paper's $\mathbb{P}$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Lemma 20 (`jis-2024-24.3.2-lem-20`). -/
public theorem zeckMarkovPath_law (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) {Ω : Type*}
    [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (U : ℕ → Ω → ℝ)
    (hU : ∀ j, Measurable (U j)) (hind : ProbabilityTheory.iIndepFun U ν)
    (hunif : ∀ j, ν.map (U j) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ν.map (fun ω => zeckMarkovPath fun j => U j ω) = μ
    := by
  have hm : Measurable (fun ω => zeckMarkovPath fun j => U j ω) :=
    path_measurable.comp (Measurable.of_eval hU)
  have mX : MeasurableSet zeckAdic := by
    simp only [zeckAdic, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
    exact (measurable_digit 0 false).inter ((measurable_digit 1 false).inter
      (MeasurableSet.iInter fun i =>
        (measurable_digit i false).union (measurable_digit (i + 1) false)))
  have hρ : ∀ᵐ x ∂ν.map (fun ω => zeckMarkovPath fun j => U j ω), x ∈ zeckAdic :=
    (ae_map_iff hm.aemeasurable mX).mpr (Filter.Eventually.of_forall fun ω => path_admissible _)
  apply measures_eq_of_prefix _ μ hρ (ae_iff.mpr hX)
  intro n y hy
  rw [Measure.map_apply hm (measurable_prefix n y)]
  have hp := path_prefix_mass ν U hU hind hunif y hy n
  have hi := invariant_prefix_mass μ hX hT y hy n
  have hh := (ENNReal.toReal_eq_toReal_iff _ _).mp (hp.trans hi.symm)
  rcases hh with h | ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact False.elim ((measure_ne_top μ _) h)
  · exact False.elim ((measure_ne_top ν _) h)

end

end MetaMathlibExt
