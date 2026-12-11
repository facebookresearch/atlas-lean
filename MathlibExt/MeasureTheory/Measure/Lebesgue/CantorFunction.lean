/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import MathlibExt.MeasureTheory.Measure.VitaliNonmeasurable

/-!
# The Cantor set and the Cantor function

The Cantor ternary set `cantorSet` is defined in Mathlib as the intersection of the sets
`preCantorSet n`, where `preCantorSet 0 = [0, 1]` and `preCantorSet (n + 1)` is the union of the
images of `preCantorSet n` under `x ↦ x / 3` and `x ↦ (2 + x) / 3`. This file proves properties of
the Cantor set and defines the Cantor function.

## Main results

* `volume_cantorSet`: the Cantor set has Lebesgue measure zero.
* `subsingleton_of_ordConnected_of_subset_cantorSet`: the Cantor set contains no interval with
  more than one point.
* `cantorFunction`: the Cantor function, computed from ternary digits.
  `cantorFunction_ofDigits_of_ne_one` and `cantorFunction_ofDigits_of_eq_one` give its value for
  every ternary expansion, including when a point has two expansions.
* `continuous_cantorFunction`, `monotone_cantorFunction`, `image_cantorFunction_Icc`,
  `image_cantorFunction_cantorSet`: the Cantor function is continuous, increasing, maps `[0, 1]`
  onto `[0, 1]` and maps the Cantor set onto `[0, 1]`.
* `not_countable_cantorSet`: the Cantor set is uncountable.
* `exists_null_image_cantorFunction_not_nullMeasurableSet`: the Cantor function maps some
  Lebesgue null set onto a set that is not Lebesgue measurable.

## Implementation notes

The properties of the Cantor function are proved through an auxiliary function, the uniform limit
of the iterates of the self-similarity operator `cantorT`, which is shown to agree with
`cantorFunction`.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

/-! ### The Cantor set has measure zero -/

private lemma volume_preCantorSet_le (n : ℕ) :
    volume (preCantorSet n) ≤ (2 / 3 : ENNReal) ^ n := by
  induction n with
  | zero => simp [Real.volume_Icc]
  | succ n ih =>
    rw [preCantorSet_succ]
    have h1 : (fun x : ℝ ↦ x / 3) '' preCantorSet n =
        AffineMap.homothety (0 : ℝ) (1 / 3 : ℝ) '' preCantorSet n := by
      congr 1
      funext x
      simp only [AffineMap.homothety_apply, vsub_eq_sub, sub_zero, smul_eq_mul, vadd_eq_add,
        add_zero]
      ring
    have h2 : (fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n =
        AffineMap.homothety (1 : ℝ) (1 / 3 : ℝ) '' preCantorSet n := by
      congr 1
      funext x
      simp only [AffineMap.homothety_apply, vsub_eq_sub, smul_eq_mul, vadd_eq_add]
      ring
    have h3 : ENNReal.ofReal |(1 / 3 : ℝ) ^ Module.finrank ℝ ℝ| = 1 / 3 := by
      rw [Module.finrank_self, pow_one, abs_of_pos (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    calc volume ((fun x : ℝ ↦ x / 3) '' preCantorSet n ∪
          (fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n)
        ≤ volume ((fun x : ℝ ↦ x / 3) '' preCantorSet n) +
          volume ((fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n) := measure_union_le _ _
      _ = (1 / 3 + 1 / 3) * volume (preCantorSet n) := by
          rw [h1, h2, Measure.addHaar_image_homothety, Measure.addHaar_image_homothety, h3,
            add_mul]
      _ ≤ (2 / 3) * (2 / 3 : ENNReal) ^ n := by
          rw [ENNReal.div_add_div_same, one_add_one_eq_two]
          gcongr
      _ = (2 / 3 : ENNReal) ^ (n + 1) := (pow_succ' _ _).symm

/-- **The Cantor set has Lebesgue measure zero.** Let $C = \bigcap_{n \ge 0} C_n \subseteq
\mathbb{R}$ be the Cantor ternary set, where $C_0 = [0, 1]$ and
$C_{n+1} = \{x/3 : x \in C_n\} \cup \{(2 + x)/3 : x \in C_n\}$. Then the Lebesgue measure of
$C$ is $0$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/. -/
theorem volume_cantorSet : volume cantorSet = 0 := by
  refine le_antisymm ?_ bot_le
  have hlt : (2 / 3 : ENNReal) < 1 := by
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  exact ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) fun n ↦
    (measure_mono (iInter_subset _ n)).trans (volume_preCantorSet_le n)

/-- **The Cantor set contains no nontrivial interval.** Let $C = \bigcap_{n \ge 0} C_n$ be the
Cantor ternary set, where $C_0 = [0, 1]$ and
$C_{n+1} = \{x/3 : x \in C_n\} \cup \{(2 + x)/3 : x \in C_n\}$. If $I \subseteq \mathbb{R}$ is
an interval (a set containing every real number that lies between two of its elements; the empty
set, single points and unbounded intervals included) and $I \subseteq C$, then $I$ has at most one
element.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/. -/
theorem subsingleton_of_ordConnected_of_subset_cantorSet {s : Set ℝ} (hs : s.OrdConnected)
    (hC : s ⊆ cantorSet) : s.Subsingleton := by
  have key : ∀ x ∈ s, ∀ y ∈ s, ¬ x < y := by
    intro x hx y hy hxy
    have h0 : volume (Icc x y) = 0 := measure_mono_null ((hs.out hx hy).trans hC) volume_cantorSet
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
    linarith
  intro x hx y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key x hx y hy h
  · exact key y hy x hx h

/-! ### An auxiliary construction of the Cantor function by self-similarity -/

/-- The self-similarity operator whose fixed point is the Cantor function. -/
private noncomputable def cantorT (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then f (3 * x) / 2 else if x ≤ 2 / 3 then 1 / 2 else (1 + f (3 * x - 2)) / 2

/-- The iterates of `cantorT`, starting from the clamp of the identity to `[0, 1]`. -/
private noncomputable def cantorApprox : ℕ → ℝ → ℝ
  | 0 => fun x ↦ max 0 (min x 1)
  | n + 1 => cantorT (cantorApprox n)

/-- The properties preserved by `cantorT`. -/
private structure CantorGood (f : ℝ → ℝ) : Prop where
  mono : Monotone f
  cont : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1
  eq_zero : ∀ x ≤ 0, f x = 0
  eq_one : ∀ x, 1 ≤ x → f x = 1

private lemma CantorGood.cantorT {f : ℝ → ℝ} (hf : CantorGood f) : CantorGood (cantorT f) where
  mono := by
    intro x y hxy
    have h1 := hf.mono (show 3 * x ≤ 3 * y by linarith)
    have h2 := hf.mono (show 3 * x - 2 ≤ 3 * y - 2 by linarith)
    have := hf.nonneg (3 * x - 2)
    have := hf.nonneg (3 * y - 2)
    have := hf.le_one (3 * x)
    have := hf.le_one (3 * y)
    simp only [_root_.cantorT]
    split_ifs <;> linarith
  cont := by
    have h0 := hf.eq_zero 0 le_rfl
    have h1 := hf.eq_one 1 le_rfl
    refine Continuous.if_le ((hf.cont.comp (continuous_const.mul continuous_id)).div_const _)
      (Continuous.if_le continuous_const
        ((continuous_const.add (hf.cont.comp
          ((continuous_const.mul continuous_id).sub continuous_const))).div_const _)
        continuous_id continuous_const ?_) continuous_id continuous_const ?_
    · intro x hx
      have hx' : x = 2 / 3 := hx
      subst hx'
      norm_num [h0]
    · intro x hx
      have hx' : x = 1 / 3 := hx
      subst hx'
      norm_num [h1]
  nonneg := by
    intro x
    have := hf.nonneg (3 * x)
    have := hf.nonneg (3 * x - 2)
    simp only [_root_.cantorT]
    split_ifs <;> linarith
  le_one := by
    intro x
    have := hf.le_one (3 * x)
    have := hf.le_one (3 * x - 2)
    simp only [_root_.cantorT]
    split_ifs <;> linarith
  eq_zero := by
    intro x hx
    have := hf.eq_zero (3 * x) (by linarith)
    simp only [_root_.cantorT]
    rw [ite_eq_left (by linarith), this]
    norm_num
  eq_one := by
    intro x hx
    have := hf.eq_one (3 * x - 2) (by linarith)
    simp only [_root_.cantorT]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), this]
    norm_num

private lemma cantorApprox_good (n : ℕ) : CantorGood (cantorApprox n) := by
  induction n with
  | zero =>
    exact
      { mono := fun x y hxy ↦ max_le_max le_rfl (min_le_min hxy le_rfl)
        cont := by
          change Continuous fun x : ℝ ↦ max 0 (min x 1)
          fun_prop
        nonneg := fun x ↦ le_max_left _ _
        le_one := fun x ↦ max_le zero_le_one (min_le_right _ _)
        eq_zero := fun x hx ↦ by
          change max 0 (min x 1) = 0
          rw [max_eq_left (by simp [hx])]
        eq_one := fun x hx ↦ by
          change max 0 (min x 1) = 1
          rw [min_eq_right hx, max_eq_right zero_le_one] }
  | succ n ih => exact ih.cantorT

private lemma abs_cantorT_sub_le {f g : ℝ → ℝ} {c : ℝ} (h : ∀ x, |f x - g x| ≤ c) (x : ℝ) :
    |cantorT f x - cantorT g x| ≤ c / 2 := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0)
  have h1 := abs_le.mp (h (3 * x))
  have h2 := abs_le.mp (h (3 * x - 2))
  simp only [cantorT]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma abs_cantorApprox_succ_sub_le (n : ℕ) (x : ℝ) :
    |cantorApprox (n + 1) x - cantorApprox n x| ≤ 1 / 2 ^ n := by
  induction n generalizing x with
  | zero =>
    have := (cantorApprox_good 1).nonneg x
    have := (cantorApprox_good 1).le_one x
    have := (cantorApprox_good 0).nonneg x
    have := (cantorApprox_good 0).le_one x
    rw [abs_le]
    constructor <;> norm_num <;> linarith
  | succ n ih =>
    have := abs_cantorT_sub_le ih x
    rw [pow_succ, ← div_div]
    exact this

private lemma cauchySeq_cantorApprox (x : ℝ) : CauchySeq fun n ↦ cantorApprox n x :=
  cauchySeq_of_le_geometric_two (C := 2) fun n ↦ by
    rw [Real.dist_eq, abs_sub_comm]
    convert abs_cantorApprox_succ_sub_le n x using 1
    ring

/-- The limit of the iterates `cantorApprox n`. -/
private noncomputable def cantorLim (x : ℝ) : ℝ := limUnder atTop fun n ↦ cantorApprox n x

private lemma tendsto_cantorApprox (x : ℝ) :
    Tendsto (fun n ↦ cantorApprox n x) atTop (𝓝 (cantorLim x)) :=
  (cauchySeq_cantorApprox x).tendsto_limUnder

private lemma dist_cantorApprox_cantorLim_le (n : ℕ) (x : ℝ) :
    dist (cantorApprox n x) (cantorLim x) ≤ 2 / 2 ^ n :=
  dist_le_of_le_geometric_two_of_tendsto (C := 2) (fun n ↦ by
    rw [Real.dist_eq, abs_sub_comm]
    convert abs_cantorApprox_succ_sub_le n x using 1
    ring) (tendsto_cantorApprox x) n

private lemma continuous_cantorLim : Continuous cantorLim := by
  refine TendstoUniformly.continuous (F := cantorApprox) (p := atTop) ?_
    (Eventually.of_forall fun n ↦ (cantorApprox_good n).cont).frequently
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x
  rw [dist_comm]
  exact (dist_cantorApprox_cantorLim_le n x).trans_lt hn

private lemma monotone_cantorLim : Monotone cantorLim := fun x y hxy ↦
  le_of_tendsto_of_tendsto' (tendsto_cantorApprox x) (tendsto_cantorApprox y) fun n ↦
    (cantorApprox_good n).mono hxy

private lemma cantorLim_nonneg (x : ℝ) : 0 ≤ cantorLim x :=
  ge_of_tendsto' (tendsto_cantorApprox x) fun n ↦ (cantorApprox_good n).nonneg x

private lemma cantorLim_le_one (x : ℝ) : cantorLim x ≤ 1 :=
  le_of_tendsto' (tendsto_cantorApprox x) fun n ↦ (cantorApprox_good n).le_one x

private lemma cantorLim_eq_zero {x : ℝ} (hx : x ≤ 0) : cantorLim x = 0 := by
  have h := tendsto_cantorApprox x
  have : (fun n ↦ cantorApprox n x) = fun _ ↦ 0 :=
    funext fun n ↦ (cantorApprox_good n).eq_zero x hx
  rw [this] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private lemma cantorLim_eq_one {x : ℝ} (hx : 1 ≤ x) : cantorLim x = 1 := by
  have h := tendsto_cantorApprox x
  have : (fun n ↦ cantorApprox n x) = fun _ ↦ 1 :=
    funext fun n ↦ (cantorApprox_good n).eq_one x hx
  rw [this] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private lemma cantorLim_eq_cantorT (x : ℝ) : cantorLim x = cantorT cantorLim x := by
  have h1 : Tendsto (fun n ↦ cantorApprox (n + 1) x) atTop (𝓝 (cantorLim x)) :=
    (tendsto_cantorApprox x).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n ↦ cantorApprox (n + 1) x) atTop (𝓝 (cantorT cantorLim x)) := by
    simp only [cantorApprox, cantorT]
    split_ifs
    · exact (tendsto_cantorApprox _).div_const _
    · exact tendsto_const_nhds
    · exact ((tendsto_cantorApprox _).const_add _).div_const _
  exact tendsto_nhds_unique h1 h2

private lemma cantorLim_div_three {x : ℝ} (hx : x ≤ 1) : cantorLim (x / 3) = cantorLim x / 2 := by
  rw [cantorLim_eq_cantorT, cantorT, ite_eq_left (by linarith)]
  congr 2
  ring

private lemma cantorLim_two_add_div_three {x : ℝ} (hx : 0 ≤ x) :
    cantorLim ((2 + x) / 3) = (1 + cantorLim x) / 2 := by
  rw [cantorLim_eq_cantorT, cantorT, ite_eq_right (by linarith)]
  split_ifs with h
  · have hx0 : x = 0 := by linarith
    subst hx0
    rw [cantorLim_eq_zero le_rfl]
    norm_num
  · congr 3
    ring

private lemma cantorLim_of_mem_Icc {x : ℝ} (h1 : 1 / 3 ≤ x) (h2 : x ≤ 2 / 3) :
    cantorLim x = 1 / 2 := by
  rw [cantorLim_eq_cantorT, cantorT]
  split_ifs with h
  · have hx : x = 1 / 3 := le_antisymm h h1
    subst hx
    rw [show 3 * (1 / 3 : ℝ) = 1 by norm_num, cantorLim_eq_one le_rfl]
  · rfl

/-! ### Values of the auxiliary function on base-3 expansions -/

private lemma fin_three_cases (a : Fin 3) (h : a ≠ 1) : a = 0 ∨ a = 2 := by
  fin_cases a <;> simp_all

/-- Splitting off the first digit of a base-`b` expansion. -/
private lemma ofDigits_eq_first_add {b : ℕ} (a : ℕ → Fin b) :
    Real.ofDigits a = ((a 0 : ℕ) + Real.ofDigits fun i ↦ a (i + 1)) / b := by
  rw [Real.ofDigits_eq_sum_add_ofDigits a 1]
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, zero_add, pow_one]
  ring

/-- The binary digits obtained by halving base-3 digits. -/
private def halfDigits (a : ℕ → Fin 3) : ℕ → Fin 2 := fun i ↦ ⟨(a i : ℕ) / 2, by omega⟩

private lemma cantorLim_ofDigits_aux (n : ℕ) :
    ∀ a : ℕ → Fin 3, (∀ i, a i ≠ 1) →
      |cantorLim (Real.ofDigits a) - Real.ofDigits (halfDigits a)| ≤ 1 / 2 ^ n := by
  induction n with
  | zero =>
    intro a _
    have := cantorLim_nonneg (Real.ofDigits a)
    have := cantorLim_le_one (Real.ofDigits a)
    have := Real.ofDigits_nonneg (halfDigits a)
    have := Real.ofDigits_le_one (halfDigits a)
    rw [abs_le]
    constructor <;> norm_num <;> linarith
  | succ n ih =>
    intro a ha
    have ih' := ih (fun i ↦ a (i + 1)) fun i ↦ ha (i + 1)
    have hx0 := Real.ofDigits_nonneg fun i ↦ a (i + 1)
    have hx1 := Real.ofDigits_le_one fun i ↦ a (i + 1)
    rw [ofDigits_eq_first_add a, ofDigits_eq_first_add (halfDigits a)]
    have hshift : (fun i ↦ halfDigits a (i + 1)) = halfDigits fun i ↦ a (i + 1) := rfl
    rw [hshift]
    rcases fin_three_cases (a 0) (ha 0) with h | h
    · have e1 : ((a 0 : ℕ) + Real.ofDigits fun i ↦ a (i + 1)) / ((3 : ℕ) : ℝ) =
          (Real.ofDigits fun i ↦ a (i + 1)) / 3 := by simp [h]
      have e2 : ((halfDigits a 0 : ℕ) : ℝ) = 0 := by simp [halfDigits, h]
      rw [e1, cantorLim_div_three hx1, e2]
      rw [show cantorLim (Real.ofDigits fun i ↦ a (i + 1)) / 2 -
          (0 + Real.ofDigits (halfDigits fun i ↦ a (i + 1))) / ((2 : ℕ) : ℝ) =
          (cantorLim (Real.ofDigits fun i ↦ a (i + 1)) -
            Real.ofDigits (halfDigits fun i ↦ a (i + 1))) / 2 by push_cast; ring,
        abs_div, abs_two, pow_succ, ← div_div]
      gcongr
    · have e1 : ((a 0 : ℕ) + Real.ofDigits fun i ↦ a (i + 1)) / ((3 : ℕ) : ℝ) =
          (2 + Real.ofDigits fun i ↦ a (i + 1)) / 3 := by simp [h]
      have e2 : ((halfDigits a 0 : ℕ) : ℝ) = 1 := by simp [halfDigits, h]
      rw [e1, cantorLim_two_add_div_three hx0, e2]
      rw [show (1 + cantorLim (Real.ofDigits fun i ↦ a (i + 1))) / 2 -
          (1 + Real.ofDigits (halfDigits fun i ↦ a (i + 1))) / ((2 : ℕ) : ℝ) =
          (cantorLim (Real.ofDigits fun i ↦ a (i + 1)) -
            Real.ofDigits (halfDigits fun i ↦ a (i + 1))) / 2 by push_cast; ring,
        abs_div, abs_two, pow_succ, ← div_div]
      gcongr

private lemma cantorLim_ofDigits_of_ne_one {a : ℕ → Fin 3} (ha : ∀ i, a i ≠ 1) :
    cantorLim (Real.ofDigits a) = Real.ofDigits (halfDigits a) := by
  have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h0 : |cantorLim (Real.ofDigits a) - Real.ofDigits (halfDigits a)| ≤ 0 :=
    ge_of_tendsto' ht fun n ↦ cantorLim_ofDigits_aux n a ha
  linarith [abs_nonneg (cantorLim (Real.ofDigits a) - Real.ofDigits (halfDigits a)),
    abs_le.mp h0]

private lemma ofDigits_halfDigits_eq_tsum {a : ℕ → Fin 3} (ha : ∀ i, a i ≠ 1) :
    Real.ofDigits (halfDigits a) = ∑' i, ((a i : ℕ) / 2 : ℝ) / 2 ^ (i + 1) := by
  rw [Real.ofDigits]
  refine tsum_congr fun i ↦ ?_
  rw [Real.ofDigitsTerm, div_eq_mul_inv]
  congr 1
  rcases fin_three_cases (a i) (ha i) with h | h <;> simp [halfDigits, h]

private lemma cantorLim_ofDigits_of_eq_one (n : ℕ) :
    ∀ a : ℕ → Fin 3, a n = 1 → (∀ i < n, a i ≠ 1) →
      cantorLim (Real.ofDigits a) =
        ∑ i ∈ Finset.range n, ((a i : ℕ) / 2 : ℝ) / 2 ^ (i + 1) + 1 / 2 ^ (n + 1) := by
  induction n with
  | zero =>
    intro a h0 _
    have hx0 := Real.ofDigits_nonneg fun i ↦ a (i + 1)
    have hx1 := Real.ofDigits_le_one fun i ↦ a (i + 1)
    rw [ofDigits_eq_first_add a, h0]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_one]
    exact cantorLim_of_mem_Icc (by linarith) (by linarith)
  | succ n ih =>
    intro a hn hlt
    have ih' := ih (fun i ↦ a (i + 1)) hn fun i hi ↦ hlt (i + 1) (by omega)
    have hx0 := Real.ofDigits_nonneg fun i ↦ a (i + 1)
    have hx1 := Real.ofDigits_le_one fun i ↦ a (i + 1)
    rw [ofDigits_eq_first_add a, Finset.sum_range_succ']
    have hsum : ∑ i ∈ Finset.range n, ((a (i + 1) : ℕ) / 2 : ℝ) / 2 ^ (i + 1 + 1) =
        (∑ i ∈ Finset.range n, ((a (i + 1) : ℕ) / 2 : ℝ) / 2 ^ (i + 1)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hsum]
    rcases fin_three_cases (a 0) (hlt 0 (by omega)) with h | h
    · have e1 : ((a 0 : ℕ) + Real.ofDigits fun i ↦ a (i + 1)) / ((3 : ℕ) : ℝ) =
          (Real.ofDigits fun i ↦ a (i + 1)) / 3 := by simp [h]
      rw [e1, cantorLim_div_three hx1, ih', h]
      simp only [Fin.val_zero, Nat.cast_zero, zero_div, add_zero, pow_succ]
      ring
    · have e1 : ((a 0 : ℕ) + Real.ofDigits fun i ↦ a (i + 1)) / ((3 : ℕ) : ℝ) =
          (2 + Real.ofDigits fun i ↦ a (i + 1)) / 3 := by simp [h]
      rw [e1, cantorLim_two_add_div_three hx0, ih', h]
      simp only [Fin.val_two, Nat.cast_ofNat, pow_succ]
      ring

/-! ### The Cantor function -/

/-- **Cantor function.** The Cantor function $\Lambda : \mathbb{R} \to \mathbb{R}$ is $0$ on
$(-\infty, 0)$ and $1$ on $[1, \infty)$. For $0 \le x < 1$, write $x = 0.d_0 d_1 d_2 \ldots$ in
base $3$ with the digits $d_i = \lfloor 3^{i+1} x \rfloor \bmod 3 \in \{0, 1, 2\}$, and set
$$\Lambda(x) = \sum_{i \ge 0} c_i \, 2^{-(i+1)},$$
where $c_i = 1$ if $d_i \ne 0$ and none of $d_0, \ldots, d_{i-1}$ equals $1$, and $c_i = 0$
otherwise. In words: truncate the base-3 expansion after its first digit $1$ (if any), replace
every remaining digit $2$ by $1$, and read the resulting string in base $2$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/.
For the digit rule on the unit interval, see Eric W. Weisstein, [“Cantor
Function”](https://mathworld.wolfram.com/CantorFunction.html), opening paragraph. -/
noncomputable def cantorFunction (x : ℝ) : ℝ :=
  if x < 0 then 0 else if 1 ≤ x then 1 else
    ∑' i, (if Real.digits x 3 i ≠ 0 ∧ ∀ j < i, Real.digits x 3 j ≠ 1 then 1 else 0) /
      (2 : ℝ) ^ (i + 1)

private lemma cantorFunction_eq_cantorLim : cantorFunction = cantorLim := by
  funext x
  rw [cantorFunction]
  split_ifs with h0 h1
  · exact (cantorLim_eq_zero h0.le).symm
  · exact (cantorLim_eq_one h1).symm
  · push Not at h0 h1
    set d := Real.digits x 3 with hd
    have hx : Real.ofDigits d = x := Real.ofDigits_digits (by norm_num) ⟨h0, h1⟩
    rw [← hx]
    by_cases hex : ∃ N, d N = 1
    · classical
      set N := Nat.find hex with hN
      have hdN : d N = 1 := Nat.find_spec hex
      have hlt : ∀ i < N, d i ≠ 1 := fun i hi ↦ Nat.find_min hex hi
      rw [cantorLim_ofDigits_of_eq_one N d hdN hlt]
      rw [tsum_eq_sum (s := Finset.range (N + 1)) fun i hi ↦ ?_]
      · rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_range.mp hi
          congr 1
          rcases fin_three_cases (d i) (hlt i hi') with h | h
          · simp [h]
          · rw [ite_eq_left ⟨by simp [h], fun j hj ↦ hlt j (by omega)⟩, h]
            simp
        · rw [ite_eq_left ⟨by simp [hdN], hlt⟩]
      · have hi' : N < i := by simpa using hi
        rw [ite_eq_right (fun h ↦ h.2 N hi' hdN), zero_div]
    · push Not at hex
      rw [cantorLim_ofDigits_of_ne_one hex, ofDigits_halfDigits_eq_tsum hex]
      refine tsum_congr fun i ↦ ?_
      congr 1
      rcases fin_three_cases (d i) (hex i) with h | h
      · simp [h]
      · rw [ite_eq_left ⟨by simp [h], fun j _ ↦ hex j⟩, h]
        simp

/-- **The Cantor function on base-3 expansions with digits $0$ and $2$.** Let
$a_0, a_1, a_2, \ldots \in \{0, 2\}$ and $x = \sum_{i \ge 0} a_i \, 3^{-(i+1)}$, the number
$0.a_0 a_1 a_2 \ldots$ in base $3$. Then the Cantor function $\Lambda$ satisfies
$$\Lambda(x) = \sum_{i \ge 0} \frac{a_i}{2} \, 2^{-(i+1)},$$
that is, $\Lambda(x)$ is obtained by replacing every digit $2$ by $1$ and reading the string in
base $2$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/.
For the digit rule on the unit interval, see Eric W. Weisstein, [“Cantor
Function”](https://mathworld.wolfram.com/CantorFunction.html), opening paragraph. -/
theorem cantorFunction_ofDigits_of_ne_one {a : ℕ → Fin 3} (ha : ∀ i, a i ≠ 1) :
    cantorFunction (Real.ofDigits a) = ∑' i, ((a i : ℕ) / 2 : ℝ) / 2 ^ (i + 1) := by
  rw [cantorFunction_eq_cantorLim, cantorLim_ofDigits_of_ne_one ha,
    ofDigits_halfDigits_eq_tsum ha]

/-- **The Cantor function on base-3 expansions containing a digit $1$.** Let
$a_0, a_1, a_2, \ldots \in \{0, 1, 2\}$ and $n \ge 0$ be such that $a_n = 1$ and
$a_i \in \{0, 2\}$ for every $i < n$, and let $x = \sum_{i \ge 0} a_i \, 3^{-(i+1)}$, the number
$0.a_0 a_1 a_2 \ldots$ in base $3$. Then the Cantor function $\Lambda$ satisfies
$$\Lambda(x) = \sum_{i=0}^{n-1} \frac{a_i}{2} \, 2^{-(i+1)} + 2^{-(n+1)},$$
that is, $\Lambda(x)$ is obtained by truncating the expansion after its first digit $1$, replacing
every earlier digit $2$ by $1$ and reading the string in base $2$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/.
For the digit rule on the unit interval, see Eric W. Weisstein, [“Cantor
Function”](https://mathworld.wolfram.com/CantorFunction.html), opening paragraph. -/
theorem cantorFunction_ofDigits_of_eq_one {a : ℕ → Fin 3} {n : ℕ} (hn : a n = 1)
    (hlt : ∀ i < n, a i ≠ 1) :
    cantorFunction (Real.ofDigits a) =
      ∑ i ∈ Finset.range n, ((a i : ℕ) / 2 : ℝ) / 2 ^ (i + 1) + 1 / 2 ^ (n + 1) := by
  rw [cantorFunction_eq_cantorLim]
  exact cantorLim_ofDigits_of_eq_one n a hn hlt

/-- **The Cantor function is continuous.** The Cantor function $\Lambda$ is continuous on
$\mathbb{R}$; in particular its restriction $\Lambda : [0, 1] \to [0, 1]$ is continuous.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/.
For the unit-interval statement, see Robert Gardner, [Real Analysis I,
§2.7](https://faculty.etsu.edu/gardnerr/5210/notes/2-7.pdf), Proposition 2.20, p. 4. -/
theorem continuous_cantorFunction : Continuous cantorFunction := by
  rw [cantorFunction_eq_cantorLim]
  exact continuous_cantorLim

/-- **The Cantor function is increasing.** For all real $x \le y$, the Cantor function satisfies
$\Lambda(x) \le \Lambda(y)$; in particular $\Lambda$ is increasing on $[0, 1]$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/.
For the unit-interval statement, see Robert Gardner, [Real Analysis I,
§2.7](https://faculty.etsu.edu/gardnerr/5210/notes/2-7.pdf), Proposition 2.20, p. 4. -/
theorem monotone_cantorFunction : Monotone cantorFunction := by
  rw [cantorFunction_eq_cantorLim]
  exact monotone_cantorLim

/-- **The Cantor function maps $[0, 1]$ onto $[0, 1]$.** The image of $[0, 1]$ under the Cantor
function $\Lambda$ is $[0, 1]$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/.
For the unit-interval statement, see Robert Gardner, [Real Analysis I,
§2.7](https://faculty.etsu.edu/gardnerr/5210/notes/2-7.pdf), Proposition 2.20, p. 4. -/
theorem image_cantorFunction_Icc : cantorFunction '' Icc 0 1 = Icc 0 1 := by
  rw [cantorFunction_eq_cantorLim]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨cantorLim_nonneg x, cantorLim_le_one x⟩
  · have h := intermediate_value_Icc (zero_le_one' ℝ) continuous_cantorLim.continuousOn
    rwa [cantorLim_eq_zero le_rfl, cantorLim_eq_one le_rfl] at h

/-- **The Cantor function maps the Cantor set onto $[0, 1]$.** Let $C = \bigcap_{n \ge 0} C_n$
be the Cantor ternary set, where $C_0 = [0, 1]$ and
$C_{n+1} = \{x/3 : x \in C_n\} \cup \{(2 + x)/3 : x \in C_n\}$. The image of $C$ under the
Cantor function $\Lambda$ is $[0, 1]$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/. -/
theorem image_cantorFunction_cantorSet : cantorFunction '' cantorSet = Icc 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rw [← image_cantorFunction_Icc]
    exact image_mono cantorSet_subset_unitInterval
  · intro y hy
    obtain ⟨e, -, rfl⟩ := Real.ofDigits_SurjOn (b := 2) one_lt_two hy
    let a : ℕ → Fin 3 := fun i ↦ ⟨2 * (e i : ℕ), by omega⟩
    have ha : ∀ i, a i ≠ 1 := fun i h ↦ by
      have := congrArg Fin.val h
      simp [a] at this
    refine ⟨Real.ofDigits a, ofDigits_zero_two_sequence_mem_cantorSet ha, ?_⟩
    rw [cantorFunction_eq_cantorLim, cantorLim_ofDigits_of_ne_one ha]
    congr 1
    funext i
    ext
    simp [halfDigits, a]

/-- **The Cantor set is uncountable.** Let $C = \bigcap_{n \ge 0} C_n$ be the Cantor ternary
set, where $C_0 = [0, 1]$ and $C_{n+1} = \{x/3 : x \in C_n\} \cup \{(2 + x)/3 : x \in C_n\}$.
Then $C$ is not countable.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/. -/
theorem not_countable_cantorSet : ¬ cantorSet.Countable := by
  intro h
  have h1 := (h.image cantorFunction).measure_zero volume
  rw [image_cantorFunction_cantorSet, Real.volume_Icc] at h1
  norm_num at h1

private lemma exists_subset_Icc_not_nullMeasurableSet :
    ∃ E ⊆ Icc (0 : ℝ) 1, ¬ NullMeasurableSet E volume := by
  obtain ⟨s, hs⟩ := MeasureTheory.vitali_nonmeasurable
  by_contra! H
  apply hs
  have hpieces : ∀ k : ℤ, NullMeasurableSet (s ∩ Icc (k : ℝ) (k + 1)) volume := by
    intro k
    have hE : (fun y ↦ y + (k : ℝ)) ⁻¹' (s ∩ Icc (k : ℝ) (k + 1)) ⊆ Icc 0 1 := by
      intro y hy
      simp only [mem_preimage, mem_inter_iff, mem_Icc] at hy
      constructor <;> linarith [hy.2.1, hy.2.2]
    have h1 := (H _ hE).preimage
      (measurePreserving_add_right volume (-(k : ℝ))).quasiMeasurePreserving
    convert h1 using 1
    ext y
    simp [add_comm]
  have hs' : s = ⋃ k : ℤ, (s ∩ Icc (k : ℝ) (k + 1)) := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    constructor
    · intro hy
      exact ⟨⌊y⌋, hy, Int.floor_le y, (Int.lt_floor_add_one y).le⟩
    · rintro ⟨k, hy, -⟩
      exact hy
  rw [hs']
  exact NullMeasurableSet.iUnion hpieces

/-- **A continuous image of a Lebesgue null set can be non-measurable.** There is a set
$A \subseteq [0, 1]$ that is Lebesgue measurable and has Lebesgue measure $0$ such that its image
$\Lambda(A)$ under the Cantor function $\Lambda$ is not Lebesgue measurable. Here a set is
Lebesgue measurable when it differs from a Borel set by a subset of a Borel set of Lebesgue
measure zero.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/. -/
theorem exists_null_image_cantorFunction_not_nullMeasurableSet :
    ∃ A ⊆ Icc (0 : ℝ) 1, NullMeasurableSet A volume ∧ volume A = 0 ∧
      ¬ NullMeasurableSet (cantorFunction '' A) volume := by
  obtain ⟨E, hE, hEm⟩ := exists_subset_Icc_not_nullMeasurableSet
  have hA0 : volume (cantorSet ∩ cantorFunction ⁻¹' E) = 0 :=
    measure_mono_null inter_subset_left volume_cantorSet
  refine ⟨cantorSet ∩ cantorFunction ⁻¹' E, inter_subset_left.trans cantorSet_subset_unitInterval,
    NullMeasurableSet.of_null hA0, hA0, ?_⟩
  have himage : cantorFunction '' (cantorSet ∩ cantorFunction ⁻¹' E) = E := by
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
    · have hy' : y ∈ cantorFunction '' cantorSet := by
        rw [image_cantorFunction_cantorSet]
        exact hE hy
      obtain ⟨x, hxC, rfl⟩ := hy'
      exact ⟨x, ⟨hxC, hy⟩, rfl⟩
  rwa [himage]
