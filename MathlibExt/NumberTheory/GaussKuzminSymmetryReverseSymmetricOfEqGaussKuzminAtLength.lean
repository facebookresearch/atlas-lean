/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaussKuzminSymmetry
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Seq.Basic
import Mathlib.MeasureTheory.Function.Floor
import MathlibExt.NumberTheory.GaussKuzminMassReversal

/-!
# Reversal symmetry from agreement with the Gauss–Kuzmin measure

This module proves that a probability measure on the reals which agrees with the Gauss–Kuzmin
mass on every string of exactly `N` positive integers is reversal-symmetric on every string of
at most `N` positive integers.

## References

* Shreyas Singh, Zhuo Zhang and AJ Hildebrand, *An Elementary Characterization of the
  Gauss-Kuzmin Measure in the Theory of Continued Fractions*, INTEGERS 25 (2025), Article A89,
  Lemma 4.1.
-/

namespace MetaMathlibExt

@[expose] public section

open MeasureTheory Filter Topology Real

/-- The continued fraction digit sequence is unchanged by taking fractional parts. -/
private theorem s_eq_of_fract (w : ℝ) :
    (GenContFract.of w).s = (GenContFract.of (Int.fract w)).s := by
  by_cases h : Int.fract w = 0
  · obtain ⟨a, rfl⟩ : ∃ a : ℤ, w = a := ⟨⌊w⌋, by
      have h' := Int.floor_add_fract w
      rw [h] at h'
      simpa using h'.symm⟩
    rw [Int.fract_intCast]
    have h0 : (GenContFract.of (0 : ℝ)).s = Stream'.Seq.nil := by
      simpa using GenContFract.of_s_of_int (K := ℝ) (0 : ℤ)
    simp [GenContFract.of_s_of_int, h0]
  · apply Stream'.Seq.ext
    intro n
    cases n with
    | zero =>
      have h1 := GenContFract.of_s_head (K := ℝ) (v := w) h
      have h2 := GenContFract.of_s_head (K := ℝ) (v := Int.fract w) (by simp [h, Int.fract_fract])
      simp only [Int.fract_fract] at h2
      have e0 : ∀ s : Stream'.Seq (GenContFract.Pair ℝ), s.get? 0 = s.head := fun s => rfl
      rw [e0, e0, h1, h2]
    | succ n =>
      rw [GenContFract.of_s_succ, GenContFract.of_s_succ]
      simp only [Int.fract_fract]

/-- Partial denominators are unchanged by taking fractional parts. -/
private theorem partDens_eq_of_fract (w : ℝ) (i : ℕ) :
    (GenContFract.of w).partDens.get? i = (GenContFract.of (Int.fract w)).partDens.get? i := by
  change (Stream'.Seq.map GenContFract.Pair.b (GenContFract.of w).s).get? i =
    (Stream'.Seq.map GenContFract.Pair.b (GenContFract.of (Int.fract w)).s).get? i
  rw [Stream'.Seq.map_get?, Stream'.Seq.map_get?, s_eq_of_fract]

/-- Shifting past the first partial denominator. -/
private theorem partDens_succ (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (i : ℕ) :
    (GenContFract.of x).partDens.get? (i + 1) =
      (GenContFract.of x⁻¹).partDens.get? i := by
  have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩
  have h1 : (GenContFract.of x).partDens.get? (i + 1) =
      (GenContFract.of (Int.fract x)⁻¹).partDens.get? i := by
    simp only [GenContFract.partDens, Stream'.Seq.map_get?, GenContFract.of_s_succ]
  rw [hfr] at h1
  exact h1

/-- The first partial denominator of a number in `(0, 1)`. -/
private theorem partDens_zero (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (GenContFract.of x).partDens.get? 0 = some ((⌊x⁻¹⌋ : ℤ) : ℝ) := by
  have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩
  have hs : (GenContFract.of x).s.get? 0 = some ⟨1, ((⌊x⁻¹⌋ : ℤ) : ℝ)⟩ := by
    have h1 := GenContFract.of_s_head (K := ℝ) (v := x) (by rw [hfr]; exact ne_of_gt hx0)
    rw [hfr] at h1
    exact h1
  change (Stream'.Seq.map GenContFract.Pair.b (GenContFract.of x).s).get? 0 = _
  rw [Stream'.Seq.map_get?, hs]
  rfl

/-- Zero has no partial denominators. -/
private theorem partDens_zero_none (i : ℕ) :
    (GenContFract.of (0 : ℝ)).partDens.get? i = none := by
  have hs : (GenContFract.of (0 : ℝ)).s = Stream'.Seq.nil := by
    simpa using GenContFract.of_s_of_int (K := ℝ) (0 : ℤ)
  change (Stream'.Seq.map GenContFract.Pair.b (GenContFract.of (0 : ℝ)).s).get? i = none
  rw [Stream'.Seq.map_get?, hs]
  rfl

/-- Membership in a one-digit extension, via the floor and fractional part. -/
private theorem mem_cfCylinder_cons {t : ℕ} {a : List ℕ} {x : ℝ} :
    x ∈ cfCylinder (t :: a) ↔
      0 < x ∧ x < 1 ∧ ⌊x⁻¹⌋ = (t : ℤ) ∧ Int.fract x⁻¹ ∈ cfCylinder a := by
  constructor
  · intro hx
    obtain ⟨⟨hx0, hx1⟩, hdig⟩ := hx
    have hxpos : 0 < x := by
      by_contra h
      have hle : x ≤ 0 := not_lt.mp h
      have hxeq : x = 0 := le_antisymm hle hx0
      subst hxeq
      have h0 := hdig 0 (by simp)
      rw [partDens_zero_none] at h0
      simp at h0
    have hfloor : ⌊x⁻¹⌋ = (t : ℤ) := by
      have h0 := hdig 0 (by simp)
      rw [partDens_zero x hxpos hx1] at h0
      have hcast : ((⌊x⁻¹⌋ : ℤ) : ℝ) = (t : ℝ) := Option.some.inj h0
      exact_mod_cast hcast
    refine ⟨hxpos, hx1, hfloor, ?_⟩
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun i hi => ?_⟩
    have h1 := partDens_succ x hxpos hx1 i
    have h2 := partDens_eq_of_fract x⁻¹ i
    rw [← h2, ← h1]
    have h3 := hdig (i + 1) (by simp [hi])
    simpa [List.getElem_cons_succ] using h3
  · rintro ⟨hx0, hx1, hfloor, hy⟩
    obtain ⟨-, hydig⟩ := hy
    refine ⟨⟨hx0.le, hx1⟩, fun i hi => ?_⟩
    cases i with
    | zero =>
      have h0 := partDens_zero x hx0 hx1
      rw [hfloor] at h0
      simpa using h0
    | succ i =>
      have hi' : i < a.length := by
        have := hi
        simp only [List.length_cons] at this
        omega
      have h1 := partDens_succ x hx0 hx1 i
      have h2 := partDens_eq_of_fract x⁻¹ i
      rw [h1, h2]
      have h3 := hydig i hi'
      simpa [List.getElem_cons_succ] using h3

/-- Every fundamental interval is a measurable set. -/
private theorem measurableSet_cfCylinder (a : List ℕ) : MeasurableSet (cfCylinder a) := by
  induction a with
  | nil => rw [cfCylinder_nil]; exact measurableSet_Ico
  | cons t a ih =>
    have hset : cfCylinder (t :: a) = Set.Ioo 0 1 ∩ (fun x : ℝ => ⌊x⁻¹⌋) ⁻¹' {(t : ℤ)} ∩
        (fun x : ℝ => Int.fract x⁻¹) ⁻¹' cfCylinder a := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage, Set.mem_singleton_iff,
        and_assoc]
      exact mem_cfCylinder_cons
    rw [hset]
    have hfloor : Measurable (fun x : ℝ => ⌊x⁻¹⌋) := Int.measurable_floor.comp measurable_inv
    have hcast : Measurable (Int.cast : ℤ → ℝ) :=
      continuous_of_discreteTopology.measurable
    have hfloorc : Measurable (fun a : ℝ => ((⌊a⌋ : ℤ) : ℝ)) :=
      hcast.comp Int.measurable_floor
    have hfract0 : Measurable (Int.fract : ℝ → ℝ) := measurable_id.sub hfloorc
    have hfract : Measurable (fun x : ℝ => Int.fract x⁻¹) := hfract0.comp measurable_inv
    exact (measurableSet_Ioo.inter (hfloor (measurableSet_singleton _))).inter
      (hfract ih)

/-- Every fundamental interval is contained in `[0, 1)`. -/
private theorem cfCylinder_subset_Ico (a : List ℕ) : cfCylinder a ⊆ Set.Ico 0 1 := by
  intro x hx
  exact hx.1

/-- Fundamental intervals of distinct strings of the same length are disjoint. -/
private theorem disjoint_cfCylinder_of_ne {a b : List ℕ} (hlen : a.length = b.length)
    (hne : a ≠ b) : Disjoint (cfCylinder a) (cfCylinder b) := by
  rw [Set.disjoint_left]
  rintro x ⟨-, hxa⟩ hxb
  apply hne
  apply List.ext_getElem hlen
  intro i h1 h2
  have e1 := hxa i h1
  have e2 := hxb.2 i h2
  have h := e1.symm.trans e2
  have hcast : ((a[i] : ℕ) : ℝ) = ((b[i] : ℕ) : ℝ) := Option.some.inj h
  exact_mod_cast hcast

/-- Every partial denominator of a number in `[0, 1)` is a positive integer. -/
private theorem exists_nat_of_get_some (j : ℕ) : ∀ (y : ℝ), y ∈ Set.Ico (0:ℝ) 1 →
    ∀ d : ℝ, (GenContFract.of y).partDens.get? j = some d →
      ∃ n : ℕ, 1 ≤ n ∧ d = (n : ℝ) := by
  induction j with
  | zero =>
    intro y hy d hd
    by_cases hy0 : y = 0
    · subst hy0
      rw [partDens_zero_none] at hd
      simp at hd
    · have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      rw [partDens_zero y hypos hy.2] at hd
      have hinv : (1:ℝ) < y⁻¹ := by
        have h := (inv_lt_inv₀ zero_lt_one hypos).mpr hy.2
        rwa [inv_one] at h
      have hfloor1 : (1:ℤ) ≤ ⌊y⁻¹⌋ := by
        rw [Int.le_floor]
        exact_mod_cast hinv.le
      have hnn : 0 ≤ ⌊y⁻¹⌋ := by omega
      refine ⟨⌊y⁻¹⌋.toNat, by omega, ?_⟩
      have hd' : ((⌊y⁻¹⌋ : ℤ) : ℝ) = d := Option.some.inj hd
      rw [← hd']
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm
  | succ j ih =>
    intro y hy d hd
    by_cases hy0 : y = 0
    · subst hy0
      rw [partDens_zero_none] at hd
      simp at hd
    · have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have h1 := partDens_succ y hypos hy.2 j
      have h2 := partDens_eq_of_fract y⁻¹ j
      rw [h1, h2] at hd
      exact ih (Int.fract y⁻¹) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ d hd

/-- Digits present at every index below `N` form a positive string of length `N`. -/
private theorem exists_digits_of_all_some (N : ℕ) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hall : ∀ j < N, ∃ d : ℝ, (GenContFract.of x).partDens.get? j = some d) :
    ∃ b : List ℕ, (∀ n ∈ b, 1 ≤ n) ∧ b.length = N ∧
      ∀ (i : ℕ) (hi : i < b.length),
        (GenContFract.of x).partDens.get? i = some ((b[i] : ℕ) : ℝ) := by
  have h1 : ∀ j : Fin N, ∃ n : ℕ,
      1 ≤ n ∧ (GenContFract.of x).partDens.get? j.val = some (n : ℝ) := by
    intro j
    obtain ⟨d, hd⟩ := hall j.val j.isLt
    obtain ⟨n, hn1, rfl⟩ := exists_nat_of_get_some j.val x hx d hd
    exact ⟨n, hn1, hd⟩
  choose f hf using h1
  refine ⟨List.ofFn f, ?_, List.length_ofFn, ?_⟩
  · intro n hn
    rw [List.mem_ofFn] at hn
    obtain ⟨i, rfl⟩ := hn
    exact (hf i).1
  · intro i hi
    rw [List.getElem_ofFn hi]
    have hiN : i < N := by rw [List.length_ofFn] at hi; exact hi
    exact (hf ⟨i, hiN⟩).2

/-- The set of numbers in `[0, 1)` missing a given partial denominator is countable. -/
private theorem countable_get_none (j : ℕ) :
    {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧ (GenContFract.of x).partDens.get? j = none}.Countable := by
  induction j with
  | zero =>
    have hset : {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧
        (GenContFract.of x).partDens.get? 0 = none} = {0} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxIco, hnone⟩ := hx
        by_contra hne
        have hxpos : 0 < x := lt_of_le_of_ne hxIco.1 (Ne.symm hne)
        rw [partDens_zero x hxpos hxIco.2] at hnone
        simp at hnone
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨⟨le_rfl, zero_lt_one⟩, partDens_zero_none 0⟩
    rw [hset]
    exact Set.countable_singleton 0
  | succ j ih =>
    have hsub : {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧
          (GenContFract.of x).partDens.get? (j + 1) = none} ⊆
        {0} ∪ (fun p : ℕ × ℝ => ((p.1 : ℝ) + p.2)⁻¹) '' (Set.univ ×ˢ
          {y : ℝ | y ∈ Set.Ico (0:ℝ) 1 ∧ (GenContFract.of y).partDens.get? j = none}) := by
      intro x hx
      obtain ⟨hxIco, hnone⟩ := hx
      by_cases hx0 : x = 0
      · subst hx0
        simp
      · right
        have hxpos : 0 < x := lt_of_le_of_ne hxIco.1 (Ne.symm hx0)
        have h1 := partDens_succ x hxpos hxIco.2 j
        have h2 := partDens_eq_of_fract x⁻¹ j
        have hnone' : (GenContFract.of (Int.fract x⁻¹)).partDens.get? j = none := by
          rw [← h2, ← h1]
          exact hnone
        have hyIco : Int.fract x⁻¹ ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        have hinv : (1:ℝ) < x⁻¹ := by
          have h := (inv_lt_inv₀ zero_lt_one hxpos).mpr hxIco.2
          rwa [inv_one] at h
        have hfloor1 : (1:ℤ) ≤ ⌊x⁻¹⌋ := by
          rw [Int.le_floor]
          exact_mod_cast hinv.le
        have hnn : 0 ≤ ⌊x⁻¹⌋ := by omega
        have hxeq : x = ((((⌊x⁻¹⌋.toNat : ℕ) : ℝ)) + Int.fract x⁻¹)⁻¹ := by
          have hfr := Int.floor_add_fract x⁻¹
          have hcast : ((⌊x⁻¹⌋.toNat : ℕ) : ℝ) = ((⌊x⁻¹⌋ : ℤ) : ℝ) :=
            by exact_mod_cast Int.toNat_of_nonneg hnn
          rw [hcast, hfr]
          exact (inv_inv x).symm
        rw [hxeq]
        have hmem : (⌊x⁻¹⌋.toNat, Int.fract x⁻¹) ∈ Set.univ ×ˢ
            {y : ℝ | y ∈ Set.Ico (0:ℝ) 1 ∧ (GenContFract.of y).partDens.get? j = none} :=
          ⟨Set.mem_univ _, hyIco, hnone'⟩
        have himg := Set.mem_image_of_mem (fun p : ℕ × ℝ => ((p.1 : ℝ) + p.2)⁻¹) hmem
        exact himg
    have huniv : (Set.univ : Set ℕ).Countable := Set.countable_univ_iff.mpr inferInstance
    have hprod : (Set.univ ×ˢ
        {y : ℝ | y ∈ Set.Ico (0:ℝ) 1 ∧ (GenContFract.of y).partDens.get? j = none}).Countable :=
      huniv.prod ih
    have himg : ((fun p : ℕ × ℝ => ((p.1 : ℝ) + p.2)⁻¹) '' (Set.univ ×ˢ
        {y : ℝ | y ∈ Set.Ico (0:ℝ) 1 ∧ (GenContFract.of y).partDens.get? j = none})).Countable :=
      hprod.image _
    have hcount : ({0} ∪ (fun p : ℕ × ℝ => ((p.1 : ℝ) + p.2)⁻¹) '' (Set.univ ×ˢ
        {y : ℝ | y ∈ Set.Ico (0:ℝ) 1 ∧
          (GenContFract.of y).partDens.get? j = none})).Countable :=
      (Set.countable_singleton 0).union himg
    exact hcount.mono hsub

/-- The Gauss–Kuzmin density on the unit interval. -/
private noncomputable def gkDensity (x : ℝ) : ℝ := (Real.log 2)⁻¹ * (1 / (1 + x))

/-- The Gauss–Kuzmin density is nonnegative on `[0, 1)`. -/
private theorem gkDensity_nonneg {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ gkDensity x := by
  have hlog : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h1x : (0:ℝ) ≤ 1 / (1 + x) := by
    apply div_nonneg zero_le_one
    linarith [hx.1]
  exact mul_nonneg (inv_nonneg.mpr hlog.le) h1x

/-- The Gauss–Kuzmin density is continuous on `[0, 1]`. -/
private theorem continuousOn_gkDensity : ContinuousOn gkDensity (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun x : ℝ => (1:ℝ) + x) (Set.Icc 0 1) :=
    continuousOn_const.add continuousOn_id
  have h2 : ∀ x ∈ Set.Icc (0:ℝ) 1, (1:ℝ) + x ≠ 0 :=
    fun x hx => ne_of_gt (by linarith [hx.1])
  have h3 : ContinuousOn (fun x : ℝ => (1:ℝ)/(1+x)) (Set.Icc 0 1) :=
    continuousOn_const.div h1 h2
  exact continuousOn_const.mul h3

/-- The Gauss–Kuzmin density is integrable over subsets of `[0, 1]`. -/
private theorem integrableOn_gkDensity {s : Set ℝ} (hs : s ⊆ Set.Icc 0 1) :
    IntegrableOn gkDensity s volume :=
  (continuousOn_gkDensity.integrableOn_compact isCompact_Icc).mono_set hs

/-- The Gauss–Kuzmin density measure. -/
private noncomputable def gkMeasure : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (gkDensity x)

/-- The density measure of a set is the `ofReal` of the density integral. -/
private theorem gkMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Set.Ico 0 1) :
    gkMeasure s = ENNReal.ofReal (∫ x in s, gkDensity x) := by
  have hInt : Integrable gkDensity (volume.restrict s) :=
    integrableOn_gkDensity (hsub.trans Set.Ico_subset_Icc_self)
  have hNonneg : ∀ᵐ x ∂(volume.restrict s), 0 ≤ gkDensity x := by
    rw [ae_restrict_iff' hs]
    exact Filter.Eventually.of_forall fun x hx => gkDensity_nonneg (hsub hx)
  simp only [gkMeasure]
  rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hInt hNonneg]

/-- The integral of `1 / (1 + x)` over `[0, 1)` is `log 2`. -/
private theorem integral_Ico_one_div : (∫ x in Set.Ico (0:ℝ) 1, (1:ℝ)/(1+x)) = Real.log 2 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcomp : (∫ x in (0:ℝ)..1, (1:ℝ)/(1+x)) = ∫ x in (1:ℝ)..2, 1/x := by
    have h := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := (1:ℝ))
      (fun y : ℝ => (1:ℝ)/y) 1
    rw [show (1:ℝ) + 0 = 1 by norm_num, show (1:ℝ) + 1 = 2 by norm_num] at h
    exact h
  rw [hcomp, integral_one_div_of_pos zero_lt_one (by norm_num)]
  norm_num

/-- The density measure of `[0, 1)` is one. -/
private theorem gkMeasure_Ico : gkMeasure (Set.Ico (0:ℝ) 1) = 1 := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  rw [gkMeasure_apply measurableSet_Ico (fun x hx => hx)]
  have hInt : (∫ x in Set.Ico (0:ℝ) 1, gkDensity x) = 1 := by
    have hmul : (∫ x in Set.Ico (0:ℝ) 1, gkDensity x) =
        (Real.log 2)⁻¹ * ∫ x in Set.Ico (0:ℝ) 1, (1:ℝ)/(1+x) := by
      have h := MeasureTheory.integral_const_mul ((Real.log 2)⁻¹)
        (fun x : ℝ => (1:ℝ)/(1+x)) (μ := volume.restrict (Set.Ico (0:ℝ) 1))
      simpa [gkDensity] using h
    rw [hmul, integral_Ico_one_div]
    exact inv_mul_cancel₀ hlog
  rw [hInt]
  exact ENNReal.ofReal_one

/-- The `ofReal` Gauss–Kuzmin mass is the density measure of the cylinder. -/
private theorem ofReal_gaussKuzminMass_eq_gkMeasure (a : List ℕ) :
    ENNReal.ofReal (gaussKuzminMass a) = gkMeasure (cfCylinder a) := by
  rw [gkMeasure_apply (measurableSet_cfCylinder a) (cfCylinder_subset_Ico a)]
  congr 1
  have hmul : (∫ x in cfCylinder a, gkDensity x) =
      (Real.log 2)⁻¹ * ∫ x in cfCylinder a, (1:ℝ)/(1+x) := by
    have h := MeasureTheory.integral_const_mul ((Real.log 2)⁻¹)
      (fun x : ℝ => (1:ℝ)/(1+x)) (μ := volume.restrict (cfCylinder a))
    simpa [gkDensity] using h
  rw [hmul]
  simp only [gaussKuzminMass]
  rw [div_eq_inv_mul]

/-- The exceptional set of numbers missing some digit below `N` is null. -/
private theorem volume_exceptional_null (N : ℕ) :
    volume (⋃ j : Fin N, {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧
      (GenContFract.of x).partDens.get? j.val = none}) = 0 := by
  have hcount : (⋃ j : Fin N, {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧
      (GenContFract.of x).partDens.get? j.val = none}).Countable := by
    apply Set.countable_iUnion
    intro j
    exact countable_get_none j.val
  exact Set.Countable.measure_zero hcount volume

open scoped Classical in
/-- Every number in `[0, 1)` with all digits below `N` lies in some length-`N` cylinder. -/
private theorem mem_iUnion_of_all_some (N : ℕ) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hall : ∀ j < N, ∃ d : ℝ, (GenContFract.of x).partDens.get? j = some d) :
    x ∈ ⋃ a : List ℕ, (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅) := by
  obtain ⟨b, hbpos, hblen, hdigits⟩ := exists_digits_of_all_some N x hx hall
  have hmem : x ∈ cfCylinder b := ⟨hx, hdigits⟩
  rw [Set.mem_iUnion]
  refine ⟨b, ?_⟩
  rw [ite_eq_left ⟨hbpos, hblen⟩]
  exact hmem

open scoped Classical in
/-- Length-`N` cylinders cover `[0, 1)` up to a null set. -/
private theorem coverage_ae (N : ℕ) :
    (⋃ a : List ℕ, (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅)) =ᵐ[volume]
      Set.Ico (0:ℝ) 1 := by
  rw [ae_eq_set]
  constructor
  · have hempty0 : volume (∅ : Set ℝ) = 0 := by simp
    apply measure_mono_null _ hempty0
    intro x hx
    obtain ⟨hxU, hxNIco⟩ := hx
    rw [Set.mem_iUnion] at hxU
    obtain ⟨a, ha⟩ := hxU
    by_cases hcond : (∀ n ∈ a, 1 ≤ n) ∧ a.length = N
    · rw [ite_eq_left hcond] at ha
      exact absurd (cfCylinder_subset_Ico a ha) hxNIco
    · rw [ite_eq_right hcond] at ha
      simp at ha
  · apply measure_mono_null _ (volume_exceptional_null N)
    intro x hx
    obtain ⟨hxIco, hxNU⟩ := hx
    by_contra hnin
    have hall : ∀ j < N, ∃ d : ℝ, (GenContFract.of x).partDens.get? j = some d := by
      intro j hj
      by_contra hnone
      have hopt : (GenContFract.of x).partDens.get? j = none := by
        by_contra hne
        obtain ⟨d, hd⟩ := Option.ne_none_iff_exists.mp hne
        exact hnone ⟨d, hd.symm⟩
      apply hnin
      rw [Set.mem_iUnion]
      exact ⟨⟨j, hj⟩, hxIco, hopt⟩
    exact hxNU (mem_iUnion_of_all_some N x hxIco hall)

open scoped Classical in
/-- The union of length-`N` cylinders has full `μ`-measure. -/
private theorem mu_union_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ)
    (hμ : ∀ a : List ℕ, (∀ x ∈ a, 0 < x) → a.length = N →
      μ (cfCylinder a) = ENNReal.ofReal (gaussKuzminMass a)) :
    μ (⋃ a : List ℕ, (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅)) = 1 := by
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun a : List ℕ => (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅))) := by
    intro a b hab
    simp only [Function.onFun]
    by_cases ha : (∀ n ∈ a, 1 ≤ n) ∧ a.length = N
    · by_cases hb : (∀ n ∈ b, 1 ≤ n) ∧ b.length = N
      · rw [ite_eq_left ha, ite_eq_left hb]
        exact disjoint_cfCylinder_of_ne (by rw [ha.2, hb.2]) hab
      · rw [ite_eq_left ha, ite_eq_right hb]
        simp
    · rw [ite_eq_right ha]
      simp
  have hmeas : ∀ a : List ℕ, MeasurableSet
      (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅) := by
    intro a
    by_cases ha : (∀ n ∈ a, 1 ≤ n) ∧ a.length = N
    · rw [ite_eq_left ha]
      exact measurableSet_cfCylinder a
    · rw [ite_eq_right ha]
      exact MeasurableSet.empty
  have hμU : μ (⋃ a : List ℕ, (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅)) =
      ∑' a : List ℕ, μ (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅) :=
    measure_iUnion hdisj hmeas
  have hνU : gkMeasure (⋃ a : List ℕ,
      (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅)) =
      ∑' a : List ℕ, gkMeasure (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅) :=
    measure_iUnion hdisj hmeas
  have hpt : ∀ a : List ℕ, μ (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅) =
      gkMeasure (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅) := by
    intro a
    by_cases ha : (∀ n ∈ a, 1 ≤ n) ∧ a.length = N
    · rw [ite_eq_left ha, hμ a (fun x hx => lt_of_lt_of_le zero_lt_one (ha.1 x hx)) ha.2]
      exact ofReal_gaussKuzminMass_eq_gkMeasure a
    · rw [ite_eq_right ha]
      simp
  have htsum : (∑' a : List ℕ, μ (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅)) =
      ∑' a : List ℕ, gkMeasure (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅) :=
    tsum_congr hpt
  rw [hμU, htsum, ← hνU]
  have haeν : (⋃ a : List ℕ,
      (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N then cfCylinder a else ∅)) =ᵐ[gkMeasure]
      Set.Ico (0:ℝ) 1 := by
    have hvol := coverage_ae N
    have habs : gkMeasure ≪ volume := withDensity_absolutelyContinuous volume _
    exact hvol.filter_mono habs.ae_le
  rw [measure_congr haeν]
  exact gkMeasure_Ico

/-- Cylinders of extensions are contained in the original cylinder. -/
private theorem cfCylinder_append_subset (a c : List ℕ) : cfCylinder (a ++ c) ⊆ cfCylinder a := by
  intro x hx
  obtain ⟨hxIco, hxdig⟩ := hx
  refine ⟨hxIco, fun i hi => ?_⟩
  have hi' : i < (a ++ c).length := by rw [List.length_append]; omega
  have hdig := hxdig i hi'
  have happ : (a ++ c)[i]'hi' = a[i]'hi := by
    rw [List.getElem_append hi', dite_eq_left hi]
  rw [happ] at hdig
  exact hdig

/-- An option that is never `some` is `none`. -/
private theorem eq_none_of_not_some {o : Option ℝ} (h : ¬∃ d, o = some d) : o = none := by
  by_contra hne
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists.mp hne
  exact h ⟨d, hd.symm⟩

open scoped Classical in
/-- A number in `I(a)` with all digits below `N` lies in some length-`N` extension. -/
private theorem mem_ext_of_all_some (N : ℕ) (a : List ℕ)
    (hlen : a.length ≤ N) (x : ℝ) (hx : x ∈ cfCylinder a)
    (hall : ∀ j < N, ∃ d : ℝ, (GenContFract.of x).partDens.get? j = some d) :
    x ∈ ⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
      then cfCylinder (a ++ c) else ∅) := by
  obtain ⟨b, hbpos, hblen, hdigits⟩ :=
    exists_digits_of_all_some N x (cfCylinder_subset_Ico a hx) hall
  have hlenT : (List.take a.length b).length = a.length := by
    rw [List.length_take, hblen, min_eq_left hlen]
  have htake : List.take a.length b = a := by
    apply List.ext_getElem hlenT
    intro i h1 h2
    have hbN : i < N := by omega
    have hbi : i < b.length := by rw [hblen]; exact hbN
    have ea := hx.2 i h2
    have eb := hdigits i hbi
    have hcast : ((a[i]'h2 : ℕ) : ℝ) = ((b[i]'hbi : ℕ) : ℝ) :=
      Option.some.inj (ea.symm.trans eb)
    have hab_eq : a[i]'h2 = b[i]'hbi := by exact_mod_cast hcast
    rw [List.getElem_take]
    exact hab_eq.symm
  have hcpos : ∀ n ∈ List.drop a.length b, 1 ≤ n := by
    intro n hn
    have hmem : n ∈ List.take a.length b ++ List.drop a.length b :=
      List.mem_append.mpr (Or.inr hn)
    rw [List.take_append_drop] at hmem
    exact hbpos n hmem
  have hclen : (List.drop a.length b).length = N - a.length := by
    rw [List.length_drop, hblen]
  have htake_drop := List.take_append_drop a.length b
  rw [htake] at htake_drop
  have hmem : x ∈ cfCylinder (a ++ List.drop a.length b) := by
    rw [htake_drop]
    exact ⟨cfCylinder_subset_Ico a hx, hdigits⟩
  rw [Set.mem_iUnion]
  refine ⟨List.drop a.length b, ?_⟩
  rw [ite_eq_left ⟨hcpos, hclen⟩]
  exact hmem

open scoped Classical in
/-- Length-`N` extensions of `a` cover `I(a)` up to a null set. -/
private theorem ext_union_ae (N : ℕ) (a : List ℕ)
    (hlen : a.length ≤ N) :
    (⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
      then cfCylinder (a ++ c) else ∅)) =ᵐ[volume] cfCylinder a := by
  rw [ae_eq_set]
  constructor
  · have hempty0 : volume (∅ : Set ℝ) = 0 := by simp
    apply measure_mono_null _ hempty0
    intro x hx
    obtain ⟨hxU, hxNa⟩ := hx
    rw [Set.mem_iUnion] at hxU
    obtain ⟨c, hc⟩ := hxU
    by_cases hcond : (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
    · rw [ite_eq_left hcond] at hc
      exact absurd (cfCylinder_append_subset a c hc) hxNa
    · rw [ite_eq_right hcond] at hc
      simp at hc
  · apply measure_mono_null _ (volume_exceptional_null N)
    intro x hx
    obtain ⟨hxa, hxNU⟩ := hx
    by_contra hnin
    have hall : ∀ j < N, ∃ d : ℝ, (GenContFract.of x).partDens.get? j = some d := by
      intro j hj
      by_contra hnone
      have hopt := eq_none_of_not_some hnone
      apply hnin
      rw [Set.mem_iUnion]
      exact ⟨⟨j, hj⟩, cfCylinder_subset_Ico a hxa, hopt⟩
    exact hxNU (mem_ext_of_all_some N a hlen x hxa hall)

open scoped Classical in
/-- `μ` agrees with the Gauss–Kuzmin mass on all cylinders of length at most `N`. -/
private theorem mu_eq_ofReal_gaussKuzmin (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ)
    (hμ : ∀ a : List ℕ, (∀ x ∈ a, 0 < x) → a.length = N →
      μ (cfCylinder a) = ENNReal.ofReal (gaussKuzminMass a))
    (a : List ℕ) (ha : ∀ x ∈ a, 0 < x) (hlen : a.length ≤ N) :
    μ (cfCylinder a) = ENNReal.ofReal (gaussKuzminMass a) := by
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun c : List ℕ => (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
        then cfCylinder (a ++ c) else ∅))) := by
    intro c₁ c₂ hne
    simp only [Function.onFun]
    by_cases h1 : (∀ n ∈ c₁, 1 ≤ n) ∧ c₁.length = N - a.length
    · by_cases h2 : (∀ n ∈ c₂, 1 ≤ n) ∧ c₂.length = N - a.length
      · rw [ite_eq_left h1, ite_eq_left h2]
        apply disjoint_cfCylinder_of_ne
        · rw [List.length_append, List.length_append, h1.2, h2.2]
        · intro hcon
          exact hne (List.append_cancel_left hcon)
      · rw [ite_eq_left h1, ite_eq_right h2]
        simp
    · rw [ite_eq_right h1]
      simp
  have hmeas : ∀ c : List ℕ, MeasurableSet
      (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length then cfCylinder (a ++ c) else ∅) := by
    intro c
    by_cases hc : (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
    · rw [ite_eq_left hc]
      exact measurableSet_cfCylinder _
    · rw [ite_eq_right hc]
      exact MeasurableSet.empty
  have hsub : (⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
      then cfCylinder (a ++ c) else ∅)) ⊆ cfCylinder a := by
    intro x hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨c, hc⟩ := hx
    by_cases hcond : (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
    · rw [ite_eq_left hcond] at hc
      exact cfCylinder_append_subset a c hc
    · rw [ite_eq_right hcond] at hc
      simp at hc
  have hUmeas : MeasurableSet (⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
      then cfCylinder (a ++ c) else ∅)) :=
    MeasurableSet.iUnion hmeas
  have hsplit : μ (cfCylinder a) =
      μ (cfCylinder a \ ⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
        then cfCylinder (a ++ c) else ∅)) +
      μ (⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
        then cfCylinder (a ++ c) else ∅)) := by
    have hunion : (⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
        then cfCylinder (a ++ c) else ∅)) ∪
        (cfCylinder a \ ⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
          then cfCylinder (a ++ c) else ∅)) = cfCylinder a :=
      Set.union_sdiff_cancel hsub
    have hdisjUE : Disjoint (⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
        then cfCylinder (a ++ c) else ∅))
        (cfCylinder a \ ⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
          then cfCylinder (a ++ c) else ∅)) :=
      disjoint_sdiff_self_right
    have hEmeas : MeasurableSet (cfCylinder a \ ⋃ c : List ℕ,
        (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
          then cfCylinder (a ++ c) else ∅)) :=
      (measurableSet_cfCylinder a).diff hUmeas
    have h := measure_union (μ := μ) hdisjUE hEmeas
    rw [hunion] at h
    exact h.trans (add_comm _ _)
  have hEnull : μ (cfCylinder a \ ⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
      then cfCylinder (a ++ c) else ∅)) = 0 := by
    have hcompl : μ (⋃ a : List ℕ, (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N
        then cfCylinder a else ∅))ᶜ = 0 := by
      have h1 := mu_union_eq_one μ N hμ
      have hUmeasN : MeasurableSet (⋃ a : List ℕ, (if (∀ n ∈ a, 1 ≤ n) ∧ a.length = N
          then cfCylinder a else ∅)) := by
        apply MeasurableSet.iUnion
        intro b
        by_cases hb : (∀ n ∈ b, 1 ≤ n) ∧ b.length = N
        · rw [ite_eq_left hb]
          exact measurableSet_cfCylinder b
        · rw [ite_eq_right hb]
          exact MeasurableSet.empty
      have h2 := measure_compl hUmeasN (by rw [h1]; exact ENNReal.one_ne_top)
      rw [h1, measure_univ] at h2
      simpa using h2
    apply measure_mono_null _ hcompl
    intro x hx
    obtain ⟨hxa, hxNU⟩ := hx
    have hterm : ∃ j < N, (GenContFract.of x).partDens.get? j = none := by
      by_contra hcon
      have hall : ∀ j < N, ∃ d : ℝ, (GenContFract.of x).partDens.get? j = some d := by
        intro j hj
        by_contra hnone
        exact hcon ⟨j, hj, eq_none_of_not_some hnone⟩
      exact hxNU (mem_ext_of_all_some N a hlen x hxa hall)
    obtain ⟨j, hjN, hnone⟩ := hterm
    rw [Set.mem_compl_iff]
    intro hxU
    rw [Set.mem_iUnion] at hxU
    obtain ⟨b, hb⟩ := hxU
    by_cases hbcond : (∀ n ∈ b, 1 ≤ n) ∧ b.length = N
    · rw [ite_eq_left hbcond] at hb
      have hbj : j < b.length := by rw [hbcond.2]; exact hjN
      have hdig := hb.2 j hbj
      rw [hnone] at hdig
      simp at hdig
    · rw [ite_eq_right hbcond] at hb
      simp at hb
  have hUeq : μ (⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
      then cfCylinder (a ++ c) else ∅)) = ENNReal.ofReal (gaussKuzminMass a) := by
    have hμU : μ (⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
        then cfCylinder (a ++ c) else ∅)) =
        ∑' c : List ℕ, μ (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
          then cfCylinder (a ++ c) else ∅) :=
      measure_iUnion hdisj hmeas
    have hνU : gkMeasure (⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
        then cfCylinder (a ++ c) else ∅)) =
        ∑' c : List ℕ, gkMeasure (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
          then cfCylinder (a ++ c) else ∅) :=
      measure_iUnion hdisj hmeas
    have hpt : ∀ c : List ℕ, μ (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
        then cfCylinder (a ++ c) else ∅) =
        gkMeasure (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
          then cfCylinder (a ++ c) else ∅) := by
      intro c
      by_cases hc : (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
      · rw [ite_eq_left hc]
        have hlenac : (a ++ c).length = N := by rw [List.length_append, hc.2]; omega
        have hposac : ∀ x ∈ a ++ c, 0 < x :=
          List.forall_mem_append.mpr ⟨ha, fun x hx => lt_of_lt_of_le zero_lt_one (hc.1 x hx)⟩
        rw [hμ (a ++ c) hposac hlenac]
        exact ofReal_gaussKuzminMass_eq_gkMeasure (a ++ c)
      · rw [ite_eq_right hc]
        simp
    have htsum : (∑' c : List ℕ, μ (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
        then cfCylinder (a ++ c) else ∅)) =
        ∑' c : List ℕ, gkMeasure (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
          then cfCylinder (a ++ c) else ∅) :=
      tsum_congr hpt
    rw [hμU, htsum, ← hνU]
    have haeν : (⋃ c : List ℕ, (if (∀ n ∈ c, 1 ≤ n) ∧ c.length = N - a.length
        then cfCylinder (a ++ c) else ∅)) =ᵐ[gkMeasure] cfCylinder a := by
      have hvol := ext_union_ae N a hlen
      have habs : gkMeasure ≪ volume := withDensity_absolutelyContinuous volume _
      exact hvol.filter_mono habs.ae_le
    rw [measure_congr haeν]
    exact (ofReal_gaussKuzminMass_eq_gkMeasure a).symm
  rw [hsplit, hEnull, hUeq, zero_add]

set_option linter.unusedVariables false in
/-- **Reversal symmetry from agreement with the Gauss–Kuzmin measure.** Let $\mu$ be a probability
measure on $\mathbb{R}$ and let $N \ge 1$. For a string $a$ of positive integers write $I(a)$ for
its fundamental interval, $P_{GK}(a)$ for its Gauss–Kuzmin measure and $a^{\mathrm{rev}}$ for its
reverse. If $\mu(I(a)) = P_{GK}(a)$ for every string $a$ of exactly $N$ positive integers, then
$\mu(I(a)) = \mu(I(a^{\mathrm{rev}}))$ for every string $a$ of at most $N$ positive integers.

Source: Shreyas Singh, Zhuo Zhang and AJ Hildebrand, *An Elementary Characterization of the
Gauss-Kuzmin Measure in the Theory of Continued Fractions*, INTEGERS 25 (2025), Article A89,
Lemma 4.1 (`integers-2025-A89-lem-4-1`). -/
public theorem reverse_symmetric_of_eq_gaussKuzmin_at_length (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (N : ℕ) (hN : 1 ≤ N)
    (hμ : ∀ a : List ℕ, (∀ x ∈ a, 0 < x) → a.length = N →
      μ (cfCylinder a) = ENNReal.ofReal (gaussKuzminMass a)) :
    ∀ a : List ℕ, (∀ x ∈ a, 0 < x) → a.length ≤ N →
      μ (cfCylinder a) = μ (cfCylinder a.reverse) := by
  intro a ha hlen
  have hrevpos : ∀ x ∈ a.reverse, 0 < x := fun x hx => ha x (List.mem_reverse.mp hx)
  have hrevlen : a.reverse.length ≤ N := by rw [List.length_reverse]; exact hlen
  rw [mu_eq_ofReal_gaussKuzmin μ N hμ a ha hlen,
    mu_eq_ofReal_gaussKuzmin μ N hμ a.reverse hrevpos hrevlen, gaussKuzminMass_reverse a ha]

end

end MetaMathlibExt
