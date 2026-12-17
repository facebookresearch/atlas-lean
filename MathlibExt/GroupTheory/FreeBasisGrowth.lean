/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.GroupTheory.FinitelyGeneratedBranchGroupsKourovka15Problem14
public import MathlibExt.GroupTheory.GroupGrowthGenerators
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Growth of the word balls of a finite free basis

An element has word length given by the length of its reduced word. To count those words,
there are two signs for each basis element and only the inverse of the preceding letter is
excluded at each subsequent position. Summing over lengths gives the cardinality of the ball.

## References

* Clara Löh, *Geometric Group Theory*, July 29, 2022, Examples 5.1.2, 5.2.7, and 5.4.2,
  <https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>.
-/

@[expose] public section

open scoped BigOperators

namespace FreeGroupBasis

open FreeGroup

variable {ι G : Type*} [Group G]

/-- Regard a free basis as a generating family for the word metric. -/
def toGenerators (b : FreeGroupBasis ι G) : Group.Generators G ι :=
  Group.Generators.ofFreeGroupHom b.repr.symm.toMonoidHom b.repr.symm.surjective

private theorem wordProd_basis (b : FreeGroupBasis ι G) (w : List (ι × Bool)) :
    b.toGenerators.wordProd w = b.repr.symm (FreeGroup.mk w) := by
  simp [toGenerators, Group.Generators.wordProd]

private theorem wordLength_basis [DecidableEq ι] (b : FreeGroupBasis ι G) (g : G) :
    b.toGenerators.wordLength g = (b.repr g).toWord.length := by
  apply le_antisymm
  · exact (b.toGenerators.wordLength_le_iff g).2
      ⟨(b.repr g).toWord, le_rfl, by rw [wordProd_basis, mk_toWord, b.repr.symm_apply_apply]⟩
  · obtain ⟨w, hw, he⟩ := (b.toGenerators.wordLength_le_iff g).1 le_rfl
    rw [wordProd_basis] at he
    have hm : FreeGroup.mk w = b.repr g := by
      simpa only [b.repr.apply_symm_apply] using congrArg b.repr he
    change FreeGroup.norm (b.repr g) ≤ _
    rw [← hm]
    exact FreeGroup.norm_mk_le.trans hw

private abbrev Words (ι : Type*) (n : ℕ) :=
  {w : List (ι × Bool) // w.length = n ∧ IsReduced w}

private abbrev After {ι : Type*} (a : ι × Bool) (n : ℕ) :=
  {w : List (ι × Bool) // w.length = n ∧ IsReduced (a :: w)}

private instance [Finite ι] (n : ℕ) : Finite (Words ι n) := by
  have hf : {w : List (ι × Bool) | w.length = n ∧ IsReduced w}.Finite :=
    (List.finite_length_le (ι × Bool) n).subset fun _ h ↦ h.1.le
  exact hf.to_subtype

private instance [Finite ι] (a : ι × Bool) (n : ℕ) : Finite (After a n) := by
  have hf : {w : List (ι × Bool) | w.length = n ∧ IsReduced (a :: w)}.Finite :=
    (List.finite_length_le (ι × Bool) n).subset fun _ h ↦ h.1.le
  exact hf.to_subtype

private def flipSign (a : ι × Bool) : ι × Bool := (a.1, !a.2)

private theorem next_iff (a b : ι × Bool) :
    (a.1 = b.1 → a.2 = b.2) ↔ b ≠ flipSign a := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  by_cases h : i = j
  · subst j
    cases s <;> cases t <;> simp [flipSign]
  · simp [flipSign, h, Ne.symm h]

private def afterSucc (a : ι × Bool) (n : ℕ) :
    After a (n + 1) ≃ Σ b : {b : ι × Bool // b ≠ flipSign a}, After b.val n where
  toFun := fun ⟨w, hw, hr⟩ ↦ match w with
    | [] => False.elim (by simp at hw)
    | b :: w =>
      let hs := isReduced_cons_cons.mp hr
      ⟨⟨b, (next_iff a b).mp hs.1⟩, ⟨w, Nat.succ.inj hw, hs.2⟩⟩
  invFun := fun ⟨b, w⟩ ↦
    ⟨b.val :: w.val, congrArg Nat.succ w.2.1,
      isReduced_cons_cons.mpr ⟨(next_iff a b.val).mpr b.2, w.2.2⟩⟩
  left_inv := by
    rintro ⟨w, hw, hr⟩
    cases w with
    | nil => simp at hw
    | cons b w => rfl
  right_inv := by rintro ⟨⟨b, hb⟩, ⟨w, hw, hr⟩⟩; rfl

private def wordsSucc (ι : Type*) (n : ℕ) :
    Words ι (n + 1) ≃ Σ a : ι × Bool, After a n where
  toFun := fun ⟨w, hw, hr⟩ ↦ match w with
    | [] => False.elim (by simp at hw)
    | b :: w => ⟨b, ⟨w, Nat.succ.inj hw, hr⟩⟩
  invFun := fun ⟨a, w⟩ ↦ ⟨a :: w.val, congrArg Nat.succ w.2.1, w.2.2⟩
  left_inv := by
    rintro ⟨w, hw, hr⟩
    cases w with
    | nil => simp at hw
    | cons b w => rfl
  right_inv := by rintro ⟨b, ⟨w, hw, hr⟩⟩; rfl

private theorem card_letter [Finite ι] : Nat.card (ι × Bool) = 2 * Nat.card ι := by
  rw [Nat.card_prod, Nat.mul_comm]
  simp [Nat.card_eq_fintype_card]

private theorem card_excluding [Finite ι] (a : ι × Bool) :
    Nat.card {b : ι × Bool // b ≠ a} = 2 * Nat.card ι - 1 := by
  classical
  let _ := Fintype.ofFinite (ι × Bool)
  let _ := Fintype.ofFinite {b : ι × Bool // b ≠ a}
  let _ := Fintype.ofFinite {b : ι × Bool // b = a}
  rw [← card_letter (ι := ι), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (· = a), Fintype.card_subtype_eq]

private theorem card_after [Finite ι] (a : ι × Bool) (n : ℕ) :
    Nat.card (After a n) = (2 * Nat.card ι - 1) ^ n := by
  classical
  induction n generalizing a with
  | zero =>
    rw [pow_zero, Nat.card_eq_one_iff_exists]
    refine ⟨⟨[], rfl, IsReduced.singleton⟩, fun w ↦ ?_⟩
    exact Subtype.ext (List.length_eq_zero_iff.mp w.2.1)
  | succ n ih =>
    let _ := Fintype.ofFinite {b : ι × Bool // b ≠ flipSign a}
    rw [Nat.card_congr (afterSucc a n), Nat.card_sigma]
    simp only [ih, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, card_excluding, pow_succ']

private theorem card_words_succ (ι : Type*) [Finite ι] (n : ℕ) :
    Nat.card (Words ι (n + 1)) = 2 * Nat.card ι * (2 * Nat.card ι - 1) ^ n := by
  classical
  let _ := Fintype.ofFinite (ι × Bool)
  rw [Nat.card_congr (wordsSucc ι n), Nat.card_sigma]
  simp only [card_after, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, card_letter]

private def sphereWords [DecidableEq ι] (b : FreeGroupBasis ι G) (n : ℕ) :
    {g : G // b.toGenerators.wordLength g = n} ≃ Words ι n where
  toFun := fun ⟨g, hg⟩ ↦
    ⟨(b.repr g).toWord, (wordLength_basis b g).symm.trans hg, isReduced_toWord⟩
  invFun := fun w ↦ ⟨b.repr.symm (FreeGroup.mk w.val), by
    rw [wordLength_basis, b.repr.apply_symm_apply, toWord_mk, w.2.2.reduce_eq]
    exact w.2.1⟩
  left_inv := by intro g; apply Subtype.ext; simp only [mk_toWord, b.repr.symm_apply_apply]
  right_inv := by intro w; apply Subtype.ext; simp only [b.repr.apply_symm_apply, toWord_mk,
    w.2.2.reduce_eq]

private def splitBall (len : G → ℕ) (r : ℕ) :
    {g : G // len g ≤ r + 1} ≃ ({g : G // len g ≤ r} ⊕ {g : G // len g = r + 1}) where
  toFun g := if h : len g.val ≤ r then .inl ⟨g.val, h⟩ else .inr ⟨g.val, by have := g.2; omega⟩
  invFun := fun w ↦ match w with
    | .inl g => ⟨g.val, g.2.trans (Nat.le_succ r)⟩
    | .inr g => ⟨g.val, g.2.le⟩
  left_inv g := by
    dsimp only
    by_cases h : len g.val ≤ r <;> simp [h]
  right_inv := by
    rintro (g | g)
    · simp [g.2]
    · simp [g.2]

/-- For a free basis of finite rank $n$, the ball of radius $r$ has cardinality
$1 + 2n\sum_{j<r}(2n-1)^j$. There are $2n$ choices for the first signed letter in a
nonempty reduced word and $2n-1$ at each subsequent position. -/
theorem growth_eq_sum [Finite ι] (b : FreeGroupBasis ι G) (r : ℕ) :
    b.toGenerators.growth r =
      1 + 2 * Nat.card ι * ∑ j ∈ Finset.range r, (2 * Nat.card ι - 1) ^ j := by
  classical
  induction r with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero, Nat.add_zero]
      using b.toGenerators.growth_zero
  | succ r ih =>
    let _ := b.toGenerators.finite_wordLength_le r
    let _ : Finite {g : G // b.toGenerators.wordLength g = r + 1} :=
      Finite.of_equiv _ (sphereWords b (r + 1)).symm
    have he := Nat.card_congr (splitBall b.toGenerators.wordLength r)
    rw [Nat.card_sum] at he
    change b.toGenerators.growth (r + 1) = _
    rw [Group.Generators.growth, he, Nat.card_congr (sphereWords b (r + 1)), card_words_succ]
    change b.toGenerators.growth r + _ = _
    rw [ih, Finset.sum_range_succ, Nat.mul_add, Nat.add_assoc]

/-- A free basis of rank one gives word balls of size $2r+1$. -/
theorem growth_rank_one [Finite ι] (b : FreeGroupBasis ι G) (h : Nat.card ι = 1) (r : ℕ) :
    b.toGenerators.growth r = 2 * r + 1 := by
  rw [b.growth_eq_sum, h]
  simp [Nat.add_comm]

open Filter Topology

private noncomputable abbrev realRank (ι : Type*) : ℝ := Nat.card ι

private noncomputable abbrev exponentialBase (ι : Type*) : ℝ := 2 * realRank ι - 1

/-- For rank at least two, the same word-ball cardinality in geometric-series closed form. -/
theorem growth_eq_geom [Finite ι] (b : FreeGroupBasis ι G) (hn : 2 ≤ Nat.card ι) (r : ℕ) :
    (b.toGenerators.growth r : ℝ) =
      1 + (Nat.card ι : ℝ) / ((Nat.card ι : ℝ) - 1) * ((2 * (Nat.card ι : ℝ) - 1) ^ r - 1) := by
  have hnR : (2 : ℝ) ≤ Nat.card ι := by exact_mod_cast hn
  have hcast : ((2 * Nat.card ι - 1 : ℕ) : ℝ) = exponentialBase ι := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * Nat.card ι), Nat.cast_mul]
    norm_num [exponentialBase, realRank]
  have hq : exponentialBase ι ≠ 1 := by dsimp [exponentialBase, realRank]; linarith
  rw [b.growth_eq_sum, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum]
  simp only [Nat.cast_ofNat, Nat.cast_pow, hcast]
  rw [geom_sum_eq hq]
  have hn₀ : realRank ι - 1 ≠ 0 := by dsimp [realRank]; linarith
  have hq₀ : exponentialBase ι - 1 ≠ 0 := sub_ne_zero.mpr hq
  change 1 + 2 * realRank ι * ((exponentialBase ι ^ r - 1) / (exponentialBase ι - 1)) = _
  dsimp [exponentialBase, realRank] at hn₀ hq₀ ⊢
  field_simp [hn₀, hq₀]
  ring

private noncomputable def exponentialFactor (ι : Type*) : ℝ :=
  1 + realRank ι / (realRank ι - 1)

private theorem base_gt_one (hn : 2 ≤ Nat.card ι) : 1 < exponentialBase ι := by
  have h : (2 : ℝ) ≤ Nat.card ι := by exact_mod_cast hn
  dsimp [exponentialBase, realRank]
  linarith

private theorem factor_ge_one (hn : 2 ≤ Nat.card ι) : 1 ≤ exponentialFactor ι := by
  have h : (2 : ℝ) ≤ Nat.card ι := by exact_mod_cast hn
  have hsub : 0 < (Nat.card ι : ℝ) - 1 := by linarith
  exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hsub.le)

private theorem growth_bounds [Finite ι] (b : FreeGroupBasis ι G) (hn : 2 ≤ Nat.card ι) (r : ℕ) :
    exponentialBase ι ^ r ≤ (b.toGenerators.growth r : ℝ) ∧
      (b.toGenerators.growth r : ℝ) ≤ exponentialFactor ι * exponentialBase ι ^ r := by
  have hN : (2 : ℝ) ≤ Nat.card ι := by exact_mod_cast hn
  let c : ℝ := realRank ι / (realRank ι - 1)
  have hc : 1 ≤ c := (le_div_iff₀ (by dsimp [realRank]; linarith)).2
    (by dsimp [realRank]; linarith)
  have hp : 1 ≤ exponentialBase ι ^ r := one_le_pow₀ (base_gt_one hn).le
  rw [b.growth_eq_geom hn]
  change exponentialBase ι ^ r ≤ 1 + c * (exponentialBase ι ^ r - 1) ∧
    1 + c * (exponentialBase ι ^ r - 1) ≤ (1 + c) * exponentialBase ι ^ r
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hp)]
  · nlinarith only [hp, hc]

private theorem tendsto_rank_one_root :
    Tendsto (fun r : ℕ ↦ (2 * (r : ℝ) + 1) ^ ((r : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℕ ↦ 2 * (r : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro r
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have h' := (tendsto_rpow_div_mul_add 1 (1 / 2) (-1 / 2) (by norm_num)).comp h
  refine h'.congr ?_
  intro r
  have he : (1 / 2 : ℝ) * (2 * (r : ℝ) + 1) + -1 / 2 = (r : ℝ) := by ring
  simp only [Function.comp_apply]
  rw [he, one_div]

/-- The $r$th root of the word-ball cardinality tends to $2n-1$ for a finite free basis of
positive rank $n$. In rank one this limit is $1$. -/
theorem tendsto_growth_root [Finite ι] (b : FreeGroupBasis ι G) (hn : 1 ≤ Nat.card ι) :
    Tendsto (fun r : ℕ ↦ (b.toGenerators.growth r : ℝ) ^ ((r : ℝ)⁻¹)) atTop
      (𝓝 (2 * (Nat.card ι : ℝ) - 1)) := by
  rcases eq_or_lt_of_le hn with hn₁ | hn₂
  · have h : (Nat.card ι : ℝ) = 1 := by exact_mod_cast hn₁.symm
    rw [h, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    refine tendsto_rank_one_root.congr ?_
    intro r
    rw [b.growth_rank_one hn₁.symm]
    push_cast
    rfl
  · let q := exponentialBase ι
    let C := exponentialFactor ι
    change Tendsto _ atTop (𝓝 q)
    have hq : 0 ≤ q := zero_le_one.trans (base_gt_one hn₂).le
    have hC : (1 : ℝ) ≤ C := factor_ge_one hn₂
    have hC' : 0 < C := zero_lt_one.trans_le hC
    have hinv : Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun r : ℕ ↦ C ^ ((r : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow (a := C) (b := (0 : ℝ)) hC'.ne').tendsto.comp hinv
    have hu : Tendsto (fun r : ℕ ↦ C ^ ((r : ℝ)⁻¹) * q) atTop (𝓝 q) := by
      simpa only [one_mul] using ht.mul (tendsto_const_nhds (x := q))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have h := Real.rpow_le_rpow (pow_nonneg hq _) (growth_bounds b hn₂ r).1
        (by positivity : 0 ≤ (r : ℝ)⁻¹)
      rw [Real.pow_rpow_inv_natCast hq (by omega : r ≠ 0)] at h
      exact h
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have h := Real.rpow_le_rpow (Nat.cast_nonneg _) (growth_bounds b hn₂ r).2
        (by positivity : 0 ≤ (r : ℝ)⁻¹)
      rw [Real.mul_rpow hC'.le (pow_nonneg hq _),
        Real.pow_rpow_inv_natCast hq (by omega : r ≠ 0)] at h
      exact h

open MathlibExt.GroupTheory.FinitelyGeneratedBranchGroupsKourovka15Problem14Wanted
  (HasExponentialGrowth growthRate) in
/-- A group with a finite free basis of rank at least two has exponential growth for every
finite generating family, not just the free basis. Word-length comparison dilates radii by a
constant, and the resulting positive lower exponential rate survives this dilation. -/
theorem hasExponentialGrowth [Finite ι] (b : FreeGroupBasis ι G) (hn : 2 ≤ Nat.card ι) :
    HasExponentialGrowth G := by
  refine ⟨Group.fg_iff.mpr ⟨Set.range b.toGenerators.val, b.toGenerators.closure_eq_top,
    Set.finite_range _⟩, ?_⟩
  intro k P
  obtain ⟨K, hK⟩ := b.toGenerators.growth_le_growth_mul P P.finite_wordLength_le
  obtain ⟨L, hL⟩ := P.growth_le_growth_mul b.toGenerators b.toGenerators.finite_wordLength_le
  let q := exponentialBase ι
  let C := exponentialFactor ι
  have hq : 1 < q := base_gt_one hn
  have hq₀ : 0 ≤ q := zero_le_one.trans hq.le
  have hC : 1 ≤ C := factor_ge_one hn
  have hK₀ : 0 < K := by
    by_contra! hz
    have hzero : K = 0 := by omega
    have hh := hK 1
    rw [hzero, zero_mul, Group.Generators.growth_zero] at hh
    have hn' : (b.toGenerators.growth 1 : ℝ) ≤ 1 := by exact_mod_cast hh
    have he := (growth_bounds b hn 1).1
    rw [pow_one] at he
    exact hq.not_ge (he.trans hn')
  let u (r : ℕ) := (P.growth r : ℝ) ^ ((r : ℝ)⁻¹)
  have upper : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) u := by
    refine isBoundedUnder_of_eventually_le (a := C * q ^ L) ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hu := (Nat.cast_le.mpr (hL r)).trans (growth_bounds b hn (L * r)).2
    have he := Real.rpow_le_rpow (Nat.cast_nonneg _) hu (by positivity : 0 ≤ (r : ℝ)⁻¹)
    rw [Real.mul_rpow (zero_le_one.trans hC) (pow_nonneg hq₀ _), pow_mul,
      Real.pow_rpow_inv_natCast (pow_nonneg hq₀ _) (by omega : r ≠ 0)] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le hC (inv_le_one_of_one_le₀ (by exact_mod_cast hr)))
      (pow_nonneg hq₀ _))
  let a := q ^ ((K : ℝ)⁻¹)
  have lower : ∃ᶠ r in atTop, a ≤ u r := by
    rw [frequently_atTop]
    intro n
    let r := max n 1
    have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
    refine ⟨K * r, (le_max_left n 1).trans ?_, ?_⟩
    · have hKr : 1 * r ≤ K * r := Nat.mul_le_mul_right r hK₀
      simpa only [one_mul] using hKr
    · have hqg := (growth_bounds b hn r).1.trans (Nat.cast_le.mpr (hK r))
      have ha : a ^ (K * r) = q ^ r := by
        rw [pow_mul, show a ^ K = q from Real.rpow_inv_natCast_pow hq₀ hK₀.ne']
      have hc := Real.rpow_le_rpow (pow_nonneg hq₀ _) hqg
        (by positivity : 0 ≤ ((K * r : ℕ) : ℝ)⁻¹)
      rw [← ha, Real.pow_rpow_inv_natCast (by dsimp [a]; positivity) (Nat.mul_pos hK₀ hr).ne'] at hc
      exact hc
  have hx : 1 < a := Real.one_lt_rpow hq (by positivity)
  simpa only [growthRate, one_div, u, Group.Generators.growth] using
    hx.trans_le (le_limsup_of_frequently_le lower upper)

end FreeGroupBasis

namespace MathlibExt.GroupTheory.FreeGroupGrowthWanted

open MathlibExt.GroupTheory.FinitelyGeneratedBranchGroupsKourovka15Problem14Wanted
  (HasExponentialGrowth)

/-- The ball of radius `r` for the standard generator of the infinite cyclic group has `2r + 1`
elements, the integers of absolute value at most `r`. -/
private theorem intGenerators_growth (r : ℕ) :
    Group.Generators.intGenerators.growth r = 2 * r + 1 := by
  have e : {g : Multiplicative ℤ // Group.Generators.intGenerators.wordLength g ≤ r} ≃
      (Finset.Icc (-(r : ℤ)) r) :=
    { toFun := fun g => ⟨Multiplicative.toAdd g.1, by
        have h := g.2
        rw [← ofAdd_toAdd g.1, Group.Generators.wordLength_intGenerators] at h
        rw [Finset.mem_Icc]
        omega⟩
      invFun := fun k => ⟨Multiplicative.ofAdd k.1, by
        have h := Finset.mem_Icc.1 k.2
        rw [Group.Generators.wordLength_intGenerators]
        omega⟩
      left_inv := fun g => Subtype.ext (ofAdd_toAdd g.1)
      right_inv := fun k => Subtype.ext (toAdd_ofAdd k.1) }
  rw [Group.Generators.growth, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Int.card_Icc]
  omega

-- The frozen statement's binder hn is not referenced by name; this keeps its unused-variable
-- warning off.
set_option linter.unusedVariables false in
/-- **Growth of a free group with respect to a free basis.** For a basis indexed by `Fin n`
with `n ≥ 2`, the word-ball growth is both `1 + 2n ∑ j < r, (2n - 1)^j` and
`1 + n / (n - 1) ((2n - 1)^r - 1)`, and its reciprocal-radius roots converge to `2n - 1`.
Such groups have exponential growth. For the infinite cyclic group with its standard generator,
the growth is `2r + 1` and these roots converge to `1`. The finite index type records finite rank;
the closed form and roots are interpreted over the reals.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg, summer semester 2022,
version of July 29, 2022, Examples 5.1.2, 5.2.7 and 5.4.2,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public theorem growth_freeGroupBasis :
    (∀ (n : ℕ) (G : Type*) [Group G] (b : FreeGroupBasis (Fin n) G) (hn : 2 ≤ n),
      let P := b.toGenerators
      (∀ r : ℕ,
        P.growth r = 1 + 2 * n * (∑ j ∈ Finset.range r, (2 * n - 1) ^ j) ∧
        (P.growth r : ℝ) =
          1 + (n : ℝ) / ((n : ℝ) - 1) * ((2 * (n : ℝ) - 1) ^ r - 1)) ∧
      Filter.Tendsto (fun r : ℕ => (P.growth r : ℝ) ^ ((1 : ℝ) / r))
        Filter.atTop (nhds (2 * (n : ℝ) - 1)) ∧
      HasExponentialGrowth G) ∧
    (∀ r : ℕ, Group.Generators.intGenerators.growth r = 2 * r + 1) ∧
    Filter.Tendsto
      (fun r : ℕ => (Group.Generators.intGenerators.growth r : ℝ) ^ ((1 : ℝ) / r))
      Filter.atTop (nhds 1)
    := by
  refine ⟨?_, intGenerators_growth, ?_⟩
  · intro n G _ b hn
    dsimp only
    have hc : Nat.card (Fin n) = n := Nat.card_eq_fintype_card.trans (Fintype.card_fin n)
    have hn' : 2 ≤ Nat.card (Fin n) := by rw [hc]; exact hn
    refine ⟨fun r => ⟨?_, ?_⟩, ?_, b.hasExponentialGrowth hn'⟩
    · rw [b.growth_eq_sum, hc]
    · rw [b.growth_eq_geom hn', hc]
    · have h := b.tendsto_growth_root (by omega)
      rw [hc] at h
      simpa only [one_div] using h
  · have h1 : Nat.card Unit = 1 := Nat.card_unique
    have hb := (FreeGroupBasis.ofFreeGroup Unit).tendsto_growth_root (by rw [h1])
    rw [h1] at hb
    have he : (fun r : ℕ => (Group.Generators.intGenerators.growth r : ℝ) ^ ((1 : ℝ) / r)) =
        fun r : ℕ =>
          ((FreeGroupBasis.ofFreeGroup Unit).toGenerators.growth r : ℝ) ^ ((r : ℝ)⁻¹) := by
      funext r
      rw [intGenerators_growth, (FreeGroupBasis.ofFreeGroup Unit).growth_rank_one h1, one_div]
    rw [he]
    simpa only [Nat.cast_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num] using hb

end MathlibExt.GroupTheory.FreeGroupGrowthWanted
