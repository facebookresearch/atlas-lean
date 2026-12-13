/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Ordered packings of real intervals with prescribed lengths

Subtracting the sum of all preceding lengths from a left endpoint leaves only the unused
space accumulated before that interval. This works without a first index or immediate
predecessors, and allows lengths equal to zero.
-/

public section

open Set

namespace Real

variable {ι : Type*} [LinearOrder ι]

/-- **Ordered interval packing inside a window.**
For given lengths $w_i$, window size $L$, and left endpoints $x_i$, all intervals must have
$x_i\ge0$ and $x_i+w_i\le L$. If $i<j$, their endpoints must satisfy $x_i+w_i\le x_j$.
For positive lengths this places the disjoint open intervals in the given order, allowing
the right endpoint of one to equal the left endpoint of another.

Source: defined here. Jiří Lebl, *Basic Analysis I*, v6.3, §1.4, Exercise 1.4.7, p. 43,
https://www.jirka.org/ra/, asks for countability of disjoint open intervals, without fixing
their order or lengths. -/
@[expose] def IsOrderedIntervalPacking (w : ι → ℝ) (L : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i + w i ≤ L) ∧ ∀ i j, i < j → x i + w i ≤ x j

private noncomputable abbrev mass (w : ι → ℝ) (S : Set ι) := ∑' i, S.indicator w i

omit [LinearOrder ι] in
private lemma mass_union {w : ι → ℝ} (hs : Summable w) {S T : Set ι} (hd : Disjoint S T) :
    mass w (S ∪ T) = mass w S + mass w T := by
  simp only [mass, indicator_union_of_disjoint hd, (hs.indicator S).tsum_add (hs.indicator T)]

omit [LinearOrder ι] in
private lemma mass_mono {w : ι → ℝ} (hs : Summable w) (hw : ∀ i, 0 ≤ w i) {S T : Set ι}
    (h : S ⊆ T) : mass w S ≤ mass w T :=
  (hs.indicator S).tsum_le_tsum (indicator_le_indicator_of_subset h hw) (hs.indicator T)

private lemma mass_Iic {w : ι → ℝ} (hs : Summable w) (i : ι) :
    mass w (Iic i) = mass w (Iio i) + w i := by
  rw [← Iio_union_right, mass_union hs (disjoint_singleton_right.mpr (lt_irrefl i))]
  congr 1
  simp [mass, indicator_apply]

private lemma sum_inside {x w : ι → ℝ} (ho : ∀ i j, i < j → x i + w i ≤ x j) (F : Finset ι) :
    ∀ a b : ℝ, a ≤ b → (∀ i ∈ F, a ≤ x i) → (∀ i ∈ F, x i + w i ≤ b) →
      ∑ i ∈ F, w i ≤ b - a := by
  classical
  induction F using Finset.induction_on_max with
  | empty => intro a b hab _ _; simpa using sub_nonneg.mpr hab
  | insert k F hk ih =>
    intro a b _ ha hb
    have hk' : k ∉ F := fun h ↦ (lt_irrefl _) (hk k h)
    have hl := ih a (x k) (ha k (Finset.mem_insert_self ..))
      (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)) (fun i hi ↦ ho i k (hk i hi))
    rw [Finset.sum_insert hk']; linarith [hb k (Finset.mem_insert_self ..)]

private lemma mass_inside {x w : ι → ℝ} (hs : Summable w) (ho : ∀ i j, i < j → x i + w i ≤ x j)
    (S : Set ι) {a b : ℝ} (hab : a ≤ b) (ha : ∀ i ∈ S, a ≤ x i) (hb : ∀ i ∈ S, x i + w i ≤ b) :
    mass w S ≤ b - a := by
  classical
  apply (hs.indicator S).tsum_le_of_sum_le; intro F
  simp only [indicator_apply, ← Finset.sum_filter]
  exact sum_inside ho _ _ _ hab (fun i hi ↦ ha i (Finset.mem_filter.mp hi).2)
    (fun i hi ↦ hb i (Finset.mem_filter.mp hi).2)

/-- **Classification of ordered interval packings by cumulative unused space.**
Let nonnegative lengths on a linear order have finite sum $M$, and put $P_i=\sum_{j<i}w_j$.
The endpoints $x_i$ give an ordered packing in $[0,L]$ exactly when $x_i-P_i$ is
nondecreasing in $i$ and belongs to $[0,L-M]$ at every index.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §1.4, Exercise 1.4.7, p. 43,
https://www.jirka.org/ra/, poses countability, not the classification of all placements
with fixed lengths and order. -/
theorem orderedIntervalPacking_iff_monotone_slack {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : Summable w) (L : ℝ) :
    IsOrderedIntervalPacking w L x ↔
      Monotone (fun i ↦ x i - ∑' j : Iio i, w j) ∧
      ∀ i, x i - (∑' j : Iio i, w j) ∈ Icc 0 (L - ∑' j, w j) := by
  simp_rw [tsum_subtype]
  change IsOrderedIntervalPacking w L x ↔ Monotone (fun i ↦ x i - mass w (Iio i)) ∧ _
  have tot : mass w univ = ∑' i, w i := by simp [mass]
  constructor
  · rintro ⟨hbound, ho⟩
    have hm : Monotone x := fun i j hij ↦ hij.eq_or_lt.elim (fun e ↦ e ▸ le_rfl)
      (fun h ↦ (le_add_of_nonneg_right (hw i)).trans (ho i j h))
    constructor
    · intro i j hij
      have h₁ := mass_inside hs ho (Ico i j) (hm hij) (fun k hk ↦ hm hk.1)
        (fun k hk ↦ ho k j hk.2)
      have h₂ := mass_union (w := w) hs ((Iio_disjoint_Ici (le_refl i)).mono_right
        (show Ico i j ⊆ Ici i from fun _ h ↦ h.1))
      rw [Iio_union_Ico_eq_Iio hij] at h₂
      change x i - mass w (Iio i) ≤ x j - mass w (Iio j)
      linarith
    · intro i
      have h₁ := mass_inside hs ho (Iio i) (hbound i).1 (fun k _ ↦ (hbound k).1)
        (fun k hk ↦ ho k i hk)
      have h₂ := mass_inside hs ho (Ici i) (show x i ≤ L by linarith [(hbound i).2, hw i])
        (fun k hk ↦ hm hk) (fun k _ ↦ (hbound k).2)
      have h₃ := mass_union (w := w) hs (Iio_disjoint_Ici (le_refl i))
      rw [Iio_union_Ici, tot] at h₃
      change 0 ≤ x i - mass w (Iio i) ∧ x i - mass w (Iio i) ≤ L - ∑' j, w j
      constructor <;> linarith
  · rintro ⟨hmono, hbound⟩
    have hsl (i : ι) : x i - mass w (Iio i) ∈ Icc 0 (L - ∑' j, w j) := hbound i
    constructor
    · intro i
      have h₁ : 0 ≤ mass w (Iio i) := tsum_nonneg (fun k ↦ indicator_nonneg (fun j _ ↦ hw j) k)
      have h₂ := mass_mono hs hw (subset_univ (Iic i)); rw [mass_Iic hs, tot] at h₂
      constructor <;> linarith [(hsl i).1, (hsl i).2]
    · intro i j hij
      have h₁ := mass_mono hs hw (show Iic i ⊆ Iio j from fun _ h ↦ lt_of_le_of_lt h hij)
      rw [mass_Iic hs] at h₁
      have h₂ : x i - mass w (Iio i) ≤ x j - mass w (Iio j) := hmono hij.le
      linarith

/-- **Capacity and uniqueness for intervals with prescribed lengths and order.**
For a nonempty linearly ordered index set and summable nonnegative lengths of total $M$, an
ordered packing inside $[0,L]$ exists exactly when $M\le L$. It is unique exactly when
$M=L$. Both statements concern the left endpoints, including those of zero-length intervals.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §1.4, Exercise 1.4.7, p. 43,
https://www.jirka.org/ra/, gives no existence or uniqueness condition for prescribed lengths. -/
theorem exists_and_existsUnique_orderedIntervalPacking [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (L : ℝ) :
    ((∃ x, IsOrderedIntervalPacking w L x) ↔ (∑' i, w i) ≤ L) ∧
    ((∃! x, IsOrderedIntervalPacking w L x) ↔ (∑' i, w i) = L) := by
  let P (i : ι) := ∑' j : Iio i, w j
  let M := ∑' i, w i
  have pack (c : ℝ) (hc : c ∈ Icc 0 (L - M)) : IsOrderedIntervalPacking w L (fun i ↦ P i + c) := by
    apply (orderedIntervalPacking_iff_monotone_slack hw hs L).mpr
    simpa [P] using And.intro (monotone_const : Monotone (fun _ : ι ↦ c)) (fun _ : ι ↦ hc)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have feasible : (∃ x, IsOrderedIntervalPacking w L x) ↔ M ≤ L := by
    constructor
    · rintro ⟨x, hx⟩
      have h := ((orderedIntervalPacking_iff_monotone_slack hw hs L).mp hx).2 i₀
      exact sub_nonneg.mp (h.1.trans h.2)
    · intro h; exact ⟨_, pack 0 ⟨le_rfl, sub_nonneg.mpr h⟩⟩
  refine ⟨feasible, ⟨?_, ?_⟩⟩
  · intro h
    have hML := feasible.mp h.exists
    have eq := h.unique (pack 0 ⟨le_rfl, sub_nonneg.mpr hML⟩)
      (pack (L - M) ⟨sub_nonneg.mpr hML, le_rfl⟩)
    have hi := congrFun eq i₀
    change P i₀ + 0 = P i₀ + (L - M) at hi
    linarith
  · intro he
    obtain ⟨x, hx⟩ := feasible.mpr he.le
    refine ⟨x, hx, fun y hy ↦ ?_⟩
    funext i
    have h₁ := ((orderedIntervalPacking_iff_monotone_slack hw hs L).mp hx).2 i
    have h₂ := ((orderedIntervalPacking_iff_monotone_slack hw hs L).mp hy).2 i
    linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **Countable linear orders are exactly those admitting uniquely packable positive lengths.**
A nonempty linear order is countable if and only if one can assign strictly positive real
lengths to its elements so that there is exactly one ordered placement of the resulting
intervals in $[0,1]$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §1.4, Exercise 1.4.7, p. 43,
https://www.jirka.org/ra/, asks for countability of a disjoint collection, not a converse
that realizes a given order by choosing uniquely packable lengths. -/
theorem countable_iff_exists_positive_lengths_unique_packing [Nonempty ι] : Countable ι ↔
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∃! x, IsOrderedIntervalPacking w 1 x := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
    let v (i : ι) := (1 / 2 : ℝ) ^ f i
    have hv (i : ι) : 0 < v i := by dsimp [v]; positivity
    have hgeom := summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have hs : Summable v := hgeom.comp_injective hf
    obtain ⟨i⟩ := ‹Nonempty ι›
    let M := ∑' j, v j
    have hM : 0 < M := hs.tsum_pos (fun j ↦ (hv j).le) i (hv i)
    have hp (j : ι) : 0 < v j / M := div_pos (hv j) hM
    refine ⟨fun j ↦ v j / M, hp, ((exists_and_existsUnique_orderedIntervalPacking
      (fun j ↦ (hp j).le) (hs.div_const M) 1).2).mpr ?_⟩
    rw [tsum_div_const]; exact div_self hM.ne'
  · rintro ⟨w, hw, hu⟩
    obtain ⟨x, hx⟩ := hu.exists
    let I (i : ι) := Ioo (x i) (x i + w i)
    have hd : univ.PairwiseDisjoint I := by
      rw [pairwiseDisjoint_iff]
      rintro i _ j _ ⟨z, hi, hj⟩
      rcases lt_trichotomy i j with h | h | h
      · exact ((hi.2.trans_le (hx.2 i j h)).not_gt hj.1).elim
      · exact h
      · exact ((hj.2.trans_le (hx.2 j i h)).not_gt hi.1).elim
    exact countable_univ_iff.mp (hd.countable_of_isOpen (fun _ _ ↦ isOpen_Ioo)
      (fun i _ ↦ nonempty_Ioo.mpr (lt_add_of_pos_right _ (hw i))))

end Real
