/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.LinearCombination

/-!
# Random arcs on a circle: Stevens' gap census

Arcs of length `a` are dropped on a circle of circumference `1`, which is represented by `[0, 1)`
with arithmetic modulo `1` (`Int.fract`); their starting points `x i` are independent and uniform
on `[0, 1)` (`startLaw`). Arc `i` covers the points `y` with `Int.fract (y - x i) ≤ a`
(`IsCovered`). Among a finite set `P` of present arcs, arc `i` is followed by a gap
(`IsGapAfter`) when no other present arc starts in the window `(x i, x i + a]` modulo `1`; for
`0 < a < 1` this says exactly that the points just past the end of arc `i` are uncovered
(`isGapAfter_iff`). Stevens' theorem gives the law of the number `gapCount a x` of arcs followed by
a gap, and the probability that the arcs cover the whole circle.

## Main definitions

* `startLaw ι`: independent uniform starting points on `[0, 1)`, indexed by a finite type `ι`.
* `IsGapAfter a P x i`: arc `i` is followed by a gap among the present arcs `P`.
* `gapCount a x`: the number of arcs followed by a gap.
* `IsCovered a P x y`, `CoversCircle a P x`: a point lies on a present arc; every point does.

## Main results

* `MeasureTheory.measureReal_setOf_ncard_eq`: inclusion–exclusion for the probability that
  exactly `g` of finitely many measurable events occur.
* `isGapAfter_iff` and `coversCircle_iff`: for `0 < a < 1`, an arc is followed by a gap iff the
  circle just past its end is uncovered, and a nonempty set of present arcs covers the circle iff
  none of them is followed by a gap.
* `startLaw_setOf_forall_isGapAfter`: for `0 < a`, `k` specified arcs among `m` present arcs are
  each followed by a gap with probability `max (1 - k a) 0 ^ (m - 1)`.
* `measureReal_gapCount_eq` (Stevens' theorem): for `n ≥ 1` arcs and `0 < a < 1`,
  $P(G = g) = \binom{n}{g} \sum_{k = g}^{K} (-1)^{k-g} \binom{n-g}{k-g} (1 - k a)^{n-1}$ with
  $K = \min(n, \lfloor 1/a \rfloor)$.
* `measureReal_coversCircle_eq`: for `n ≥ 1` arcs and `0 < a < 1`, the circle is covered with
  probability $\sum_{k = 0}^{K} (-1)^k \binom{n}{k} (1 - k a)^{n-1}$.

## Implementation notes

The window probability is computed by a change of variables
(`MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image`). One specified arc is taken as an
anchor; cutting out the `k` windows contracts the circle to length `1 - k a`, and the map that
puts the windows back, at the place given by the number of specified arcs before each point, is
on each region a translation composed with a shear of determinant `1`. Ties between starting
points and points on the boundaries of these regions lie on finitely many hyperplanes.

## References

* M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA
  sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67
  (2013) 1141–1161, Sections 2.1 and 4.1.
* W. L. Stevens, *Solution to a geometrical problem in probability*, Annals of Eugenics 9 (1939)
  315–320.
-/

noncomputable section

namespace MeasureTheory

open Set

private lemma alt_choose_sum (s g : ℕ) :
    ∑ m ∈ Finset.range (s + 1), (s.choose m : ℝ) *
      (if g ≤ m then (-1 : ℝ) ^ (m - g) * (m.choose g : ℝ) else 0) =
        if s = g then 1 else 0 := by
  rcases lt_or_ge s g with h | h
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun m hm => ?_
    have : m < g := by simp at hm; omega
    simp [show ¬ g ≤ m by omega]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show g + t + 1 = g + (t + 1) by ring, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun m hm => by simp at hm; simp [show ¬ g ≤ m by omega]), zero_add]
    have : ∀ j ∈ Finset.range (t + 1), ((g + t).choose (g + j) : ℝ) *
        (if g ≤ g + j then (-1 : ℝ) ^ (g + j - g) * ((g + j).choose g : ℝ) else 0) =
          ((g + t).choose g : ℝ) * ((-1 : ℝ) ^ j * (t.choose j : ℝ)) := by
      intro j hj
      rw [ite_eq_left (by omega), show g + j - g = j by omega]
      have := Nat.choose_mul (n := g + t) (k := g + j) (s := g) (by omega)
      rw [show g + t - g = t by omega, show g + j - g = j by omega] at this
      have h' : ((g + t).choose (g + j) : ℝ) * ((g + j).choose g : ℝ) =
          ((g + t).choose g : ℝ) * (t.choose j : ℝ) := by exact_mod_cast this
      linear_combination (-1 : ℝ) ^ j * h'
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    have halt : ∑ j ∈ Finset.range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) =
        if t = 0 then 1 else 0 := by
      have := Int.alternating_sum_range_choose (n := t)
      exact_mod_cast this
    rw [halt]
    by_cases ht : t = 0
    · subst ht; simp
    · rw [ite_eq_right ht, ite_eq_right (by omega), mul_zero]


public section

/-- **Exactly `g` of finitely many events.** For a finite measure `μ`, measurable events
$A_i$ indexed by a finite type and $g \in \mathbb{N}$, inclusion–exclusion gives

$$\mu\{\omega : \#\{i : \omega \in A_i\} = g\} =
  \sum_{J,\ |J| \ge g} (-1)^{|J| - g} \binom{|J|}{g} \mu\Big(\bigcap_{i \in J} A_i\Big),$$

the sum running over the subsets `J` of the index type with at least `g` elements. -/
theorem measureReal_setOf_ncard_eq {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : κ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (g : ℕ) :
    μ.real {ω | {i | ω ∈ A i}.ncard = g} =
      ∑ J ∈ (Finset.univ : Finset κ).powerset with g ≤ J.card,
        (-1 : ℝ) ^ (J.card - g) * (J.card.choose g : ℝ) * μ.real (⋂ i ∈ J, A i) := by
  classical
  have hcount : ∀ ω, {i | ω ∈ A i}.ncard = (Finset.univ.filter fun i => ω ∈ A i).card := by
    intro ω
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  have hmeasS : MeasurableSet {ω | {i | ω ∈ A i}.ncard = g} := by
    have : {ω | {i | ω ∈ A i}.ncard = g} =
        (fun ω => ∑ i, (if ω ∈ A i then 1 else 0 : ℕ)) ⁻¹' {g} := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, hcount, Finset.card_filter]
    rw [this]
    exact (Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hA i) measurable_const measurable_const) (measurableSet_singleton g)
  have hmeasJ : ∀ J : Finset κ, MeasurableSet (⋂ i ∈ J, A i) := fun J =>
    MeasurableSet.biInter J.countable_toSet fun i _ => hA i
  have hpt : ∀ ω, {ω | {i | ω ∈ A i}.ncard = g}.indicator (1 : Ω → ℝ) ω =
      ∑ J ∈ (Finset.univ : Finset κ).powerset with g ≤ J.card,
        (-1 : ℝ) ^ (J.card - g) * (J.card.choose g : ℝ) *
          (⋂ i ∈ J, A i).indicator (1 : Ω → ℝ) ω := by
    intro ω
    set S := Finset.univ.filter fun i => ω ∈ A i
    have hind : ∀ J : Finset κ, (⋂ i ∈ J, A i).indicator (1 : Ω → ℝ) ω =
        if J ⊆ S then 1 else 0 := by
      intro J
      by_cases hJ : J ⊆ S
      · rw [ite_eq_left hJ, indicator_of_mem]
        · rfl
        · exact mem_iInter₂.2 fun i hi => by simpa [S] using hJ hi
      · rw [ite_eq_right hJ, indicator_of_notMem]
        intro hmem
        exact hJ fun i hi => by simpa [S] using mem_iInter₂.1 hmem i hi
    simp_rw [hind, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not _ (fun J => J ⊆ S)]
    rw [Finset.sum_eq_zero (s := Finset.filter (fun J => ¬ J ⊆ S) _)
      (fun J hJ => by simp only [Finset.mem_filter] at hJ; simp [hJ.2]), add_zero]
    have hfil : Finset.filter (fun J => J ⊆ S) (Finset.univ : Finset κ).powerset = S.powerset := by
      ext J; simp
    rw [hfil]
    have : ∀ J ∈ S.powerset, (if g ≤ J.card then
        (if J ⊆ S then (-1 : ℝ) ^ (J.card - g) * (J.card.choose g : ℝ) else 0) else 0) =
          (fun m => if g ≤ m then (-1 : ℝ) ^ (m - g) * (m.choose g : ℝ) else 0) J.card := by
      intro J hJ
      rw [ite_eq_left (Finset.mem_powerset.1 hJ)]
    rw [Finset.sum_congr rfl this,
      Finset.sum_powerset_apply_card
        (fun m => if g ≤ m then (-1 : ℝ) ^ (m - g) * (m.choose g : ℝ) else 0)]
    simp_rw [nsmul_eq_mul]
    rw [alt_choose_sum]
    by_cases h : S.card = g
    · rw [ite_eq_left h, indicator_of_mem (by simp only [mem_ofPred_eq, hcount]; exact h)]
      rfl
    · rw [ite_eq_right h, indicator_of_notMem (by simp only [mem_ofPred_eq, hcount]; exact h)]
  calc μ.real {ω | {i | ω ∈ A i}.ncard = g}
      = ∫ ω, {ω | {i | ω ∈ A i}.ncard = g}.indicator (1 : Ω → ℝ) ω ∂μ :=
        (integral_indicator_one hmeasS).symm
    _ = ∫ ω, ∑ J ∈ (Finset.univ : Finset κ).powerset with g ≤ J.card,
          (-1 : ℝ) ^ (J.card - g) * (J.card.choose g : ℝ) *
            (⋂ i ∈ J, A i).indicator (1 : Ω → ℝ) ω ∂μ := by
        congr 1; funext ω; exact hpt ω
    _ = _ := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun J _ => ?_
          rw [integral_const_mul, integral_indicator_one (hmeasJ J)]
        · intro J _
          exact ((integrable_const (1 : ℝ)).indicator (hmeasJ J)).const_mul _

end

end MeasureTheory

namespace ProbabilityTheory.RandomCircleArcs

open MeasureTheory Set

variable {ι : Type*}

@[expose] public section

/-- **Uniform starting points.** For a finite index type `ι`, `startLaw ι` is the law of starting
points `x : ι → ℝ` that are independent and uniformly distributed on `[0, 1)`, the circle of
circumference `1`: the product of the restrictions of Lebesgue measure to `[0, 1)`.

Source: M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA
sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67
(2013) 1141–1161, Section 4.1 (independently and identically distributed reads, through Stevens'
theorem for arcs with independent uniform positions). -/
def startLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => volume.restrict (Ico (0 : ℝ) 1)

/-- **Arc followed by a gap.** For arcs of length `a` with starting points `x : ι → ℝ` on the circle
`[0, 1)` (taken modulo `1`) and a finite set `P` of present arcs, arc `i` is followed by a gap when
no present arc starts in the window `(x i, x i + a]` modulo `1`: `Int.fract (x j - x i)` is not
in `(0, a]` for any `j ∈ P`; for `j = i` it is `0`, so arc `i` itself never counts. For
`0 < a < 1` this means that the points just past the end `x i + a` of arc `i` lie on no present
arc (`isGapAfter_iff`). -/
def IsGapAfter (a : ℝ) (P : Finset ι) (x : ι → ℝ) (i : ι) : Prop :=
  ∀ j ∈ P, Int.fract (x j - x i) ∉ Ioc 0 a

/-- **Number of gaps.** Stevens' formula counts the gaps of the coverage by the arcs they follow:
`gapCount a x` is the number of arcs `i` that are followed by a gap, all arcs being present
(`IsGapAfter a Finset.univ x i`).

Source: M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA
sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67
(2013) 1141–1161, Section 2.1, Theorem 1 (the number of gaps `B`, here with
`α = 1`). -/
def gapCount [Fintype ι] (a : ℝ) (x : ι → ℝ) : ℕ :=
  {i | IsGapAfter a Finset.univ x i}.ncard

/-- **Point lying on a present arc.** The point `y`, taken modulo `1`, lies on the closed arc from
`x i` to `x i + a` of some present arc `i ∈ P`: `Int.fract (y - x i) ≤ a`. -/
def IsCovered (a : ℝ) (P : Finset ι) (x : ι → ℝ) (y : ℝ) : Prop :=
  ∃ i ∈ P, Int.fract (y - x i) ≤ a

/-- **Present arcs covering the circle.** Every point of the circle lies on a present arc. -/
def CoversCircle (a : ℝ) (P : Finset ι) (x : ι → ℝ) : Prop :=
  ∀ y, IsCovered a P x y

end

section Machinery

variable [DecidableEq ι]

private theorem gap_sum {κ : Type*} (r : κ → ℝ) (a lo : ℝ) (S : Finset κ) :
    ∀ v : ℝ, S.Nonempty → (∀ i ∈ S, lo ≤ r i) →
      (∀ i ∈ S, ∀ j ∈ S, r i < r j → r i + a < r j) → (∀ i ∈ S, r i + a < v) →
      (∀ i ∈ S, ∀ j ∈ S, r i = r j → i = j) → lo + a * S.card < v := by
  classical
  induction S using Finset.induction_on_max_value r with
  | empty => intro v h; exact absurd h (by simp)
  | insert m S hmS hmax ih =>
    intro v _ hlo hgap hv hinj
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst hS
      have h1 := hlo m (by simp)
      have h2 := hv m (by simp)
      simp only [insert_empty_eq, Finset.card_singleton, Nat.cast_one]
      linarith
    · have hlt : ∀ x ∈ S, r x < r m := by
        intro x hx
        refine lt_of_le_of_ne (hmax x hx) fun h => hmS ?_
        rw [← hinj x (Finset.mem_insert_of_mem hx) m (Finset.mem_insert_self _ _) h]
        exact hx
      have h1 := ih (r m) hS (fun i hi => hlo i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj h => hgap i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) h)
        (fun i hi => hgap i (Finset.mem_insert_of_mem hi) m (Finset.mem_insert_self _ _) (hlt i hi))
        (fun i hi j hj h => hinj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) h)
      have h2 := hv m (Finset.mem_insert_self _ _)
      rw [Finset.card_insert_of_notMem hmS]
      push_cast
      linarith


private def cnt (I' : Finset ι) (z : ι → ℝ) (j : ι) : ℕ := (I'.filter fun i => z i < z j).card

private def sh (P I' : Finset ι) (i0 : ι) (z : ι → ℝ) (j : ι) : ℕ :=
  if j ∈ P ∧ j ≠ i0 then cnt I' z j + 1 else 0

private def Tm (a : ℝ) (P I' : Finset ι) (i0 : ι) (z : ι → ℝ) (j : ι) : ℝ :=
  z j + a * sh P I' i0 z j

private def Fm (a : ℝ) (P I' : Finset ι) (i0 : ι) (z : ι → ℝ) : ι → ℝ :=
  fun j => if j = i0 then z i0 else Int.fract (z i0 + Tm a P I' i0 z j)

private def rel (i0 : ι) (x : ι → ℝ) : ι → ℝ := fun j => Int.fract (x j - x i0)

private def Gm (a : ℝ) (P I' : Finset ι) (i0 : ι) (x : ι → ℝ) : ι → ℝ :=
  fun j => if j = i0 then x i0 else rel i0 x j - a * sh P I' i0 (rel i0 x) j

omit [DecidableEq ι] in
private lemma cnt_le (I' : Finset ι) (z : ι → ℝ) (j : ι) : cnt I' z j ≤ I'.card :=
  Finset.card_filter_le _ _

omit [DecidableEq ι] in
private lemma cnt_add_one_le (I' : Finset ι) (z : ι → ℝ) {j : ι} (hj : j ∈ I') :
    cnt I' z j + 1 ≤ I'.card := by
  have : (I'.filter fun i => z i < z j) ⊂ I' := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h ▸ hj
    simp at this
  exact Finset.card_lt_card this

omit [DecidableEq ι] in
private lemma cnt_mono (I' : Finset ι) (z : ι → ℝ) {p q : ι} (h : z p ≤ z q) :
    cnt I' z p ≤ cnt I' z q :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans_le h⟩

omit [DecidableEq ι] in
private lemma cnt_add_one_le_of_lt (I' : Finset ι) (z : ι → ℝ) {i q : ι} (hi : i ∈ I')
    (h : z i < z q) :
    cnt I' z i + 1 ≤ cnt I' z q := by
  have : (I'.filter fun l => z l < z i) ⊂ (I'.filter fun l => z l < z q) := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun l hl => ?_, fun he => ?_⟩
    · simp only [Finset.mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans h⟩
    · have : i ∈ (I'.filter fun l => z l < z q) := by simp [hi, h]
      rw [← he] at this
      simp at this
  exact Finset.card_lt_card this

omit [DecidableEq ι] in
private lemma cnt_congr (I' : Finset ι) {z w : ι → ℝ} {j : ι}
    (h : ∀ i ∈ I', (z i < z j ↔ w i < w j)) : cnt I' z j = cnt I' w j := by
  unfold cnt
  congr 1
  exact Finset.filter_congr h


private lemma fract_notMem_of_gt {u a : ℝ} (ha : 0 < a) (h1 : a < u) (h2 : u < 1) :
    Int.fract u ∉ Ioc 0 a := by
  rw [Int.fract_eq_self.2 ⟨by linarith, h2⟩]
  exact fun h => absurd h.2 (not_le.2 h1)

private lemma fract_notMem_of_neg {u a : ℝ} (h1 : -1 < u) (h2 : u < 0) (h3 : a < u + 1) :
    Int.fract u ∉ Ioc 0 a := by
  have : Int.fract u = u + 1 := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
  rw [this]
  exact fun h => absurd h.2 (not_le.2 h3)

private lemma fract_sub_fract_add (t u v : ℝ) :
    Int.fract (Int.fract (t + u) - Int.fract (t + v)) = Int.fract (u - v) := by
  rw [Int.fract_fract_sub, Int.fract_sub_fract]
  ring_nf

variable (a : ℝ) (P I : Finset ι) (i0 : ι)

private def box : Set (ι → ℝ) :=
  Set.univ.pi fun j => Ioo 0 (if j ∈ P ∧ j ≠ i0 then 1 - I.card * a else 1)

private def O1 : Set (ι → ℝ) :=
  {z | ∀ i ∈ I.erase i0, ∀ j ∈ P, j ≠ i0 → j ≠ i → z i ≠ z j}

variable {a P I i0}

private lemma mem_box_iff {z : ι → ℝ} : z ∈ box a P I i0 ↔
    ∀ j, 0 < z j ∧ z j < (if j ∈ P ∧ j ≠ i0 then 1 - I.card * a else 1) := by
  simp [box]

private lemma card_erase_eq (hi0 : i0 ∈ I) : ((I.erase i0).card : ℝ) = I.card - 1 := by
  rw [Finset.card_erase_of_mem hi0]
  have : 1 ≤ I.card := Finset.card_pos.2 ⟨i0, hi0⟩
  push_cast [this]
  ring

private lemma Tm_of_not {z : ι → ℝ} {j : ι} (h : ¬ (j ∈ P ∧ j ≠ i0)) :
    Tm a P (I.erase i0) i0 z j = z j := by
  simp [Tm, sh, h]

private lemma Tm_of_mem {z : ι → ℝ} {j : ι} (h : j ∈ P ∧ j ≠ i0) :
    Tm a P (I.erase i0) i0 z j = z j + a * (cnt (I.erase i0) z j + 1) := by
  simp [Tm, sh, h]

private lemma Tm_bounds (ha : 0 < a) (hi0 : i0 ∈ I) {z : ι → ℝ} (hz : z ∈ box a P I i0) {j : ι}
    (hj : j ∈ P ∧ j ≠ i0) :
    a < Tm a P (I.erase i0) i0 z j ∧ Tm a P (I.erase i0) i0 z j < 1 := by
  rw [Tm_of_mem hj]
  have hzj := (mem_box_iff.1 hz j)
  rw [ite_eq_left hj] at hzj
  have h1 : (cnt (I.erase i0) z j : ℝ) ≤ (I.erase i0).card := by exact_mod_cast cnt_le _ _ _
  rw [card_erase_eq hi0] at h1
  have h0 : (0 : ℝ) ≤ cnt (I.erase i0) z j := by positivity
  constructor <;> nlinarith

private lemma Tm_lt_one_sub (ha : 0 < a) (hi0 : i0 ∈ I) (hIP : I ⊆ P) {z : ι → ℝ}
    (hz : z ∈ box a P I i0) {i : ι} (hi : i ∈ I.erase i0) :
    Tm a P (I.erase i0) i0 z i < 1 - a := by
  have hi' : i ∈ P ∧ i ≠ i0 := ⟨hIP (Finset.mem_of_mem_erase hi), Finset.ne_of_mem_erase hi⟩
  rw [Tm_of_mem hi']
  have hzi := (mem_box_iff.1 hz i)
  rw [ite_eq_left hi'] at hzi
  have h1 : (cnt (I.erase i0) z i : ℝ) + 1 ≤ (I.erase i0).card := by
    exact_mod_cast cnt_add_one_le _ _ hi
  rw [card_erase_eq hi0] at h1
  nlinarith

private lemma Fm_eq_fract {z : ι → ℝ} (hz : z ∈ box a P I i0) (j : ι) :
    Fm a P (I.erase i0) i0 z j =
      Int.fract (z i0 + if j = i0 then 0 else Tm a P (I.erase i0) i0 z j) := by
  unfold Fm
  split_ifs with h
  · have := mem_box_iff.1 hz i0
    simp only [ne_eq, not_true_eq_false, and_false, ite_false] at this
    rw [add_zero, Int.fract_eq_self.2 ⟨this.1.le, this.2⟩]
  · rfl

private theorem Fm_mem (ha : 0 < a) (hi0 : i0 ∈ I) (hIP : I ⊆ P) {z : ι → ℝ}
    (hz : z ∈ box a P I i0) (hO : z ∈ O1 P I i0) :
    (∀ j, Fm a P (I.erase i0) i0 z j ∈ Ico 0 1) ∧
      ∀ i ∈ I, IsGapAfter a P (Fm a P (I.erase i0) i0 z) i := by
  set r : ι → ℝ := fun j => if j = i0 then 0 else Tm a P (I.erase i0) i0 z j with hr
  have hx : ∀ j, Fm a P (I.erase i0) i0 z j = Int.fract (z i0 + r j) := Fm_eq_fract hz
  refine ⟨fun j => by rw [hx]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  intro i hi j hj
  rw [hx, hx, fract_sub_fract_add]
  by_cases hji : j = i
  · rw [hji, sub_self, Int.fract_zero]
    exact fun h => lt_irrefl _ h.1
  by_cases hi0' : i = i0
  · subst hi0'
    have hj0 : j ≠ i := hji
    have hb := Tm_bounds ha hi0 hz ⟨hj, hj0⟩
    simp only [hr, ite_eq_right hj0, ite_true, sub_zero]
    exact fract_notMem_of_gt ha hb.1 hb.2
  · have hiI' : i ∈ I.erase i0 := Finset.mem_erase.2 ⟨hi0', hi⟩
    have hbi := Tm_bounds ha hi0 hz ⟨hIP hi, hi0'⟩
    have hli := Tm_lt_one_sub ha hi0 hIP hz hiI'
    simp only [hr, ite_eq_right hi0']
    by_cases hj0 : j = i0
    · simp only [ite_eq_left hj0, zero_sub]
      exact fract_notMem_of_neg (by linarith) (by linarith) (by linarith)
    · simp only [ite_eq_right hj0]
      have hbj := Tm_bounds ha hi0 hz ⟨hj, hj0⟩
      have hne : z i ≠ z j := hO i hiI' j hj hj0 hji
      rw [Tm_of_mem ⟨hj, hj0⟩, Tm_of_mem ⟨hIP hi, hi0'⟩]
      rw [Tm_of_mem ⟨hj, hj0⟩] at hbj
      rw [Tm_of_mem ⟨hIP hi, hi0'⟩] at hli hbi
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hc : (cnt (I.erase i0) z i : ℝ) + 1 ≤ cnt (I.erase i0) z j := by
          exact_mod_cast cnt_add_one_le_of_lt _ _ hiI' hlt
        have := mul_le_mul_of_nonneg_left hc ha.le
        exact fract_notMem_of_gt ha (by nlinarith) (by nlinarith)
      · have hc : (cnt (I.erase i0) z j : ℝ) ≤ cnt (I.erase i0) z i := by
          exact_mod_cast cnt_mono _ _ hlt.le
        have := mul_le_mul_of_nonneg_left hc ha.le
        exact fract_notMem_of_neg (by nlinarith) (by nlinarith) (by nlinarith)


private def O2 (a : ℝ) (P I : Finset ι) (i0 : ι) : Set (ι → ℝ) :=
  {z | ∀ j, j ≠ i0 → z i0 + Tm a P (I.erase i0) i0 z j ≠ 1}

private lemma Tm_lt_iff (ha : 0 < a) (hIP : I ⊆ P) {z : ι → ℝ} (hO : z ∈ O1 P I i0) {i j : ι}
    (hi : i ∈ I.erase i0) (hj : j ∈ P ∧ j ≠ i0) :
    Tm a P (I.erase i0) i0 z i < Tm a P (I.erase i0) i0 z j ↔ z i < z j := by
  by_cases hij : i = j
  · subst hij; simp
  have hi' : i ∈ P ∧ i ≠ i0 := ⟨hIP (Finset.mem_of_mem_erase hi), Finset.ne_of_mem_erase hi⟩
  rw [Tm_of_mem hi', Tm_of_mem hj]
  have hne : z i ≠ z j := hO i hi j hj.1 hj.2 (Ne.symm hij)
  constructor
  · intro h
    by_contra hle
    have hlt : z j < z i := lt_of_le_of_ne (not_lt.1 hle) (Ne.symm hne)
    have hc : (cnt (I.erase i0) z j : ℝ) ≤ cnt (I.erase i0) z i := by
      exact_mod_cast cnt_mono _ _ hlt.le
    have := mul_le_mul_of_nonneg_left hc ha.le
    linarith
  · intro h
    have hc : (cnt (I.erase i0) z i : ℝ) + 1 ≤ cnt (I.erase i0) z j := by
      exact_mod_cast cnt_add_one_le_of_lt _ _ hi h
    have := mul_le_mul_of_nonneg_left hc ha.le
    nlinarith

private lemma Tm_mem_Ioo (ha : 0 < a) (hi0 : i0 ∈ I) {z : ι → ℝ} (hz : z ∈ box a P I i0) {j : ι}
    (hj : j ≠ i0) : Tm a P (I.erase i0) i0 z j ∈ Ioo 0 1 := by
  by_cases hjP : j ∈ P
  · have := Tm_bounds ha hi0 hz ⟨hjP, hj⟩
    exact ⟨by linarith, this.2⟩
  · have hn : ¬ (j ∈ P ∧ j ≠ i0) := fun h => hjP h.1
    rw [Tm_of_not hn]
    have := mem_box_iff.1 hz j
    rw [ite_eq_right hn] at this
    exact this

private theorem Gm_Fm (ha : 0 < a) (hi0 : i0 ∈ I) (hIP : I ⊆ P) {z : ι → ℝ}
    (hz : z ∈ box a P I i0) (hO : z ∈ O1 P I i0) :
    Gm a P (I.erase i0) i0 (Fm a P (I.erase i0) i0 z) = z := by
  have hx := Fm_eq_fract hz
  have hrel : ∀ j, j ≠ i0 → rel i0 (Fm a P (I.erase i0) i0 z) j = Tm a P (I.erase i0) i0 z j := by
    intro j hj
    unfold rel
    rw [hx, hx, fract_sub_fract_add, ite_eq_right hj, ite_eq_left rfl, sub_zero,
      Int.fract_eq_self.2]
    have := Tm_mem_Ioo ha hi0 hz hj
    exact ⟨this.1.le, this.2⟩
  have hsh : ∀ j, j ≠ i0 → sh P (I.erase i0) i0 (rel i0 (Fm a P (I.erase i0) i0 z)) j =
      sh P (I.erase i0) i0 z j := by
    intro j hj
    unfold sh
    split_ifs with hjP
    · congr 1
      refine cnt_congr _ fun i hi => ?_
      rw [hrel i (Finset.ne_of_mem_erase hi), hrel j hj]
      exact Tm_lt_iff ha hIP hO hi hjP
    · rfl
  funext j
  unfold Gm
  split_ifs with hj
  · subst hj; simp [Fm]
  · rw [hrel j hj, hsh j hj, Tm]
    ring


omit [DecidableEq ι] in
private lemma cnt_split (I' : Finset ι) (r : ι → ℝ) {p q : ι} (h : r p < r q) :
    cnt I' r q = cnt I' r p + (I'.filter fun l => r p ≤ r l ∧ r l < r q).card := by
  classical
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hl, h1⟩
      by_cases h2 : r l < r p
      · exact Or.inl ⟨hl, h2⟩
      · exact Or.inr ⟨hl, not_lt.1 h2, h1⟩
    · rintro (⟨hl, h1⟩ | ⟨hl, _, h2⟩)
      · exact ⟨hl, h1.trans h⟩
      · exact ⟨hl, h2⟩
  · rw [Finset.disjoint_filter]
    intro l _ h1 h2
    linarith [h2.1]

omit [DecidableEq ι] in
private lemma cnt_add_card_ge (I' : Finset ι) (r : ι → ℝ) (j : ι) :
    cnt I' r j + (I'.filter fun l => r j ≤ r l).card = I'.card := by
  unfold cnt
  rw [← Finset.card_filter_add_card_filter_not (s := I') (fun l => r l < r j)]
  congr 2
  ext l
  simp

section inverse

variable {x : ι → ℝ} (hx01 : ∀ j, x j ∈ Ico 0 1) (hgap : ∀ i ∈ I, IsGapAfter a P x i)
  (hinj : ∀ i j, i ≠ j → x i ≠ x j) (hx0 : ∀ j, x j ≠ 0)
include hx01 hinj

omit [DecidableEq ι] in
private lemma rel_mem_Ioo {j : ι} (hj : j ≠ i0) : rel i0 x j ∈ Ioo 0 1 := by
  refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h => ?_, Int.fract_lt_one _⟩
  obtain ⟨-, -, n, hn⟩ := Int.fract_eq_iff.1 h.symm
  have h1 := hx01 j
  have h2 := hx01 i0
  have hn' : x j - x i0 = n := by linarith
  have : (n : ℝ) < 1 := by linarith [h1.2, h2.1]
  have : (-1 : ℝ) < n := by linarith [h1.1, h2.2]
  have : n = 0 := by
    have h3 : n < 1 := by exact_mod_cast ‹(n : ℝ) < 1›
    have h4 : -1 < n := by exact_mod_cast ‹(-1 : ℝ) < n›
    omega
  subst this
  exact hinj j i0 hj (by push_cast at hn'; linarith)

omit [DecidableEq ι] in
private lemma rel_inj {i j : ι} (hij : i ≠ j) : rel i0 x i ≠ rel i0 x j := by
  intro h
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h
  have h1 := hx01 i
  have h2 := hx01 j
  have hn' : x i - x j = n := by linarith
  have h3 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [h1.2, h2.1])
  have h4 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [h1.1, h2.2])
  have : n = 0 := by omega
  subst this
  exact hinj i j hij (by simpa [sub_eq_zero] using hn')

omit [DecidableEq ι] hx01 hinj in
private lemma fract_rel_sub (i j : ι) :
    Int.fract (rel i0 x j - rel i0 x i) = Int.fract (x j - x i) := by
  unfold rel
  rw [Int.fract_fract_sub, Int.fract_sub_fract]
  ring_nf

include hgap

omit [DecidableEq ι] hx01 hinj in
private lemma rel_gap {i j : ι} (hi : i ∈ I) (hj : j ∈ P)
    (hlt : rel i0 x i < rel i0 x j) : rel i0 x i + a < rel i0 x j := by
  have h := hgap i hi j hj
  rw [← fract_rel_sub (i0 := i0)] at h
  have h0 : 0 ≤ rel i0 x i := Int.fract_nonneg _
  have h1 : rel i0 x j < 1 := Int.fract_lt_one _
  rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩] at h
  by_contra hle
  exact h ⟨by linarith, by linarith⟩

private lemma rel_add_lt_one (hi0 : i0 ∈ I) (hIP : I ⊆ P) {i : ι} (hi : i ∈ I.erase i0) :
    rel i0 x i + a < 1 := by
  have hi0' : i ≠ i0 := Finset.ne_of_mem_erase hi
  have h := hgap i (Finset.mem_of_mem_erase hi) i0 (hIP hi0)
  rw [← fract_rel_sub (i0 := i0)] at h
  have hr := rel_mem_Ioo hx01 hinj hi0'
  have hr0 : rel i0 x i0 = 0 := by simp [rel]
  rw [hr0, zero_sub] at h
  have : Int.fract (-rel i0 x i) = 1 - rel i0 x i := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith [hr.2], by linarith [hr.1], -1, by push_cast; ring⟩
  rw [this] at h
  by_contra hle
  exact h ⟨by linarith [hr.2], by linarith⟩

private lemma rel_sub_cnt_lt (hIP : I ⊆ P) {p q : ι} (hq : q ∈ P)
    (hlt : rel i0 x p < rel i0 x q) :
    rel i0 x p - a * cnt (I.erase i0) (rel i0 x) p <
      rel i0 x q - a * cnt (I.erase i0) (rel i0 x) q := by
  rw [cnt_split _ _ hlt]
  push_cast
  set S := (I.erase i0).filter fun l => rel i0 x p ≤ rel i0 x l ∧ rel i0 x l < rel i0 x q
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS]; simp only [Finset.card_empty, Nat.cast_zero, add_zero]; linarith
  · have hmem : ∀ l ∈ S, l ∈ I.erase i0 ∧ rel i0 x p ≤ rel i0 x l ∧ rel i0 x l < rel i0 x q :=
      fun l hl => by simpa [S] using hl
    have := gap_sum (rel i0 x) a (rel i0 x p) S (rel i0 x q) hS
      (fun l hl => (hmem l hl).2.1)
      (fun l hl m hm h => rel_gap hgap (Finset.mem_of_mem_erase (hmem l hl).1)
        (hIP (Finset.mem_of_mem_erase (hmem m hm).1)) h)
      (fun l hl => rel_gap hgap (Finset.mem_of_mem_erase (hmem l hl).1) hq (hmem l hl).2.2)
      (fun l _ m _ h => by_contra fun hne => rel_inj hx01 hinj hne h)
    linarith


include hx0 in
private theorem Gm_spec (ha : 0 < a) (hi0 : i0 ∈ I) (hIP : I ⊆ P) :
    Gm a P (I.erase i0) i0 x ∈ box a P I i0 ∧ Gm a P (I.erase i0) i0 x ∈ O1 P I i0 ∧
      Gm a P (I.erase i0) i0 x ∈ O2 a P I i0 ∧
      Fm a P (I.erase i0) i0 (Gm a P (I.erase i0) i0 x) = x := by
  set r := rel i0 x with hr
  set z := Gm a P (I.erase i0) i0 x with hzdef
  have hr0 : r i0 = 0 := by simp [hr, rel]
  have hrI : ∀ {j}, j ≠ i0 → r j ∈ Ioo 0 1 := fun hj => rel_mem_Ioo hx01 hinj hj
  have hrinj : ∀ {i j}, i ≠ j → r i ≠ r j := fun h => rel_inj hx01 hinj h
  have hgap' : ∀ {i j}, i ∈ I → j ∈ P → r i < r j → r i + a < r j :=
    fun hi hj hlt => rel_gap hgap hi hj hlt
  have hzj : ∀ j, j ≠ i0 → z j = r j - a * sh P (I.erase i0) i0 r j := by
    intro j hj; simp [hzdef, Gm, hj, hr]
  have hzi0 : z i0 = x i0 := by simp [hzdef, Gm]
  have hshP : ∀ {j}, j ∈ P ∧ j ≠ i0 →
      (sh P (I.erase i0) i0 r j : ℝ) = cnt (I.erase i0) r j + 1 := by
    intro j hj; simp [sh, hj]
  have hmemI : ∀ {l}, l ∈ I.erase i0 → l ∈ I ∧ l ∈ P ∧ l ≠ i0 := fun hl =>
    ⟨Finset.mem_of_mem_erase hl, hIP (Finset.mem_of_mem_erase hl), Finset.ne_of_mem_erase hl⟩
  -- lower bound
  have hZ1 : ∀ {j}, j ∈ P → j ≠ i0 → 0 < r j - a * (cnt (I.erase i0) r j + 1) := by
    intro j hjP hj0
    set S := insert i0 ((I.erase i0).filter fun l => r l < r j) with hS
    have hcard : (S.card : ℝ) = cnt (I.erase i0) r j + 1 := by
      rw [hS, Finset.card_insert_of_notMem (by simp)]
      simp [cnt]
    have hmem : ∀ l ∈ S, l ∈ I ∧ l ∈ P ∧ r l < r j := by
      intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact ⟨hi0, hIP hi0, by rw [hr0]; exact (hrI hj0).1⟩
      · have := Finset.mem_filter.1 hl
        exact ⟨(hmemI this.1).1, (hmemI this.1).2.1, this.2⟩
    have := gap_sum r a 0 S (r j) ⟨i0, Finset.mem_insert_self _ _⟩
      (fun l _ => Int.fract_nonneg _)
      (fun l hl m hm h => hgap' (hmem l hl).1 (hmem m hm).2.1 h)
      (fun l hl => hgap' (hmem l hl).1 hjP (hmem l hl).2.2)
      (fun l _ m _ h => by_contra fun hne => hrinj hne h)
    rw [hcard] at this
    linarith
  -- upper bound
  have hZ2 : ∀ {j}, j ∈ P → j ≠ i0 → r j - a * (cnt (I.erase i0) r j + 1) < 1 - I.card * a := by
    intro j hjP hj0
    set S := (I.erase i0).filter fun l => r j ≤ r l with hS
    have hsum : (cnt (I.erase i0) r j : ℝ) + S.card = I.card - 1 := by
      rw [← card_erase_eq hi0]; exact_mod_cast cnt_add_card_ge _ _ _
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · rw [hSe, Finset.card_empty, Nat.cast_zero, add_zero] at hsum
      have := (hrI hj0).2
      nlinarith
    · have hmem : ∀ l ∈ S, l ∈ I ∧ l ∈ I.erase i0 ∧ r j ≤ r l := by
        intro l hl
        have := Finset.mem_filter.1 hl
        exact ⟨(hmemI this.1).1, this.1, this.2⟩
      have := gap_sum r a (r j) S 1 hSne (fun l hl => (hmem l hl).2.2)
        (fun l hl m hm h => hgap' (hmem l hl).1 (hmemI (hmem m hm).2.1).2.1 h)
        (fun l hl => rel_add_lt_one hx01 hgap hinj hi0 hIP (hmem l hl).2.1)
        (fun l _ m _ h => by_contra fun hne => hrinj hne h)
      nlinarith
  -- order
  have hlt_of : ∀ {p q}, p ∈ P ∧ p ≠ i0 → q ∈ P ∧ q ≠ i0 → r p < r q → z p < z q := by
    intro p q hp hq h
    rw [hzj p hp.2, hzj q hq.2, hshP hp, hshP hq]
    have := rel_sub_cnt_lt hx01 hgap hinj hIP hq.1 h
    linarith
  have hcnt : ∀ {j}, j ∈ P ∧ j ≠ i0 → cnt (I.erase i0) z j = cnt (I.erase i0) r j := by
    intro j hj
    refine cnt_congr _ fun i hi => ?_
    have hi' := hmemI hi
    by_cases hij : i = j
    · subst hij; simp
    constructor
    · intro h
      rcases lt_or_gt_of_ne (hrinj hij) with h' | h'
      · exact h'
      · exact absurd (hlt_of hj ⟨hi'.2.1, hi'.2.2⟩ h') (not_lt.2 h.le)
    · exact hlt_of ⟨hi'.2.1, hi'.2.2⟩ hj
  have hsh : ∀ j, sh P (I.erase i0) i0 z j = sh P (I.erase i0) i0 r j := by
    intro j
    unfold sh
    split_ifs with hj
    · rw [hcnt hj]
    · rfl
  have hTm : ∀ j, j ≠ i0 → Tm a P (I.erase i0) i0 z j = r j := by
    intro j hj
    rw [Tm, hsh, hzj j hj]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_box_iff]
    intro j
    by_cases hj0 : j = i0
    · subst hj0
      simp only [ne_eq, not_true_eq_false, and_false, ite_false, hzi0]
      exact ⟨lt_of_le_of_ne (hx01 _).1 (Ne.symm (hx0 _)), (hx01 _).2⟩
    by_cases hjP : j ∈ P
    · rw [ite_eq_left ⟨hjP, hj0⟩, hzj j hj0, hshP ⟨hjP, hj0⟩]
      exact ⟨hZ1 hjP hj0, hZ2 hjP hj0⟩
    · have hn : ¬ (j ∈ P ∧ j ≠ i0) := fun h => hjP h.1
      rw [ite_eq_right hn, hzj j hj0]
      simp only [sh, hn, ite_false, Nat.cast_zero, mul_zero, sub_zero]
      exact hrI hj0
  · intro i hi j hjP hj0 hji he
    have hi' := hmemI hi
    rcases lt_or_gt_of_ne (hrinj (Ne.symm hji)) with h | h
    · exact absurd he (ne_of_lt (hlt_of ⟨hi'.2.1, hi'.2.2⟩ ⟨hjP, hj0⟩ h))
    · exact absurd he.symm (ne_of_lt (hlt_of ⟨hjP, hj0⟩ ⟨hi'.2.1, hi'.2.2⟩ h))
  · intro j hj0 he
    rw [hTm j hj0, hzi0] at he
    have : Int.fract (x j - x i0) = 1 - x i0 := by rw [hr] at he; simp only [rel] at he; linarith
    obtain ⟨-, -, n, hn⟩ := Int.fract_eq_iff.1 this
    have h1 := hx01 j
    have h3 : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by linarith [h1.2])
    have h4 : -2 < n := by exact_mod_cast (show (-2 : ℝ) < n by linarith [h1.1])
    have : n = -1 := by omega
    subst this
    exact hx0 j (by push_cast at hn; linarith)
  · funext j
    unfold Fm
    split_ifs with hj0
    · subst hj0; exact hzi0
    · rw [hTm j hj0, hzi0, hr]
      simp only [rel]
      rw [Int.fract_eq_iff]
      refine ⟨(hx01 j).1, (hx01 j).2, -⌊x j - x i0⌋, ?_⟩
      rw [Int.fract]
      push_cast
      ring

end inverse


section measure

variable [Fintype ι]

private def shearMatrix (i0 : ι) : Matrix ι ι ℝ :=
  1 + Matrix.replicateCol Unit (fun j => if j = i0 then (0 : ℝ) else 1) *
    Matrix.replicateRow Unit (Pi.single i0 (1 : ℝ))

private def shear (i0 : ι) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (shearMatrix i0))

private lemma shear_apply (i0 : ι) (w : ι → ℝ) (j : ι) :
    shear i0 w j = w j + (if j = i0 then 0 else 1) * w i0 := by
  simp [shear, shearMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, ite_mul]

private lemma det_shear (i0 : ι) : (shear i0).det = 1 := by
  rw [ContinuousLinearMap.det, shear, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin',
    shearMatrix, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, Pi.single_apply]
  rw [Finset.sum_eq_zero]
  · simp
  · intro x _
    split_ifs <;> simp

end measure


section measure2

variable [Fintype ι]

omit [Fintype ι] in
private lemma eventually_cnt_eq {z : ι → ℝ} (hO : z ∈ O1 P I i0) {j : ι} (hj : j ∈ P ∧ j ≠ i0) :
    ∀ᶠ w in nhds z, cnt (I.erase i0) w j = cnt (I.erase i0) z j := by
  have : ∀ᶠ w in nhds z, ∀ i ∈ I.erase i0, (w i < w j ↔ z i < z j) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    by_cases hij : i = j
    · subst hij; simp
    rcases lt_or_gt_of_ne (hO i hi j hj.1 hj.2 (Ne.symm hij)) with h | h
    · filter_upwards [(isOpen_lt (continuous_apply i) (continuous_apply j)).mem_nhds h] with w hw
      exact iff_of_true hw h
    · filter_upwards [(isOpen_lt (continuous_apply j) (continuous_apply i)).mem_nhds h] with w hw
      exact iff_of_false (not_lt.2 hw.le) (not_lt.2 h.le)
  filter_upwards [this] with w hw
  exact cnt_congr _ hw

omit [Fintype ι] in
private lemma eventually_sh_eq [Finite ι] {z : ι → ℝ} (hO : z ∈ O1 P I i0) :
    ∀ᶠ w in nhds z, ∀ j, sh P (I.erase i0) i0 w j = sh P (I.erase i0) i0 z j := by
  rw [Filter.eventually_all]
  intro j
  by_cases hj : j ∈ P ∧ j ≠ i0
  · filter_upwards [eventually_cnt_eq hO hj] with w hw
    simp [sh, hj, hw]
  · exact Filter.Eventually.of_forall fun w => by simp [sh, hj]

omit [DecidableEq ι] [Fintype ι] in
private lemma eventually_floor_eq {f : (ι → ℝ) → ℝ} (hf : Continuous f) {z : ι → ℝ} (h0 : 0 < f z)
    (h2 : f z < 2) (h1 : f z ≠ 1) : ∀ᶠ w in nhds z, ⌊f w⌋ = ⌊f z⌋ := by
  rcases lt_or_gt_of_ne h1 with h | h
  · have hz : ⌊f z⌋ = 0 := Int.floor_eq_iff.2 ⟨by simpa using h0.le, by simpa using h⟩
    filter_upwards [(isOpen_Ioo.preimage hf).mem_nhds (show f z ∈ Ioo 0 1 from ⟨h0, h⟩)] with w hw
    rw [hz, Int.floor_eq_iff]
    exact ⟨by simpa using hw.1.le, by simpa using hw.2⟩
  · have hz : ⌊f z⌋ = 1 := Int.floor_eq_iff.2 ⟨by simpa using h.le, by norm_num; linarith⟩
    filter_upwards [(isOpen_Ioo.preimage hf).mem_nhds (show f z ∈ Ioo 1 2 from ⟨h, h2⟩)] with w hw
    rw [hz, Int.floor_eq_iff]
    exact ⟨by simpa using hw.1.le, by norm_num; linarith [hw.2]⟩

private lemma hasFDerivAt_Fm (ha : 0 < a) (hi0 : i0 ∈ I) {z : ι → ℝ} (hz : z ∈ box a P I i0)
    (hO1 : z ∈ O1 P I i0) (hO2 : z ∈ O2 a P I i0) :
    HasFDerivAt (Fm a P (I.erase i0) i0) (shear i0) z := by
  set v : ι → ℝ := fun j => if j = i0 then 0 else
    a * sh P (I.erase i0) i0 z j - ⌊z i0 + Tm a P (I.erase i0) i0 z j⌋ with hv
  have hlin : HasFDerivAt (fun w => shear i0 w + v) (shear i0) z :=
    (shear i0).hasFDerivAt.add_const v
  refine hlin.congr_of_eventuallyEq ?_
  have hz0 : 0 < z i0 ∧ z i0 < 1 := by
    have := mem_box_iff.1 hz i0
    simpa using this
  have hfl : ∀ᶠ w in nhds z, ∀ j, j ≠ i0 →
      ⌊w i0 + w j + a * sh P (I.erase i0) i0 z j⌋ = ⌊z i0 + Tm a P (I.erase i0) i0 z j⌋ := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j = i0
    · exact Filter.Eventually.of_forall fun w h => absurd hj h
    have hc : Continuous fun w : ι → ℝ => w i0 + w j + a * sh P (I.erase i0) i0 z j := by
      fun_prop
    have hb := Tm_mem_Ioo ha hi0 hz hj
    have hne := hO2 j hj
    have := eventually_floor_eq hc (z := z) (by simp only [Tm] at hb ⊢; linarith [hb.1])
      (by simp only [Tm] at hb ⊢; linarith [hb.2])
      (by simp only [Tm] at hne ⊢; rwa [add_assoc])
    filter_upwards [this] with w hw
    intro _
    rw [hw, Tm, add_assoc]
  filter_upwards [eventually_sh_eq hO1, hfl] with w hsh hfl'
  funext j
  simp only [Pi.add_apply, shear_apply, Fm]
  by_cases hj : j = i0
  · subst hj; simp [hv]
  · rw [ite_eq_right hj, ite_eq_right hj, Tm, hsh j, Int.fract, ← add_assoc, hfl' j hj]
    simp only [hv, ite_eq_right hj]
    ring

omit [DecidableEq ι] [Fintype ι] in
private lemma measurable_cnt (I' : Finset ι) (j : ι) :
    Measurable fun z : ι → ℝ => (cnt I' z j : ℝ) := by
  have : (fun z : ι → ℝ => (cnt I' z j : ℝ)) =
      fun z => ∑ i ∈ I', if z i < z j then (1 : ℝ) else 0 := by
    funext z
    simp only [cnt, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [this]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)) measurable_const
    measurable_const

omit [Fintype ι] in
private lemma measurable_Tm (j : ι) : Measurable fun z : ι → ℝ => Tm a P (I.erase i0) i0 z j := by
  by_cases h : j ∈ P ∧ j ≠ i0
  · have : (fun z : ι → ℝ => Tm a P (I.erase i0) i0 z j) =
        fun z => z j + a * ((cnt (I.erase i0) z j : ℝ) + 1) := by
      funext z; exact Tm_of_mem h
    rw [this]
    exact (measurable_pi_apply j).add (measurable_const.mul
      ((measurable_cnt _ j).add measurable_const))
  · have : (fun z : ι → ℝ => Tm a P (I.erase i0) i0 z j) = fun z => z j := by
      funext z; exact Tm_of_not h
    rw [this]
    exact measurable_pi_apply j

omit [Fintype ι] in
private lemma measurableSet_O2 [Finite ι] : MeasurableSet (O2 a P I i0) := by
  have : O2 a P I i0 = ⋂ j, {z | j ≠ i0 → z i0 + Tm a P (I.erase i0) i0 z j ≠ 1} := by
    ext; simp [O2]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : j = i0
  · simp [hj]
  · simp only [ne_eq, hj, not_false_eq_true, forall_const]
    exact ((measurable_pi_apply i0).add (measurable_Tm j)) (measurableSet_singleton 1).compl

omit [Fintype ι] in
private lemma isOpen_O1 : IsOpen (O1 P I i0) := by
  have : O1 P I i0 = ⋂ i ∈ I.erase i0, ⋂ j ∈ P, {z : ι → ℝ | j ≠ i0 → j ≠ i → z i ≠ z j} := by
    ext; simp [O1]
  rw [this]
  refine isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ => ?_
  by_cases h : j ≠ i0 ∧ j ≠ i
  · simp only [h.1, h.2, ne_eq, not_false_eq_true, forall_const]
    exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  · have : {z : ι → ℝ | j ≠ i0 → j ≠ i → z i ≠ z j} = univ := by
      ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro h1 h2; exact absurd ⟨h1, h2⟩ h
    rw [this]; exact isOpen_univ

omit [DecidableEq ι] in
private lemma volume_setOf_sum_eq (u : ι → ℝ) (hu : u ≠ 0) (c : ℝ) :
    volume {z : ι → ℝ | ∑ k, u k * z k = c} = 0 := by
  classical
  obtain ⟨k, hk0⟩ := Function.ne_iff.1 hu
  have hk : u k ≠ 0 := by simpa using hk0
  set ℓ : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ k, u k • LinearMap.proj k with hℓ
  have hℓz : ∀ z, ℓ z = ∑ k, u k * z k := fun z => by simp [hℓ]
  set p : ι → ℝ := Pi.single k (c / u k)
  have hp : ℓ p = c := by
    rw [hℓz]; simp [p, Pi.single_apply]; field_simp
  have hset : {z : ι → ℝ | ∑ k, u k * z k = c} =
      (fun z => z + -p) ⁻¹' (LinearMap.ker ℓ : Set (ι → ℝ)) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add, map_neg,
      hp, ← hℓz]
    constructor <;> intro h <;> linarith
  rw [hset, measure_preimage_add_right]
  refine Measure.addHaar_submodule volume _ fun htop => hk ?_
  have : Pi.single k (1 : ℝ) ∈ LinearMap.ker ℓ := by rw [htop]; trivial
  rw [LinearMap.mem_ker, hℓz] at this
  simpa [Pi.single_apply] using this

omit [DecidableEq ι] in
private lemma volume_setOf_eq_null {i j : ι} (hij : i ≠ j) :
    volume {z : ι → ℝ | z i = z j} = 0 := by
  classical
  have := volume_setOf_sum_eq (Pi.single i (1 : ℝ) - Pi.single j 1)
    (fun h => by have := congrFun h i; simp [hij] at this) 0
  convert this using 2
  ext z
  simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, sub_eq_zero]

end measure2


section main

variable [Fintype ι]

omit [DecidableEq ι] in
private lemma volume_setOf_add_eq_null {i j : ι} (hij : i ≠ j) (d : ℝ) :
    volume {z : ι → ℝ | z i + z j = d} = 0 := by
  classical
  have := volume_setOf_sum_eq (Pi.single i (1 : ℝ) + Pi.single j 1)
    (fun h => by have := congrFun h i; simp [hij] at this) d
  convert this using 2
  ext z
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]

omit [DecidableEq ι] in
private lemma volume_setOf_eq_zero_null (j : ι) : volume {z : ι → ℝ | z j = 0} = 0 := by
  classical
  have := volume_setOf_sum_eq (Pi.single j (1 : ℝ))
    (fun h => by have := congrFun h j; simp at this) 0
  convert this using 2
  ext z
  simp [Pi.single_apply]

omit [DecidableEq ι] [Fintype ι] in
private lemma measurableSet_box [Countable ι] (a : ℝ) (P I : Finset ι) (i0 : ι)
    [DecidableEq ι] :
    MeasurableSet (box a P I i0) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

private lemma volume_box (hi0 : i0 ∈ I) (hIP : I ⊆ P) :
    volume (box a P I i0) = ENNReal.ofReal (1 - I.card * a) ^ (P.card - 1) := by
  rw [box, Real.volume_pi_Ioo]
  have : ∀ j, ENNReal.ofReal ((if j ∈ P ∧ j ≠ i0 then 1 - I.card * a else 1) - 0) =
      if j ∈ P.erase i0 then ENNReal.ofReal (1 - I.card * a) else 1 := by
    intro j
    by_cases h : j ∈ P ∧ j ≠ i0
    · rw [ite_eq_left h, ite_eq_left (Finset.mem_erase.2 ⟨h.2, h.1⟩), sub_zero]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨Finset.mem_of_mem_erase h',
        Finset.ne_of_mem_erase h'⟩), sub_zero, ENNReal.ofReal_one]
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
    Finset.card_erase_of_mem (hIP hi0)]

omit [DecidableEq ι] in
private theorem volume_gapAfter (ha : 0 < a) (hIP : I ⊆ P) (hI : I.Nonempty) :
    volume {x : ι → ℝ | (∀ j, x j ∈ Ico 0 1) ∧ ∀ i ∈ I, IsGapAfter a P x i} =
      ENNReal.ofReal (1 - I.card * a) ^ (P.card - 1) := by
  classical
  obtain ⟨i0, hi0⟩ := hI
  set A := {x : ι → ℝ | (∀ j, x j ∈ Ico 0 1) ∧ ∀ i ∈ I, IsGapAfter a P x i}
  set s := box a P I i0 ∩ O1 P I i0 ∩ O2 a P I i0 with hsdef
  have hs : MeasurableSet s :=
    ((measurableSet_box a P I i0).inter isOpen_O1.measurableSet).inter measurableSet_O2
  have hderiv : ∀ z ∈ s, HasFDerivWithinAt (Fm a P (I.erase i0) i0) (shear i0) s z :=
    fun z hz => (hasFDerivAt_Fm ha hi0 hz.1.1 hz.1.2 hz.2).hasFDerivWithinAt
  have hinj : InjOn (Fm a P (I.erase i0) i0) s := fun z hz w hw h => by
    rw [← Gm_Fm ha hi0 hIP hz.1.1 hz.1.2, h, Gm_Fm ha hi0 hIP hw.1.1 hw.1.2]
  have hcov := lintegral_abs_det_fderiv_eq_addHaar_image volume hs hderiv hinj
  simp only [det_shear, abs_one, ENNReal.ofReal_one, lintegral_const, one_mul,
    Measure.restrict_apply_univ] at hcov
  have himg : Fm a P (I.erase i0) i0 '' s ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    exact Fm_mem ha hi0 hIP hz.1.1 hz.1.2
  set N := (⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {x : ι → ℝ | x i = x j}) ∪ ⋃ j, {x : ι → ℝ | x j = 0}
    with hNdef
  have hN : volume N = 0 := by
    refine measure_union_null ?_ ?_
    · refine measure_iUnion_null fun i => measure_iUnion_null fun j =>
        measure_iUnion_null fun hij => volume_setOf_eq_null hij
    · exact measure_iUnion_null fun j => volume_setOf_eq_zero_null j
  have hA : A ⊆ Fm a P (I.erase i0) i0 '' s ∪ N := by
    intro x hx
    by_cases hxN : x ∈ N
    · exact Or.inr hxN
    · left
      have hinjx : ∀ i j, i ≠ j → x i ≠ x j := fun i j hij h =>
        hxN (Or.inl (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij, h⟩⟩⟩))
      have hx0 : ∀ j, x j ≠ 0 := fun j h => hxN (Or.inr (mem_iUnion.2 ⟨j, h⟩))
      obtain ⟨h1, h2, h3, h4⟩ := Gm_spec hx.1 hx.2 hinjx hx0 ha hi0 hIP
      exact ⟨Gm a P (I.erase i0) i0 x, ⟨⟨h1, h2⟩, h3⟩, h4⟩
  set M := (⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {z : ι → ℝ | z i = z j}) ∪
    ⋃ j, ⋃ (_ : j ≠ i0), ⋃ m : Fin (Fintype.card ι + 2),
      {z : ι → ℝ | z i0 + z j = 1 - a * (m : ℕ)} with hMdef
  have hM : volume M = 0 := by
    refine measure_union_null ?_ ?_
    · refine measure_iUnion_null fun i => measure_iUnion_null fun j =>
        measure_iUnion_null fun hij => volume_setOf_eq_null hij
    · exact measure_iUnion_null fun j => measure_iUnion_null fun hj =>
        measure_iUnion_null fun m => volume_setOf_add_eq_null (Ne.symm hj) _
  have hboxM : box a P I i0 ⊆ s ∪ M := by
    intro z hz
    by_cases h1 : z ∈ O1 P I i0
    · by_cases h2 : z ∈ O2 a P I i0
      · exact Or.inl ⟨⟨hz, h1⟩, h2⟩
      · right; right
        simp only [O2, mem_ofPred_eq, not_forall, not_not] at h2
        obtain ⟨j, hj, he⟩ := h2
        have hsh : sh P (I.erase i0) i0 z j < Fintype.card ι + 2 := by
          unfold sh
          split_ifs
          · have := cnt_le (I.erase i0) z j
            have := Finset.card_le_univ (I.erase i0)
            omega
          · omega
        refine mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, mem_iUnion.2 ⟨⟨_, hsh⟩, ?_⟩⟩⟩
        simp only [mem_ofPred_eq]
        rw [Tm] at he
        linarith
    · right; left
      simp only [O1, mem_ofPred_eq, not_forall, not_not] at h1
      obtain ⟨i, hi, j, -, -, hji, he⟩ := h1
      exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨Ne.symm hji, he⟩⟩⟩
  have hsbox : volume s = volume (box a P I i0) := by
    refine le_antisymm (measure_mono fun z hz => hz.1.1) ?_
    calc volume (box a P I i0) ≤ volume (s ∪ M) := measure_mono hboxM
      _ ≤ volume s + volume M := measure_union_le _ _
      _ = volume s := by rw [hM, add_zero]
  calc volume A = volume (Fm a P (I.erase i0) i0 '' s) := by
        refine le_antisymm ?_ (measure_mono himg)
        calc volume A ≤ volume (Fm a P (I.erase i0) i0 '' s ∪ N) := measure_mono hA
          _ ≤ volume (Fm a P (I.erase i0) i0 '' s) + volume N := measure_union_le _ _
          _ = _ := by rw [hN, add_zero]
    _ = volume s := hcov.symm
    _ = volume (box a P I i0) := hsbox
    _ = _ := volume_box hi0 hIP

end main

omit [DecidableEq ι] in
private lemma fract_shift (x : ι → ℝ) (i j : ι) (u : ℝ) :
    Int.fract (x i + u - x j) = Int.fract (u - Int.fract (x j - x i)) := by
  rw [Int.fract_sub_fract]; ring_nf

section startLaw

variable [Fintype ι]

omit [DecidableEq ι] in
private lemma startLaw_eq :
    startLaw ι = volume.restrict (Set.univ.pi fun _ : ι => Ico (0 : ℝ) 1) := by
  rw [startLaw, ← Measure.restrict_pi_pi, volume_pi]

omit [DecidableEq ι] in
private lemma startLaw_apply (S : Set (ι → ℝ)) :
    startLaw ι S = volume (S ∩ Set.univ.pi fun _ : ι => Ico (0 : ℝ) 1) := by
  rw [startLaw_eq, Measure.restrict_apply' (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]

omit [DecidableEq ι] in
private lemma startLaw_univ : startLaw ι univ = 1 := by
  rw [startLaw_apply, univ_inter, Real.volume_pi_Ico]
  simp

end startLaw

end Machinery

public section

instance [Fintype ι] : IsProbabilityMeasure (startLaw ι) := ⟨startLaw_univ⟩


/-- **The gap events are measurable.** For every `a`, set of present arcs `P` and arc `i`, the set
of starting points for which arc `i` is followed by a gap is measurable. -/
theorem measurableSet_setOf_isGapAfter (a : ℝ) (P : Finset ι) (i : ι) :
    MeasurableSet {x : ι → ℝ | IsGapAfter a P x i} := by
  have : {x : ι → ℝ | IsGapAfter a P x i} =
      ⋂ j ∈ P, {x : ι → ℝ | Int.fract (x j - x i) ∉ Ioc 0 a} := by
    ext x; simp [IsGapAfter]
  rw [this]
  exact MeasurableSet.biInter P.countable_toSet fun j _ =>
    (measurable_fract.comp ((measurable_pi_apply j).sub (measurable_pi_apply i)))
      measurableSet_Ioc.compl

/-- **Specified arcs followed by gaps.** Let `0 < a`, let `P` be a finite set of present arcs and
let `I ⊆ P` be a set of `k` specified arcs. Under independent uniform starting points, all the
specified arcs are followed by a gap among the present arcs with probability
`ENNReal.ofReal (1 - k a) ^ (|P| - 1)`, that is $(1 - k a)^{|P| - 1}$ when $k a \le 1$ and `0`
when $k a > 1$ and $|P| \ge 2$. For `I = ∅` the event is certain. -/
theorem startLaw_setOf_forall_isGapAfter [Fintype ι] {a : ℝ} (ha : 0 < a) {P I : Finset ι}
    (hIP : I ⊆ P) :
    startLaw ι {x | ∀ i ∈ I, IsGapAfter a P x i} =
      ENNReal.ofReal (1 - I.card * a) ^ (P.card - 1) := by
  classical
  rcases I.eq_empty_or_nonempty with hI | hI
  · subst hI
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ofPred_true, startLaw_univ,
      Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, ENNReal.ofReal_one, one_pow]
  · rw [startLaw_apply, ← volume_gapAfter ha hIP hI]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_pi, mem_univ, forall_const]
    tauto

/-- **Stevens' theorem.** Drop `n ≥ 1` arcs of length `a ∈ (0, 1)` on the circle of
circumference `1` with independent uniform starting points, and let $G$ be the number of arcs
followed by a gap (`gapCount`). With $K = \min(n, \lfloor 1/a \rfloor)$, for every $g$,

$$P(G = g) = \binom{n}{g} \sum_{k = g}^{K} (-1)^{k - g} \binom{n - g}{k - g} (1 - k a)^{n - 1},$$

an empty sum, equal to `0`, when $g > K$.

Source: M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA
sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67
(2013) 1141–1161, Section 4.1 (Stevens' theorem with the limiter
`η = min(i, int(1/φ))`, inside the proof of Theorem 1) and Section 2.1 (Theorem 1 with
`α = 1`). -/
theorem measureReal_gapCount_eq {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (g : ℕ) :
    (startLaw (Fin n)).real {x | gapCount a x = g} =
      (n.choose g : ℝ) * ∑ k ∈ Finset.Icc g (min n ⌊1 / a⌋₊),
        (-1 : ℝ) ^ (k - g) * ((n - g).choose (k - g) : ℝ) * (1 - k * a) ^ (n - 1) := by
  have hie := measureReal_setOf_ncard_eq (startLaw (Fin n))
    (fun i => {x : Fin n → ℝ | IsGapAfter a Finset.univ x i})
    (fun i => measurableSet_setOf_isGapAfter a _ i) g
  simp only [mem_ofPred_eq] at hie
  rw [show {x : Fin n → ℝ | gapCount a x = g} =
    {x | {i | IsGapAfter a Finset.univ x i}.ncard = g} from rfl, hie]
  have hJ : ∀ J : Finset (Fin n), (startLaw (Fin n)).real
      (⋂ i ∈ J, {x : Fin n → ℝ | IsGapAfter a Finset.univ x i}) =
        (max (1 - J.card * a) 0) ^ (n - 1) := by
    intro J
    have : (⋂ i ∈ J, {x : Fin n → ℝ | IsGapAfter a Finset.univ x i}) =
        {x | ∀ i ∈ J, IsGapAfter a Finset.univ x i} := by ext; simp
    rw [this, measureReal_def, startLaw_setOf_forall_isGapAfter ha (Finset.subset_univ J),
      ENNReal.toReal_pow, ENNReal.toReal_ofReal', Finset.card_univ, Fintype.card_fin]
  simp_rw [hJ]
  rw [Finset.sum_filter]
  have hfun : ∀ J ∈ (Finset.univ : Finset (Fin n)).powerset,
      (if g ≤ J.card then (-1 : ℝ) ^ (J.card - g) * (J.card.choose g : ℝ) *
        max (1 - J.card * a) 0 ^ (n - 1) else 0) =
      (fun m => if g ≤ m then (-1 : ℝ) ^ (m - g) * (m.choose g : ℝ) *
        max (1 - m * a) 0 ^ (n - 1) else 0) J.card := fun _ _ => rfl
  rw [Finset.sum_congr rfl hfun, Finset.sum_powerset_apply_card
    (fun m => if g ≤ m then (-1 : ℝ) ^ (m - g) * (m.choose g : ℝ) *
      max (1 - m * a) 0 ^ (n - 1) else 0), Finset.card_univ, Fintype.card_fin]
  have hK1 : 1 ≤ ⌊1 / a⌋₊ := by
    rw [Nat.one_le_floor_iff]; rw [le_div_iff₀ ha]; linarith
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1), n.choose k •
      (if g ≤ k then (-1 : ℝ) ^ (k - g) * (k.choose g : ℝ) * max (1 - k * a) 0 ^ (n - 1)
        else 0) =
      if k ∈ Finset.Icc g (min n ⌊1 / a⌋₊) then (n.choose g : ℝ) * ((-1 : ℝ) ^ (k - g) *
        ((n - g).choose (k - g) : ℝ) * (1 - k * a) ^ (n - 1)) else 0 := by
    intro k hk
    have hkn : k ≤ n := by simp at hk; omega
    rw [nsmul_eq_mul]
    by_cases hg : g ≤ k
    · rw [ite_eq_left hg]
      by_cases hkK : k ≤ ⌊1 / a⌋₊
      · rw [ite_eq_left (Finset.mem_Icc.2 ⟨hg, le_min hkn hkK⟩)]
        have hka : (k : ℝ) * a ≤ 1 := by
          have := (Nat.le_floor_iff (by positivity)).1 hkK
          rw [le_div_iff₀ ha] at this; linarith
        rw [max_eq_left (by linarith)]
        have := Nat.choose_mul (n := n) (k := k) (s := g) hg
        have h' : (n.choose k : ℝ) * (k.choose g : ℝ) =
            (n.choose g : ℝ) * ((n - g).choose (k - g) : ℝ) := by
          exact_mod_cast this
        linear_combination ((-1 : ℝ) ^ (k - g) * (1 - k * a) ^ (n - 1)) * h'
      · rw [ite_eq_right (fun h => hkK ((Finset.mem_Icc.1 h).2.trans (min_le_right _ _)))]
        have hka : 1 < (k : ℝ) * a := by
          have := Nat.lt_of_floor_lt (not_le.1 hkK)
          rw [div_lt_iff₀ ha] at this; linarith
        rw [max_eq_right (by linarith), zero_pow (by omega)]
        ring
    · rw [ite_eq_right hg, ite_eq_right (fun h => hg (Finset.mem_Icc.1 h).1), mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, le_min_iff]
  omega


/-- **Followed by a gap means uncovered just past the end.** For `0 < a < 1`, arc `i` is followed
by a gap among the present arcs `P` iff for some `ε > 0` every point `x i + a + δ` with
`0 < δ < ε` lies on no present arc. -/
theorem isGapAfter_iff {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {P : Finset ι} {x : ι → ℝ} {i : ι} :
    IsGapAfter a P x i ↔ ∃ ε > 0, ∀ δ ∈ Ioo 0 ε, ¬ IsCovered a P x (x i + a + δ) := by
  constructor
  · intro hgap
    set e : ι → ℝ := fun j => Int.fract (x j - x i) with he
    set B : Finset ℝ := insert (1 - a) ((P.filter fun j => a < e j).image fun j => e j - a)
    have hBpos : ∀ b ∈ B, 0 < b := by
      intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · linarith
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
        have := (Finset.mem_filter.1 hj).2
        linarith
    have hBne : B.Nonempty := ⟨1 - a, Finset.mem_insert_self _ _⟩
    refine ⟨B.min' hBne, hBpos _ (Finset.min'_mem _ _), fun δ hδ => ?_⟩
    rintro ⟨j, hj, hcov⟩
    have hδ1 : δ < 1 - a := hδ.2.trans_le (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
    rw [add_assoc, fract_shift] at hcov
    have hej : e j = 0 ∨ a < e j := by
      by_cases hji : j = i
      · left; simp [he, hji]
      · have h1 := hgap j hj
        have h0 : 0 ≤ e j := Int.fract_nonneg _
        by_contra hc
        push Not at hc
        exact h1 ⟨lt_of_le_of_ne h0 (Ne.symm hc.1), hc.2⟩
    rcases hej with h0 | hlt
    · rw [show Int.fract (x j - x i) = e j from rfl, h0, sub_zero,
        Int.fract_eq_self.2 ⟨by linarith [hδ.1], by linarith⟩] at hcov
      linarith [hδ.1]
    · have hδe : δ < e j - a := hδ.2.trans_le (Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, hlt⟩, rfl⟩)))
      have he1 : e j < 1 := Int.fract_lt_one _
      have : Int.fract (a + δ - e j) = a + δ - e j + 1 := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith [hδ.1], by linarith, -1, by push_cast; ring⟩
      rw [show Int.fract (x j - x i) = e j from rfl, this] at hcov
      linarith [hδ.1]
  · rintro ⟨ε, hε, hunc⟩ j hj hmem
    set e := Int.fract (x j - x i)
    set δ := min (ε / 2) e
    have hδ0 : 0 < δ := lt_min (by linarith) hmem.1
    have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    have hδe : δ ≤ e := min_le_right _ _
    refine hunc δ ⟨hδ0, hδε⟩ ⟨j, hj, ?_⟩
    rw [add_assoc, fract_shift, Int.fract_eq_self.2 ⟨by linarith [hmem.2], by linarith [hmem.2]⟩]
    linarith

/-- **Covering the circle.** For `0 < a < 1` and a nonempty set `P` of present arcs, the present
arcs cover the circle iff none of them is followed by a gap. -/
theorem coversCircle_iff {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {P : Finset ι} (hP : P.Nonempty)
    {x : ι → ℝ} : CoversCircle a P x ↔ ∀ i ∈ P, ¬ IsGapAfter a P x i := by
  constructor
  · intro hcov i _ hgap
    obtain ⟨ε, hε, hunc⟩ := (isGapAfter_iff ha ha1).1 hgap
    exact hunc (ε / 2) ⟨by linarith, by linarith⟩ (hcov _)
  · intro hno y
    by_contra hunc
    have hall : ∀ j ∈ P, a < Int.fract (y - x j) := fun j hj =>
      not_le.1 fun h => hunc ⟨j, hj, h⟩
    obtain ⟨i, hi, hmin⟩ := P.exists_min_image (fun j => Int.fract (y - x j)) hP
    have hgap := hno i hi
    simp only [IsGapAfter, not_forall, not_not] at hgap
    obtain ⟨j, hj, hmem⟩ := hgap
    have hd := hall i hi
    have hd1 : Int.fract (y - x i) < 1 := Int.fract_lt_one _
    have key : Int.fract (y - x j) =
        Int.fract (Int.fract (y - x i) - Int.fract (x j - x i)) := by
      rw [Int.fract_fract_sub, Int.fract_sub_fract]; ring_nf
    have : Int.fract (y - x j) = Int.fract (y - x i) - Int.fract (x j - x i) := by
      rw [key, Int.fract_eq_self.2 ⟨by linarith [hmem.2], by linarith [hmem.1]⟩]
    have := hmin j hj
    linarith [hmem.1]

/-- **No gap means complete coverage.** For `0 < a < 1` and a nonempty finite index type,
`gapCount a x = 0` iff the arcs cover the circle. -/
theorem gapCount_eq_zero_iff [Fintype ι] [Nonempty ι] {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (x : ι → ℝ) : gapCount a x = 0 ↔ CoversCircle a Finset.univ x := by
  rw [coversCircle_iff ha ha1 Finset.univ_nonempty, gapCount,
    Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  simp

/-- **Complete coverage of the circle (Stevens).** For `n ≥ 1` arcs of length `a ∈ (0, 1)` with
independent uniform starting points, the circle is completely covered with probability

$$\sum_{k = 0}^{K} (-1)^k \binom{n}{k} (1 - k a)^{n - 1}, \qquad K = \min(n, \lfloor 1/a \rfloor).$$

Source: M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA
sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67
(2013) 1141–1161, Section 2.2, Corollary 1 (with `α = 1`). -/
theorem measureReal_coversCircle_eq {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (startLaw (Fin n)).real {x | CoversCircle a Finset.univ x} =
      ∑ k ∈ Finset.Icc 0 (min n ⌊1 / a⌋₊),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * (1 - k * a) ^ (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : {x : Fin n → ℝ | CoversCircle a Finset.univ x} = {x | gapCount a x = 0} := by
    ext x; simp [gapCount_eq_zero_iff ha ha1]
  rw [this, measureReal_gapCount_eq hn ha ha1 0]
  simp


end

end ProbabilityTheory.RandomCircleArcs

end
