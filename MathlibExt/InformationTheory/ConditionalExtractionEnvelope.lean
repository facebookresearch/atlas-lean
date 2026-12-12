/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteStatisticalDistance
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite-menu envelope for extraction with side information

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problems 6.7–6.8, pp. 206–207. Vadhan asks about average conditional min-entropy and
ordinary-to-average extraction. This exact public-seed finite-menu frontier is derived here and is
not claimed for arbitrary source menus or supplied as the textbook transfer bound.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.ConditionalExtractionEnvelope

open Finset MathlibExt.Probability.FiniteStatisticalDistance
open MathlibExt.Probability.MarkovMixing (tvDist)

variable {I : Type*} [Fintype I]

/-- **Feasible mixing law.** On a finite menu a real weight vector must be nonnegative,
normalized, and have expected cost at most the real budget. No feasibility is presupposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7, p. 206, uses the expected posterior peak. These weights parametrize the finite-menu
observation probabilities. -/
def Feasible (c : I → ℝ) (b : ℝ) (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i * c i) ≤ b

/-- **Pure rewards and crossing chords.** List every reward of a menu entry affordable alone
and the linearly interpolated reward of each pair whose costs strictly straddle the budget.
Equal-cost pairs never require division; if no entry is affordable the list is empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.8, pp. 206–207, poses an extractor transfer problem, not this finite enumeration of
extremizers under a guessing budget. -/
noncomputable def candidates (c r : I → ℝ) (b : ℝ) : Finset ℝ :=
  ((univ.filter fun i ↦ c i ≤ b).image r) ∪ ((univ.filter fun ij : I × I ↦
    c ij.1 < b ∧ b < c ij.2).image fun ij ↦
      ((c ij.2-b)*r ij.1 + (b-c ij.1)*r ij.2)/(c ij.2-c ij.1))

private lemma mem_candidates (c r : I → ℝ) (b v : ℝ) : v ∈ candidates c r b ↔
    (∃ i, c i ≤ b ∧ r i = v) ∨ ∃ i j, c i < b ∧ b < c j ∧
      ((c j-b)*r i + (b-c i)*r j)/(c j-c i) = v := by
  simp [candidates,Prod.exists, and_assoc]

private lemma affordable {c w : I → ℝ} {b : ℝ} (h : Feasible c b w) : ∃ i, c i ≤ b := by
  by_contra! hbad
  obtain ⟨i,hi,hp⟩ : ∃ i ∈ (univ : Finset I), 0 < w i := by
    by_contra! hn; have H : ∑ i, w i = 0 := sum_eq_zero fun i hi ↦ (hn i hi).antisymm (h.1 i)
    linarith [h.2.1]
  have H : (∑ i, w i * b) < ∑ i, w i * c i := sum_lt_sum
    (fun j _ ↦ mul_le_mul_of_nonneg_left (hbad j).le (h.1 j))
    ⟨i,hi,mul_lt_mul_of_pos_left (hbad i) hp⟩
  rw [← sum_mul,h.2.1,one_mul] at H; linarith [h.2.2]

open scoped Classical in
private lemma achieved {c r : I → ℝ} {b v : ℝ} (hv : v ∈ candidates c r b) :
    ∃ w, Feasible c b w ∧ (∑ i, w i * r i) = v ∧ #{i | w i ≠ 0} ≤ 2 := by
  classical
  rcases (mem_candidates ..).mp hv with ⟨i,hi,rfl⟩|⟨i,j,hi,hj,rfl⟩
  · refine ⟨fun x ↦ if x = i then 1 else 0,
      ⟨fun x ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩, ?_, ?_⟩
    · simp
    · simp [ite_mul,hi]
    · simp [ite_mul]
    · simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not]
      rw [show univ.filter (fun x ↦ x = i) = {i} by ext; simp, card_singleton]; decide
  · let d := c j-c i; have hd : 0 < d := by dsimp [d]; linarith
    have hne : c j-c i ≠ 0 := hd.ne'
    let l := (c j-b)/d; let u := (b-c i)/d
    have hl : 0 ≤ l := div_nonneg (by linarith) hd.le
    have hu : 0 ≤ u := div_nonneg (by linarith) hd.le
    let w x := (if x = i then l else 0) + (if x = j then u else 0)
    have mean (f : I → ℝ) : (∑ x, w x * f x) = l*f i + u*f j := by
      simp [w,add_mul,ite_mul,sum_add_distrib]
    refine ⟨w, ⟨fun x ↦ add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity),
      ?_, ?_⟩, ?_, ?_⟩
    · have H := mean (fun _ ↦ 1); simp only [mul_one] at H; rw [H]
      dsimp [l,u,d]; field_simp [hne]; ring
    · rw [mean]; apply le_of_eq; dsimp [l,u,d]; field_simp [hne]; ring
    · rw [mean]; dsimp [l,u,d]; ring
    · have sub : (univ.filter fun x ↦ w x ≠ 0) ⊆ {i,j} := by
        intro x hx; by_contra h; simp only [mem_insert,mem_singleton,not_or] at h
        exact (mem_filter.mp hx).2 (by simp [w,h])
      exact (card_le_card sub).trans (card_insert_le .. |>.trans (by simp))

private lemma upper {c r w : I → ℝ} {b E : ℝ} (hw : Feasible c b w)
    (hE : ∀ v ∈ candidates c r b, v ≤ E) : (∑ i, w i * r i) ≤ E := by
  classical
  obtain ⟨a,ha⟩ := affordable hw
  let slope i := if b < c i then max 0 ((r i-E)/(c i-b)) else 0
  obtain ⟨j,_,hj⟩ := exists_max_image univ slope ⟨a,mem_univ _⟩
  let L := slope j
  have hL : 0 ≤ L := by dsimp [L,slope]; split_ifs <;> simp
  have pure i (h : c i ≤ b) : r i ≤ E := hE _ ((mem_candidates ..).mpr (.inl ⟨i,h,rfl⟩))
  have bound (i : I) : r i ≤ E + L*(c i-b) := by
    rcases lt_trichotomy (c i) b with hi|hi|hi
    · have hc := pure i hi.le
      by_cases he : b < c j
      · have ch := hE _ ((mem_candidates c r b _).mpr (.inr ⟨i,j,hi,he,rfl⟩))
        have hd : 0 < c j - c i := by linarith
        have H := (div_le_iff₀ hd).mp ch
        dsimp only [L,slope]; rw [ite_eq_left he]; rcases le_total 0 ((r j-E)/(c j-b)) with h|h
        · rw [max_eq_right h]; have HD : 0 < c j-b := by linarith
          apply (mul_le_mul_iff_of_pos_right HD).mp; field_simp; nlinarith only [H]
        · rw [max_eq_left h,zero_mul,add_zero]; exact hc
      · simp [L,slope,he,hc]
    · rw [hi,sub_self,mul_zero,add_zero]; exact pure i hi.le
    · have H := hj i (mem_univ _); change slope i ≤ L at H
      have hh : (r i-E)/(c i-b) ≤ L := le_trans (le_max_right ..) (by simpa [slope,hi] using H)
      linarith [(div_le_iff₀ (sub_pos.mpr hi)).mp hh]
  calc
    _ ≤ ∑ i, w i * (E + L*(c i-b)) :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (bound i) (hw.1 i)
    _ = E + L*((∑ i, w i * c i)-b) := by
      simp_rw [mul_add,mul_sub]
      simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,hw.2.1,one_mul]
      simp_rw [mul_left_comm _ L]; simp [← mul_sum]
    _ ≤ E := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr hw.2.2)]

open scoped Classical in
/-- **Maximum over pure entries and budget-crossing chords.** For any finite real cost/reward
menu and real budget, feasibility is equivalent to affordability of at least one entry. On a
feasible budget the largest listed candidate is attained with at most two positive weights,
and dominates all feasible mixtures. This is the nondecreasing upper concave envelope, not
interpolation between entries merely adjacent in an arbitrary ordering.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problems 6.7–6.8, pp. 206–207, motivate expected guessing cost and extraction error. The
sharp finite-menu maximum and support-two assertion are proved here. -/
theorem envelope (c r : I → ℝ) (b : ℝ) :
    ((∃ w, Feasible c b w) ↔ ∃ i, c i ≤ b) ∧
    ∀ h : (candidates c r b).Nonempty, let E := (candidates c r b).max' h
      (∃ w, Feasible c b w ∧ (∑ i, w i * r i) = E ∧ #{i | w i ≠ 0} ≤ 2) ∧
        ∀ w, Feasible c b w → (∑ i, w i * r i) ≤ E := by
  refine ⟨⟨fun ⟨w,hw⟩ ↦ affordable hw, ?_⟩, fun h ↦ ⟨achieved (max'_mem _ h), ?_⟩⟩
  · rintro ⟨i,hi⟩; obtain ⟨w,hw,_⟩ := achieved ((mem_candidates c r b _).mpr (.inl ⟨i,hi,rfl⟩))
    exact ⟨w,hw⟩
  · intro w hw; exact upper hw (fun v hv ↦ le_max' _ v hv)

variable {X D Y : Type*} [Fintype X] [Nonempty X] [Fintype D] [Nonempty D]
variable [Fintype Y] [Nonempty Y] [DecidableEq Y]

/-- **Guessing cost of a conditional row.** On a nonempty finite input alphabet take its
largest atom; for a normalized nonnegative row this is the optimal one-guess probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7, p. 206, defines average min-entropy by averaging these peaks and asks about
optimal guessing. Here peaks are costs for a finite source menu. -/
noncomputable def peak (p : X → ℝ) : ℝ := univ.sup' univ_nonempty p

/-- **Public-seed output atom.** Given an input row and a fixed extractor on finite input,
seed and output alphabets, retain the uniform independent seed and sum over the actual input
fiber at that seed. Uniformity of the seed requires a nonempty seed alphabet.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.8, pp. 206–207, retains the observation and uses independent uniform randomness.
Here the seed itself is also retained in the error metric. -/
noncomputable def output (ext : X → D → Y) (p : X → ℝ) (t : D × Y) : ℝ :=
  (∑ x ∈ univ.filter (fun x ↦ ext x t.1 = t.2), p x) / Fintype.card D

/-- **Realization of every menu mixture.** On finite nonempty source, seed and output alphabets,
sample observation $i$ by normalized nonnegative weights $w$, draw $x$ from its normalized
nonnegative menu row, and an independent uniform seed. The resulting joint input mass is
normalized, and its pushforward is exactly the observation-tagged public-seed output below.
The sum of the joint observation-input row peaks is the weighted cost, and the tagged TV
from an independent uniform output with the observation and seed retained is the weighted reward.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problems 6.7–6.8, pp. 206–207, specify the expected peak and observation-preserving
comparison. The joint realization and public-seed formula are proved here. -/
theorem realize (p : I → X → ℝ) (ext : X → D → Y) (w : I → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hw : ∑ i, w i = 1) (hp : ∀ i x, 0 ≤ p i x) (hs : ∀ i, ∑ x, p i x = 1) :
    let u := (Fintype.card D : ℝ)⁻¹
    let ref := fun _ : D × Y ↦ u * (Fintype.card Y : ℝ)⁻¹
    let J := fun t : I × (D × X) ↦ w t.1 * (u * p t.1 t.2.2)
    let K := sharedMass w (fun i ↦ output ext (p i))
    (∑ t, ref t) = 1 ∧ (∀ t, 0 ≤ J t) ∧ (∑ t, J t) = 1 ∧
      (∀ i x, (∑ d : D, J (i,d,x)) = w i * p i x) ∧
      (∀ i d y, (∑ x ∈ univ.filter (fun x ↦ ext x d = y), J (i,d,x)) = K (i,d,y)) ∧
      (∑ i, peak (fun x ↦ w i * p i x)) = ∑ i, w i * peak (p i) ∧
      tvDist K (sharedMass w (fun _ ↦ ref)) = ∑ i, w i * tvDist (output ext (p i)) ref := by
  intro u ref J K
  have hu : (Fintype.card D : ℝ) * u = 1 := by simp [u,Fintype.card_ne_zero]
  refine ⟨by simp [ref,u,Fintype.card_prod,Fintype.card_ne_zero,mul_mul_mul_comm],
    fun t ↦ mul_nonneg (hn _) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hp _ _)),
    ?_, ?_, ?_, ?_, tvDist_sharedMass hn _ _⟩
  · rw [Fintype.sum_prod_type]; simp only [J,Fintype.sum_prod_type,← mul_sum,hs,mul_one,sum_const,
      nsmul_eq_mul,card_univ,mul_comm u (Fintype.card D),hu,hw]
  · intro i x; simp only [J,sum_const,card_univ,nsmul_eq_mul]
    linear_combination w i * p i x * hu
  · intro i d y; simp only [J,K,sharedMass,output,← mul_sum,div_eq_inv_mul,u]
  · apply sum_congr rfl; intro i _
    obtain ⟨x,_,hx⟩ := exists_max_image univ (p i) univ_nonempty
    have he : peak (p i) = p i x := le_antisymm (sup'_le _ _ (fun j hj ↦ hx j hj))
      (le_sup' (p i) (mem_univ x))
    rw [he]; exact le_antisymm (sup'_le _ _ fun j hj ↦ mul_le_mul_of_nonneg_left (hx j hj) (hn i))
      (le_sup' (fun z ↦ w i * p i z) (mem_univ x))

/-- **Repeated menu labels add no power.** For any finite observation alphabet and any map
selecting menu entries, pool all observation weights selecting the same law. Every average of
a menu statistic (in particular both guessing cost and tagged TV reward) stays unchanged. The
pooled weights remain a normalized nonnegative law, even when some entries were never selected.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.8, pp. 206–207, ranges over joint laws, not a fixed menu. Pooling identical menu labels
justifies the reduction to mixture weights in this restriction. -/
theorem pool {Z : Type*} [Fintype Z] [DecidableEq I] (tag : Z → I) (q : Z → ℝ)
    (hn : ∀ z, 0 ≤ q z) (hq : ∑ z, q z = 1) :
    let w := fun i ↦ ∑ z ∈ univ.filter (tag · = i), q z
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ f : I → ℝ, (∑ i, w i * f i) = ∑ z, q z * f (tag z) := by
  intro w
  have avg (f : I → ℝ) : (∑ i, w i * f i) = ∑ z, q z * f (tag z) := by
    simp only [w,sum_mul,sum_filter,ite_mul,zero_mul]; rw [sum_comm]; simp
  refine ⟨fun i ↦ sum_nonneg fun z _ ↦ hn z, ?_,avg⟩; simpa [hq] using avg (fun _ ↦ 1)

open scoped Classical in
/-- **Sharp public-seed extraction error at the guessing budget.** Fix a finite menu of
normalized nonnegative laws on a finite nonempty input alphabet and a fixed extractor with
finite nonempty seed and output alphabets. When some entry is affordable, the largest pure
or chord candidate for the posterior peaks and public-seed errors is attained by an actual
observation-tagged output law using at most two menu entries. Every feasible observation
mixture has error at most that value. When none is affordable no feasible law exists.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problems 6.7–6.8, pp. 206–207, concern average min-entropy extraction. The fixed-menu maximum and
realization with two observations are proved here. -/
theorem sharp (p : I → X → ℝ) (ext : X → D → Y) (b : ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (hs : ∀ i, ∑ x, p i x = 1) :
    let ref := fun _ : D × Y ↦ (Fintype.card D : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹
    let c := fun i ↦ peak (p i)
    let r := fun i ↦ tvDist (output ext (p i)) ref
    let err := fun w ↦ tvDist (sharedMass w (fun i ↦ output ext (p i))) (sharedMass w (fun _ ↦ ref))
    ((candidates c r b).Nonempty ↔ ∃ w, Feasible c b w) ∧
      ∀ h : (candidates c r b).Nonempty, let E := (candidates c r b).max' h
        (∃ w, Feasible c b w ∧ err w = E ∧ #{i | w i ≠ 0} ≤ 2) ∧
          ∀ w, Feasible c b w → err w ≤ E := by
  intro ref c r err
  have he w (hw : Feasible c b w) : err w = ∑ i, w i * r i :=
    (realize p ext w hw.1 hw.2.1 hp hs).2.2.2.2.2.2
  refine ⟨⟨fun ⟨v,hv⟩ ↦ ?_, fun ⟨w,hw⟩ ↦ ?_⟩, ?_⟩
  · obtain ⟨w,hw,_⟩ := achieved hv; exact ⟨w,hw⟩
  · obtain ⟨i,hi⟩ := affordable hw; exact ⟨r i,(mem_candidates ..).mpr (.inl ⟨i,hi,rfl⟩)⟩
  · intro h; obtain ⟨⟨w,hw,hr,hd⟩,ub⟩ := (envelope c r b).2 h
    exact ⟨⟨w,hw,(he w hw).trans hr,hd⟩,fun v hv ↦ (he v hv).le.trans (ub v hv)⟩

/-- **Concavity in the allowed budget.** At two feasible budgets for any finite real menu,
mix optimal laws with proportions $t$ and $1-t$. The mixed budget is feasible and its value
is at least the corresponding interpolation of optimal rewards; thus the chord formula really
is concave on its domain, including endpoints and tied costs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problems 6.7–6.8, pp. 206–207, use an expected guessing cost. This concavity property is derived
from mixing the finite-menu optimizers, not stated in the book. -/
theorem budget_concave (c r : I → ℝ) (a b t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (ha : (candidates c r a).Nonempty) (hb : (candidates c r b).Nonempty) :
    ∃ h : (candidates c r (t*a+(1-t)*b)).Nonempty,
      t * (candidates c r a).max' ha + (1-t) * (candidates c r b).max' hb ≤
        (candidates c r (t*a+(1-t)*b)).max' h := by
  obtain ⟨u,hu,eu,_⟩ := ((envelope c r a).2 ha).1
  obtain ⟨v,hv,ev,_⟩ := ((envelope c r b).2 hb).1
  let w i := t*u i + (1-t)*v i
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have mean (f : I → ℝ) : (∑ i, w i * f i) = t*(∑ i, u i*f i) + (1-t)*(∑ i, v i*f i) := by
    simp only [w,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  have hw : Feasible c (t*a+(1-t)*b) w := by
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ht.1 (hu.1 i)) (mul_nonneg h1 (hv.1 i)), ?_, ?_⟩
    · have H := mean (fun _ ↦ 1); simpa [hu.2.1,hv.2.1] using H
    · rw [mean]; exact add_le_add (mul_le_mul_of_nonneg_left hu.2.2 ht.1)
        (mul_le_mul_of_nonneg_left hv.2.2 h1)
  obtain ⟨i,hi⟩ := affordable hw
  let h := show (candidates c r (t*a+(1-t)*b)).Nonempty from
    ⟨r i,(mem_candidates ..).mpr (.inl ⟨i,hi,rfl⟩)⟩
  refine ⟨h,?_⟩; rw [← eu,← ev,← mean]; exact ((envelope c r _).2 h).2 w hw

/-- **Relaxing the budget cannot decrease the envelope.** For a finite menu and two feasible
ordered budgets, compare their explicit pure-or-chord maxima, not just the candidate lists.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problems 6.7–6.8, pp. 206–207, use a guessing constraint. This monotonicity concerns the
finite-menu value derived here. -/
theorem budget_mono (c r : I → ℝ) {a b : ℝ} (hab : a ≤ b)
    (ha : (candidates c r a).Nonempty) (hb : (candidates c r b).Nonempty) :
    (candidates c r a).max' ha ≤ (candidates c r b).max' hb := by
  obtain ⟨w,hw,hr,_⟩ := ((envelope c r a).2 ha).1
  exact hr ▸ ((envelope c r b).2 hb).2 w ⟨hw.1,hw.2.1,hw.2.2.trans hab⟩

end MathlibExt.InformationTheory.ConditionalExtractionEnvelope
