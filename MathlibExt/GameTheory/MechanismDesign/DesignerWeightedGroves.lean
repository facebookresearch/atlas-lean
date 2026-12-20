/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AffineMaximizer
import Mathlib.Tactic

/-!
# Weighted Groves incentives and a designer with a known value

A bidder can change its entire reported valuation function. Its utility after that change is
still evaluated at its original value, not at the replacement report. The designer's known
outcome value is a score offset; in the unweighted mechanism it counts toward social surplus.

Sources: Anna R. Karlin and Yuval Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016,
Definitions 16.2.1–16.2.3 and (16.1), pp. 289–290, and Exercises 16.1 and 16.3, p. 297
(designer value and affine-score questions).
N. Nisan, *Introduction to mechanism design (for computer scientists)*,
Chapter 9 of *Algorithmic Game Theory*, Cambridge University Press, 2007, §9.5.3,
Definition 9.30 and Proposition 9.31, p. 228 (not read; unverified),
covers truthfulness of weighted Groves payments at positive weights. The exact score-gap
identity with its zero-loss criterion, the zero-weight boundary, and the finite constructions
on real reports are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.AffineMaximizer

open Finset Function VCG

variable {I A : Type*} {S : Set A} [Fintype I] [DecidableEq I]
variable (w : I → ℝ) (c : S → ℝ) (h : I → (I → A → ℝ) → ℝ) (f : (I → A → ℝ) → S)

private lemma others_update (i : I) (v : I → A → ℝ) (r : A → ℝ) (a : A) :
    othersWelfare (weightedProfile w (update v i r)) i a =
      othersWelfare (weightedProfile w v) i a := by
  apply sum_congr rfl; intro j hj; simp [weightedProfile, update_of_ne (ne_of_mem_erase hj)]

/-- **Loss from a unilateral report is exactly the true affine-score gap divided by weight.**
Fix finitely many bidders, real valuation reports, a fixed outcome range, real outcome offsets
and weights. The payment uses weighted Groves transfers with a term independent of the payer's
report. If bidder $i$ has weight $w_i>0$, its true utility loss from any replacement report,
multiplied by $w_i$, is the original-profile score of the original outcome minus that of the new
outcome. Thus for a score-maximizing selector every such loss is nonnegative; it is zero iff
the new outcome also maximizes the original score. Other bidders' reports stay fixed.

Sources: Anna R. Karlin and Yuval Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016,
Exercise 16.3, p. 297 (truthful payment design for a fixed-range affine score).
N. Nisan, *Introduction to mechanism design (for computer scientists)*,
Chapter 9 of *Algorithmic Game Theory*, Cambridge University Press, 2007, §9.5.3,
Definition 9.30 and Proposition 9.31, p. 228 (not read; unverified),
covers weighted Groves payments at positive weights. The exact loss identity with an
own-report-independent term and its zero-loss criterion are proved here. -/
theorem deviation_score_gap (hh : IndependentOfOwn h) (i : I) (hw : 0 < w i)
    (v : I → A → ℝ) (r : A → ℝ) : let d := update v i r
    let p := weightedGrovesPayment w c h f
    let loss := (v i (f v) - p v i) - (v i (f d) - p d i)
    w i * loss = affineScore w c v (f v) - affineScore w c v (f d) ∧
      (MaximizesScore f w c → 0 ≤ loss ∧
        (loss = 0 ↔ ∀ a : S, affineScore w c v a ≤ affineScore w c v (f d))) := by
  let d := update v i r
  let p := weightedGrovesPayment w c h f
  let loss := (v i (f v) - p v i) - (v i (f d) - p d i)
  have after : w i * (v i (f d) - p d i) = affineScore w c v (f d) - w i * h i v := by
    dsimp only [p, weightedGrovesPayment]; rw [show h i d = h i v from hh i v r,
      show othersWelfare (weightedProfile w d) i (f d) = _ from others_update w i v r (f d)]
    rw [affineScore, welfare_eq (weightedProfile w v) i]; unfold weightedProfile; field_simp; ring
  have gap : w i * loss = affineScore w c v (f v) - affineScore w c v (f d) := by
    dsimp only [loss]; rw [mul_sub, after]; dsimp only [p]
    rw [weight_mul_utility_eq_score_sub_pivot w c h f v i hw]; ring
  refine ⟨gap, fun H => ?_⟩
  have best := H v (f d)
  have nn : 0 ≤ loss := by apply nonneg_of_mul_nonneg_right (a := w i) _ hw; linarith
  refine ⟨nn, ⟨fun z a => ?_, fun m => ?_⟩⟩
  · change loss = 0 at z
    have e : affineScore w c v (f v) = affineScore w c v (f d) := by
      rw [z, mul_zero] at gap; linarith
    exact (H v a).trans_eq e
  · have e := le_antisymm best (m (f v)); rw [e, sub_self] at gap
    exact (mul_eq_zero.mp gap).resolve_left hw.ne'

/-- **Weighted Groves payments are truthful with positive weights or report-independent dummies.**
For finitely many bidders reporting arbitrary real-valued functions, choose a highest affine
score in a fixed range at every profile. Use the weighted Groves payment at each positive
weight with an own-report-independent term. Truth is weakly dominant, with arbitrary choice
among maximizers when all weights are positive. More generally allow nonnegative weights:
if no zero-weight bidder can change the selected outcome, the same result holds; such a
bidder's charge is then the independent term alone.

Sources: Anna R. Karlin and Yuval Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016,
Exercise 16.3, p. 297 (affine-score mechanism design question).
N. Nisan, *Introduction to mechanism design (for computer scientists)*,
Chapter 9 of *Algorithmic Game Theory*, Cambridge University Press, 2007, §9.5.3,
Definition 9.30 and Proposition 9.31, p. 228 (not read; unverified),
covers the positive-weight case with any choice among maximizers. The zero-weight dummy
extension on unrestricted real reports is proved here. -/
theorem weighted_truthful (hh : IndependentOfOwn h) (H : MaximizesScore f w c)
    (hn : ∀ i, 0 ≤ w i) (dummy : ∀ i, w i = 0 → ∀ v r, f (update v i r) = f v) :
    IsIncentiveCompatible (fun v => (f v : A)) (weightedGrovesPayment w c h f) := by
  intro i v r; rcases (hn i).eq_or_lt with z | pos
  · simp [weightedGrovesPayment, z.symm, dummy i z.symm v r, hh i v r]
  · exact sub_nonneg.mp ((deviation_score_gap w c h f hh i pos v r).2 H).1

private noncomputable def argmax [Finite S] [Nonempty S] (g : S → ℝ) : S :=
  Classical.choose (Finite.exists_max g)

/-- **A truthful finite affine maximizer with score-only tie breaking.**
For finitely many bidders and a fixed nonempty finite range, give each outcome a real offset
and each bidder a nonnegative weight. For any own-report-independent terms, there exists a
choice rule maximizing the affine score that, with the weighted Groves payments using those
terms, makes truth weakly dominant on real valuation reports. A bidder with weight zero cannot
change this rule's choice, even when multiple outcomes tie.

Sources: Anna R. Karlin and Yuval Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016,
Exercise 16.3, p. 297 (choose a maximizing outcome and design truthful payments).
N. Nisan, *Introduction to mechanism design (for computer scientists)*,
Chapter 9 of *Algorithmic Game Theory*, Cambridge University Press, 2007, §9.5.3,
Definition 9.30 and Proposition 9.31, p. 228 (not read; unverified),
covers the truthfulness conjunct when all weights are positive. The finite selector and
zero-weight tie guarantee are proved here. -/
theorem exists_weighted_rule [Finite S] [Nonempty S] (hn : ∀ i, 0 ≤ w i) (hh : IndependentOfOwn h) :
    ∃ f : (I → A → ℝ) → S, MaximizesScore f w c ∧
      (∀ i, w i = 0 → ∀ v r, f (update v i r) = f v) ∧
        IsIncentiveCompatible (fun v => (f v : A)) (weightedGrovesPayment w c h f) := by
  let F := fun v => argmax (affineScore w c v)
  have H : MaximizesScore F w c := fun v a => Classical.choose_spec (Finite.exists_max _) a
  have dummy (i : I) (z : w i = 0) (v : I → A → ℝ) (r : A → ℝ) : F (update v i r) = F v := by
    apply congrArg argmax; funext a
    simp only [affineScore, welfare_eq (weightedProfile w _) i, others_update]
    simp [weightedProfile, z]
  exact ⟨F, H, dummy, weighted_truthful w c h F hh H hn dummy⟩

/-- **Clarke's pivot including the designer's value.**
On a fixed finite nonempty outcome range with known real designer value $c(a)$, take the
maximum of $c(a)$ plus all reported values except bidder $i$'s. This term ignores bidder $i$'s
report, not the outcome-dependent designer value.

Source: Anna R. Karlin and Yuval Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016,
Definition 16.2.3, (16.1), p. 290 (first term on the full outcome set). The finite fixed-range
construction with real-valued reports is introduced here. -/
noncomputable def designerPivot [Fintype S] [Nonempty S] (c : S → ℝ) (i : I) (v : I → A → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun a : S => c a + othersWelfare v i a

/-- **Truthfulness, externality payments and surplus for a known designer value.**
With finitely many bidders, fix a nonempty finite outcome range and known real designer values.
Choose any maximizer of the designer's value plus the reported bidder values. Charge each
bidder the maximum designer-plus-other-bidders value minus that group's value at the chosen
outcome. Reporting truthfully is weakly dominant. Payments are nonnegative; at a truthful
profile, bidder utilities plus the designer's value and receipts equal the greatest attainable
designer-inclusive surplus. Reports are real-valued and ties may be broken arbitrarily.

Sources: Anna R. Karlin and Yuval Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016,
Definitions 16.2.1–16.2.3 and (16.1), pp. 289–290, and Exercise 16.1, p. 297
(truthfulness question with known designer value).
N. Nisan, *Introduction to mechanism design (for computer scientists)*,
Chapter 9 of *Algorithmic Game Theory*, Cambridge University Press, 2007, §9.5.3,
Definition 9.30 and Proposition 9.31, p. 228 (not read; unverified),
covers the truthfulness conjunct (unit weights, the designer's value as outcome offset).
The transfer cancellation and attained-surplus formulation are proved here. -/
theorem designer_pivot_spec [Fintype S] [Nonempty S]
    (H : ∀ (v : I → A → ℝ) (a : S), c a + welfare v a ≤ c (f v) + welfare v (f v)) :
    let p := weightedGrovesPayment (fun _ : I => 1) c (designerPivot c) f
    IsIncentiveCompatible (fun v => (f v : A)) p ∧ ∀ v,
      (∀ i, p v i = designerPivot c i v - (c (f v) + othersWelfare v i (f v)) ∧ 0 ≤ p v i) ∧
      IsGreatest (Set.range (fun a : S => c a + welfare v a))
        ((∑ i, (v i (f v) - p v i)) + (c (f v) + ∑ i, p v i)) := by
  let p := weightedGrovesPayment (fun _ : I => 1) c (designerPivot c) f
  have one (v : I → A → ℝ) : weightedProfile (fun _ => 1) v = v := by funext i a; exact one_mul _
  have ind : IndependentOfOwn (designerPivot (I := I) c) := by
    intro i v r; simp [designerPivot, othersWelfare_update]
  have score : MaximizesScore f (fun _ => 1) c := by intro v a; simpa [affineScore, one] using H v a
  refine ⟨weighted_truthful _ c _ f ind score (fun _ => zero_le_one) (by simp), fun v => ?_⟩
  have pay (i : I) : p v i = designerPivot c i v - (c (f v) + othersWelfare v i (f v)) := by
    simp [p, weightedGrovesPayment, one]
  refine ⟨fun i => ⟨pay i, ?_⟩, ?_⟩
  · change 0 ≤ p v i
    rw [pay]; exact sub_nonneg.mpr
      (le_sup' (fun a : S => c a + othersWelfare v i a) (mem_univ (f v)))
  · have eq : (∑ i, (v i (f v) - p v i)) + (c (f v) + ∑ i, p v i) = c (f v) + welfare v (f v) := by
      rw [sum_sub_distrib, welfare]; ring
    rw [eq]; exact ⟨⟨f v, rfl⟩, fun _ ⟨a, ha⟩ => ha ▸ H v a⟩

/-- **A nonpositive bidder weight can permit an unimplementable score maximizer.**
With two bidders and two outcomes, use weights one and $k\le0$ and zero outcome offsets. There
exists a rule maximizing the affine score for every profile of real valuation reports for
which no real payments make truth weakly dominant.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 16.3, p. 297, asks for a truthful mechanism for an affine objective. The two-bidder counterexample for an adverse zero-weight tie rule or a negative weight is proved here. -/
theorem adverse_rule (k : ℝ) (hk : k ≤ 0) :
    ∃ f : (Bool → Bool → ℝ) → (Set.univ : Set Bool),
      MaximizesScore f (fun i : Bool => if i then k else 1) (fun _ => 0) ∧
        ¬ ∃ p, IsIncentiveCompatible (fun v => (f v : Bool)) p := by
  let score := fun (v : Bool → Bool → ℝ) (a : Bool) => v false a + k * v true a
  let F := fun (v : Bool → Bool → ℝ) =>
    if score v false < score v true then true else if score v true < score v false then false
    else decide (v true true ≤ v true false)
  let f := fun v => (⟨F v, Set.mem_univ _⟩ : (Set.univ : Set Bool))
  refine ⟨f, ?_, ?_⟩
  · intro v a
    have sc (x : (Set.univ : Set Bool)) : affineScore (fun i : Bool => if i then k else 1)
        (fun _ => 0) v x = score v x := by
      simp [affineScore, weightedProfile, welfare, score, add_comm]
    rw [sc, sc]; change score v a.val ≤ score v (F v)
    rcases a with ⟨a, _⟩; dsimp only; unfold F
    cases ht : decide (v true true ≤ v true false) <;> split_ifs <;> cases a <;> grind
  · rintro ⟨p, ic⟩
    let v := fun i a : Bool => if i && a then (1 : ℝ) else 0
    let r := fun a : Bool => if a then (0 : ℝ) else 1
    let d := update v true r
    have bad : (f v : Bool) = false := by simp [f, F, score, v, not_lt.mpr hk]
    have bad' : (f d : Bool) = true := by
      simp [f, F, score, d, v, r, not_lt.mpr hk]
    have restore : update d true (v true) = v := by simp [d]
    have first := ic true v r
    have second := ic true d (v true)
    change v true (f d) - p d true ≤ v true (f v) - p v true at first
    rw [restore] at second
    dsimp only at second
    rw [bad, bad'] at first second
    norm_num [v, d, r] at first second; linarith

end MathlibExt.GameTheory.MechanismDesign.AffineMaximizer
