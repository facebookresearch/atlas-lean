/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Mechanisms.Vickrey
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Exact losses from false reports in second- and third-price rules

We fix the bidder's value. No distribution of values or reports is involved. In the two-bidder
case it matters who wins a tie *at the false report*, even though winning a tie at the true
value pays zero utility. With three bidders the lowest bid rather than the highest rival bid
sets the third price.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1.1, p. 234; §14.2, Definition 14.2.2 and Theorem 14.2.3, p. 237; Exercises 14.1–14.2, p. 264. The exercises ask for failure of truthfulness and a strict witness. The exact loss range, tie-dependent attainment and parameterized third-price deviations are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SingleItemMisreport

open Finset
open scoped NNReal

/-- **Utility of the first bidder when the second price is the rival's bid.**
With one item and two bidders let $v,b,q$ be the first bidder's fixed value, submitted bid
and the rival bid, all finite nonnegative reals. A strict higher bid wins; at equality the
first bidder wins exactly when the supplied Boolean rule at the common bid is true. Winning
pays utility $v-q$, and losing pays zero.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1.1, p. 234 and Definition 14.2.2, p. 237 (bid domain, utility and second-price rule), and Exercise 14.2, p. 264. The results for this explicit deterministic tie convention are proved here. -/
noncomputable def secondUtility (tie : ℝ≥0 → Bool) (v b q : ℝ≥0) : ℝ :=
  if q < b ∨ (b = q ∧ tie q = true) then (v : ℝ) - q else 0

/-- **Pointwise cost of a false second-price report.**
Fix two bidders, a nonnegative real value $v$, report $b$, rival bid $q$, and any rule for
resolving equal bids. Truthful utility minus reported utility is $|v-q|$ if the bidder misses
a profitable win or wins at a price above value, and zero otherwise. At $q=v$ the loss is
zero regardless of the outcome. In all cases the loss is no larger than $|v-b|$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Theorem 14.2.3 and its threshold argument, p. 237; Exercise 14.2, p. 264 (strict loss for some rival bid). The loss identity, including ties at the report, and the uniform upper bound are proved here. -/
theorem loss_at_bid (tie : ℝ≥0 → Bool) (v b q : ℝ≥0) :
    let win := q < b ∨ (b = q ∧ tie q = true)
    let loss := secondUtility tie v v q - secondUtility tie v b q
    loss = (if (q < v ∧ ¬win) ∨ (v < q ∧ win) then |(v : ℝ) - q| else 0) ∧
      0 ≤ loss ∧ loss ≤ |(v : ℝ) - b| := by
  have co (a d : ℝ≥0) : a < d ↔ (a : ℝ) < d := Iff.rfl
  have ce (a d : ℝ≥0) : a = d ↔ (a : ℝ) = d := NNReal.coe_inj.symm
  dsimp only; simp only [secondUtility, co, ce, abs, max_def]
  split_ifs <;> grind

private lemma under {tie : ℝ≥0 → Bool} {v b q : ℝ≥0} (hb : b < q) (hv : q < v) :
    secondUtility tie v v q - secondUtility tie v b q = (v : ℝ) - q := by
  simp [secondUtility, hb.ne, not_lt_of_gt hb, hv]

private lemma overbid {tie : ℝ≥0 → Bool} {v b q : ℝ≥0} (hv : v < q) (hb : q < b) :
    secondUtility tie v v q - secondUtility tie v b q = (q : ℝ) - v := by
  simp [secondUtility, hv.ne, not_lt_of_gt hv, hb]

/-- **Every interior loss is realized without ties.**
For two bidders with a single item, fix the first bidder's nonnegative real value $v$ and
report $b$. For each real $d$ strictly between zero and $|v-b|$, there is a nonnegative rival
bid strictly between $v$ and $b$ that makes reporting $b$ cost exactly $d$ in utility. The same
bid works for every deterministic tie rule, with neither comparison using a tie.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.2, p. 264, asks only for some strict loss for each incorrect bid. The entire open interval of realizable loss magnitudes and tie-independent witnesses are proved here. -/
theorem interior_witness {v b : ℝ≥0} {d : ℝ} (pos : 0 < d) (small : d < |(v : ℝ) - b|) :
    ∃ q : ℝ≥0, min v b < q ∧ q < max v b ∧ ∀ tie,
      secondUtility tie v v q - secondUtility tie v b q = d := by
  rcases le_total b v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (show (b : ℝ) ≤ v from h))] at small
    let q : ℝ≥0 := ⟨v - d, by linarith [b.coe_nonneg]⟩
    have h1 : b < q := by change (b : ℝ) < v - d; linarith
    have h2 : q < v := by change (v : ℝ) - d < v; linarith
    refine ⟨q, by simpa [min_eq_right h] using h1, by simpa [max_eq_left h] using h2, fun _ => ?_⟩
    rw [under h1 h2]; change (v : ℝ) - (v - d) = d; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (show (v : ℝ) ≤ b from h))] at small
    let q : ℝ≥0 := ⟨v + d, by linarith [v.coe_nonneg]⟩
    have h1 : v < q := by change (v : ℝ) < v + d; linarith
    have h2 : q < b := by change (v : ℝ) + d < b; linarith
    refine ⟨q, by simpa [min_eq_left h] using h1, by simpa [max_eq_right h] using h2, fun _ => ?_⟩
    rw [overbid h1 h2]; change (v : ℝ) + d - v = d; ring

/-- **One explicit tie-free witness for every wrong second-price bid.**
For two bidders with nonnegative real bids and fixed first-bidder value $v$, let its wrong
report be $b\ne v$. A rival bid of $(v+b)/2$ gives strictly smaller utility under the false
report than under truth. The difference is exactly $|v-b|/2$, for every deterministic tie rule.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.2, p. 264 (strict witness question). The midpoint construction and its exact utility gap, including zero as a value or report, are proved here. -/
theorem midpoint_loss (tie : ℝ≥0 → Bool) {v b : ℝ≥0} (wrong : b ≠ v) :
    let q : ℝ≥0 := (v + b) / 2
    secondUtility tie v v q - secondUtility tie v b q = |(v : ℝ) - b| / 2 ∧
      secondUtility tie v b q < secondUtility tie v v q := by
  let q : ℝ≥0 := (v + b) / 2
  have m : (q : ℝ) = ((v : ℝ) + b) / 2 := by simp [q]
  have pos : 0 < |(v : ℝ) - b| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast wrong.symm))
  have gap : secondUtility tie v v q - secondUtility tie v b q = |(v : ℝ) - b| / 2 := by
    rcases lt_or_gt_of_ne wrong with h | h
    · have hr : (b : ℝ) < v := h
      rw [under (show b < q by change (b : ℝ) < q; linarith)
        (show q < v by change (q : ℝ) < v; linarith),
        abs_of_nonneg (sub_nonneg.mpr hr.le), m]; ring
    · have hr : (v : ℝ) < b := h
      rw [overbid (show v < q by change (v : ℝ) < q; linarith)
        (show q < b by change (q : ℝ) < b; linarith),
        abs_of_nonpos (sub_nonpos.mpr hr.le), m]; ring
  exact ⟨gap, by linarith only [pos, gap]⟩

private lemma endpoint (tie : ℝ≥0 → Bool) {v b : ℝ≥0} (diff : v ≠ b) (q : ℝ≥0) :
    secondUtility tie v v q - secondUtility tie v b q = |(v : ℝ) - b| ↔
      q = b ∧ ((b < v ∧ tie b = false) ∨ (v < b ∧ tie b = true)) := by
  have hp : 0 < |(v : ℝ) - b| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast diff))
  have f := (loss_at_bid tie v b q).1
  rw [f]; split_ifs with h
  · rcases h with ⟨hv, lose⟩ | ⟨hv, win⟩
    · have le : b ≤ q := le_of_not_gt (fun e => lose (Or.inl e))
      have lt := le.trans_lt hv
      rw [abs_of_nonneg (sub_nonneg.mpr (show (q : ℝ) ≤ v from hv.le)),
        abs_of_nonneg (sub_nonneg.mpr (show (b : ℝ) ≤ v from lt.le))]
      constructor
      · intro e; have eq : q = b := by apply NNReal.eq; linarith
        subst q; exact ⟨rfl, Or.inl ⟨lt, by cases z : tie b <;> simp_all⟩⟩
      · rintro ⟨rfl, _⟩; rfl
    · have le : q ≤ b := win.elim le_of_lt (fun e => e.1.ge)
      have lt := hv.trans_le le
      rw [abs_of_nonpos (sub_nonpos.mpr (show (v : ℝ) ≤ q from hv.le)),
        abs_of_nonpos (sub_nonpos.mpr (show (v : ℝ) ≤ b from lt.le))]
      constructor
      · intro e; have eq : q = b := by apply NNReal.eq; linarith
        subst q; exact ⟨rfl, Or.inr ⟨lt, by simpa using win⟩⟩
      · rintro ⟨rfl, _⟩; rfl
  · constructor
    · intro e; linarith
    · rintro ⟨rfl, hh⟩; exfalso; apply h; simpa using hh

/-- **Sharp second-price loss bound and attainment at the report.**
For every fixed nonnegative real value $v$ and wrong nonnegative report $b$, under any
deterministic tie rule the supremum of truthful-minus-reported utility over all nonnegative
rival bids is $|v-b|$. A rival bid attains it precisely at $q=b$ when the false report loses
the tie for an underbid or wins it for an overbid. Truth is the only report as good as truthful
bidding against every rival bid, but truth need not be strictly better at every rival bid.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Theorem 14.2.3, p. 237 (weak dominance), and Exercise 14.2, p. 264 (strict witness question). The least upper bound, endpoint attainment criterion and resulting uniqueness characterization are proved here. -/
theorem sharp_loss (tie : ℝ≥0 → Bool) (v b : ℝ≥0) :
    let L := fun q => secondUtility tie v v q - secondUtility tie v b q
    IsLUB (Set.range L) |(v : ℝ) - b| ∧
    (v ≠ b → ∀ q, L q = |(v : ℝ) - b| ↔
      q = b ∧ ((b < v ∧ tie b = false) ∨ (v < b ∧ tie b = true))) ∧
    ((∀ q, secondUtility tie v v q ≤ secondUtility tie v b q) ↔ b = v) := by
  let L := fun q => secondUtility tie v v q - secondUtility tie v b q
  let D := |(v : ℝ) - b|
  have zero : L v = 0 := by rw [show L v = _ from (loss_at_bid tie v b v).1]; simp
  have lub : IsLUB (Set.range L) D := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨q, rfl⟩; exact (loss_at_bid tie v b q).2.2
    intro y upper; by_contra! small
    have hy : 0 ≤ y := zero ▸ upper (Set.mem_range_self v)
    have hm : y < (y + D) / 2 := by linarith
    obtain ⟨q, _, _, eq⟩ := interior_witness (v := v) (b := b) (by linarith : 0 < (y + D) / 2)
      (by change (y + D) / 2 < D; linarith)
    have le := upper (Set.mem_range_self q); change L q ≤ y at le
    have eq' : L q = (y + D) / 2 := eq tie
    linarith
  refine ⟨lub, fun h q => endpoint tie h q, ⟨?_, ?_⟩⟩
  · intro h; have le := lub.2 (show (0 : ℝ) ∈ upperBounds (Set.range L) by
      rintro _ ⟨q, rfl⟩; exact sub_nonpos.mpr (h q))
    have eq := abs_nonpos_iff.mp le; exact NNReal.eq (sub_eq_zero.mp eq).symm
  · rintro rfl q; rfl

/-- **Agreement with the least-index Vickrey auction.**
For two bidders with finite nonnegative bids $b,q$, bidder zero's fixed-value utility in the
least-index single-item Vickrey rule equals its two-bidder threshold utility with ties won.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 14.2.2, p. 237, specifies second-price allocation and payment. The agreement with the least-index implementation for bidder zero is proved here. -/
theorem vickrey_two (v b q : ℝ≥0) :
    vickreyUtility v ![(b : ℝ), (q : ℝ)] 0 = secondUtility (fun _ => true) v b q := by
  let a : Fin 2 → ℝ := ![(b : ℝ), (q : ℝ)]
  by_cases h : q ≤ b
  · have eligible : 0 ∈ (univ.filter fun i => ∀ j, a j ≤ a i) := by
      apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩; intro j; fin_cases j <;> simp [a, h]
    have win : vickreyWinner a = 0 := by
      apply le_antisymm _ (Fin.zero_le _); exact min'_le _ _ eligible
    have er : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have pay : vickreyPrice a = q := by simp [vickreyPrice, win, er, a]
    change (if vickreyWinner a = 0 then (v : ℝ) - vickreyPrice a else 0) = _
    rw [ite_eq_left win, pay]
    simp [secondUtility, show q < b ∨ b = q from h.lt_or_eq.imp_right Eq.symm]
  · have lose : vickreyWinner a ≠ 0 := by
      intro e; have hh := vickreyWinner_max a 1; rw [e] at hh; exact h hh
    change (if vickreyWinner a = 0 then (v : ℝ) - vickreyPrice a else 0) = _
    rw [ite_eq_right lose]; simp [secondUtility, not_lt.mpr (le_of_not_ge h), (lt_of_not_ge h).ne]

private lemma winner_strict {W : (Fin 3 → ℝ≥0) → Fin 3}
    (legal : ∀ (a : Fin 3 → ℝ≥0) (j : Fin 3), a j ≤ a (W a)) (b h l : ℝ≥0)
    (strict : h < b) (lo : l ≤ h) :
    W ![b, h, l] = 0 := by
  have m := legal ![b, h, l] 0
  generalize he : W ![b, h, l] = j at m ⊢
  fin_cases j
  · rfl
  · exact False.elim (strict.not_ge m)
  · exact False.elim ((lo.trans_lt strict).not_ge m)

/-- **Third-price utility in the three-bidder game.**
For one item and three finite nonnegative bids, a supplied rule selects a highest bidder.
The winning bidder pays the third highest of the three bids, counting ties with multiplicity;
this is their minimum. At a fixed nonnegative value $v$ the winner's utility is value minus
this payment, and the other two bidders receive zero.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.1, p. 264 (three-bidder third-price rule); §14.1.1, p. 234 (bid and utility conventions). The deterministic tie-rule formulation and the deviation tests below are proved here. -/
noncomputable def thirdUtility (W : (Fin 3 → ℝ≥0) → Fin 3) (i : Fin 3) (v : ℝ≥0)
    (a : Fin 3 → ℝ≥0) : ℝ :=
  if W a = i then (v : ℝ) - min (a 0) (min (a 1) (a 2)) else 0

/-- **Ex post failure of truthful bidding with third-price payment.**
Fix any rule awarding the item to a maximal bid in the three-bidder game, including any
resolution of ties. Against two rival bids $h\ge l\ge0$, bidder zero with fixed value $v\ge0$
strictly gains by changing its truthful report to $b\ge0$ exactly when truth loses, the new
report wins, and $l<v$. For every $v>0$ there are strictly ordered truthful bids where a
unilateral overbid improves the bidder's utility by exactly $v/2$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.1, p. 264, asks for failure of truthfulness. The exact gain criterion and positive-value, tie-independent family of counterexamples are proved here. -/
theorem third_gain (W : (Fin 3 → ℝ≥0) → Fin 3)
    (legal : ∀ (a : Fin 3 → ℝ≥0) (j : Fin 3), a j ≤ a (W a)) :
    (∀ v b h l : ℝ≥0, l ≤ h →
      (thirdUtility W 0 v ![v, h, l] < thirdUtility W 0 v ![b, h, l] ↔
        W ![v, h, l] ≠ 0 ∧ W ![b, h, l] = 0 ∧ l < v)) ∧
    ∀ v : ℝ≥0, 0 < v → ∃ h l b : ℝ≥0, l < v ∧ v < h ∧ h < b ∧
      thirdUtility W 0 v ![b, h, l] - thirdUtility W 0 v ![v, h, l] = (v : ℝ) / 2 := by
  have pay (v b h l : ℝ≥0) (lo : l ≤ h) (wins : W ![b, h, l] = 0) :
      thirdUtility W 0 v ![b, h, l] = (v : ℝ) - l := by
    have hb := legal ![b, h, l] 1; rw [wins] at hb; change h ≤ b at hb
    simp [thirdUtility, wins, min_eq_right lo, min_eq_right (lo.trans hb)]
  constructor
  · intro v b h l lo; by_cases ht : W ![v, h, l] = 0 <;> by_cases hb : W ![b, h, l] = 0
    · simp [ht, hb, pay _ _ _ _ lo ht, pay _ _ _ _ lo hb]
    · have hv := legal ![v, h, l] 2; rw [ht] at hv; change l ≤ v at hv
      have u : ¬ (v : ℝ) - l < 0 := not_lt.mpr (sub_nonneg.mpr hv)
      rw [pay _ _ _ _ lo ht]; simp [thirdUtility, hb, ht, u]
    · rw [pay _ _ _ _ lo hb]; simp [thirdUtility, ht, hb]
    · simp [thirdUtility, ht, hb]
  · intro v pos
    let l : ℝ≥0 := v / 2
    have lt : l < v := by dsimp [l]; exact div_lt_self pos (by norm_num)
    have hi : v < v + 1 := by simp
    have dev : v + 1 < v + 2 := by linarith
    have ht : W ![v, v + 1, l] ≠ 0 := by
      intro e; have m := legal ![v, v + 1, l] 1; rw [e] at m; exact hi.not_ge m
    have won := winner_strict legal (v + 2) (v + 1) l dev (lt.le.trans hi.le)
    refine ⟨v + 1, l, v + 2, lt, hi, dev,?_⟩
    rw [pay _ _ _ _ (lt.le.trans hi.le) won]; simp [thirdUtility, ht, l]; ring

/-- **No finite report is dominant at a positive value under the three-bidder third price.**
Fix the first bidder's positive value $v$ and any finite nonnegative proposed report $b$. For
every deterministic highest-bid winner rule there are fixed rival bids and a unilateral
replacement of $b$ that raises utility by exactly $v$. This does not depend on the priority
used for ties. At value zero, reporting zero instead weakly dominates every other bid.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.1, p. 264 (nontruthfulness question). The stronger nonexistence of any dominant report at each positive value, the gain and the zero-value exception are proved here. -/
theorem third_no_dominant (W : (Fin 3 → ℝ≥0) → Fin 3)
    (legal : ∀ (a : Fin 3 → ℝ≥0) (j : Fin 3), a j ≤ a (W a)) :
    (∀ (v b : ℝ≥0), 0 < v → ∃ (a : Fin 3 → ℝ≥0) (u : ℝ≥0), a 0 = b ∧
      thirdUtility W 0 v (Function.update a 0 u) - thirdUtility W 0 v a = v ∧
      thirdUtility W 0 v a < thirdUtility W 0 v (Function.update a 0 u)) ∧
    ∀ a : Fin 3 → ℝ≥0, thirdUtility W 0 0 a ≤ thirdUtility W 0 0 (Function.update a 0 0) := by
  constructor
  · intro v b pos
    let h := b + 1
    let u := h + 1
    let a : Fin 3 → ℝ≥0 := ![b, h, 0]
    have lt : b < h := by simp [h]
    have lost : W a ≠ 0 := by
      intro e; have m := legal a 1; rw [e] at m; exact lt.not_ge m
    have key := winner_strict legal u h 0 (by simp [u]) zero_le
    have eq : Function.update a 0 u = ![u, h, 0] := by funext i; fin_cases i <;> simp [a]
    refine ⟨a, u, rfl,?_⟩; rw [eq]; simp [thirdUtility, key, lost, a, pos]
  · intro a
    have z : thirdUtility W 0 0 (Function.update a 0 0) = 0 := by simp [thirdUtility]
    rw [z]; unfold thirdUtility; split_ifs <;> simp

end MathlibExt.GameTheory.SingleItemMisreport
