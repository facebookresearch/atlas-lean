/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Quality-ranked GSP and an equilibrium at the VCG charges

A bidder of quality $q$ and fixed value $v$ contributes $qv$ per unit of slot rate.
The submitted score is instead quality times bid. Transfers per impression are comparable
across bidders; a per-click price for the same slot is not, since it depends on the quality
of its occupant. Use finitely many ranked positions, with final rate zero and possibly more
zero-rate positions to accommodate additional losing bidders.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercises 15.6–15.7, p. 286 (quality model and weighted GSP question), and Lemma 15.5.3, pp. 278–279 (unweighted equilibrium). The fixed-value, positive-quality construction, weak orders and finite deviation comparisons below are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.QualityGSP

open Finset Function

variable {k : ℕ}

/-- **Impression charge of a rank under the marginal displacement formula.**
For nonincreasing effective values $w_i=q_i v_i$ and ordered slot rates $c$ ending at zero,
charge the sum of each lower bidder's effective value times the rate it loses when displaced
one position. A rank with zero rate has charge zero. The definition uses no per-click division.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, (15.3)–(15.4), p. 275 (unweighted displacement), and Exercise 15.6, p. 286 (quality-weighted VCG question). The weighted formula's equilibrium and minimal-price properties are proved here. -/
noncomputable def charge (c w : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : ℝ :=
  ∑ j : Fin k, if i ≤ j.castSucc then (c j.castSucc - c j.succ) * w j.succ else 0

private lemma last_zero (c w : Fin (k + 1) → ℝ) : charge c w (Fin.last k) = 0 := by
  apply sum_eq_zero; intro j _; exact ite_eq_right (not_le.mpr j.castSucc_lt_last)

private lemma step (c w : Fin (k + 1) → ℝ) (j : Fin k) :
    charge c w j.castSucc = (c j.castSucc - c j.succ) * w j.succ + charge c w j.succ := by
  let z := fun a : Fin k => (c a.castSucc - c a.succ) * w a.succ
  have h : charge c w j.castSucc = ∑ a : Fin k, ((if a = j then z a else 0) +
      (if j.succ ≤ a.castSucc then z a else 0)) := by
    apply sum_congr rfl; intro a _; change (if j.castSucc ≤ a.castSucc then z a else 0) = _
    rcases lt_trichotomy j a with h | rfl | h
    · simp [Fin.castSucc_le_castSucc_iff.mpr h.le, h.ne.symm,
        (show j.succ ≤ a.castSucc from h)]
    · simp [show ¬ j.succ ≤ j.castSucc by exact not_le.mpr Fin.castSucc_lt_succ]
    · have lt := Fin.castSucc_lt_castSucc_iff.mpr h
      simp [not_le.mpr lt, h.ne, not_le.mpr (lt.trans Fin.castSucc_lt_succ)]
  rw [h, sum_add_distrib]; simp only [sum_ite_eq', mem_univ, ite_true]; rfl

private lemma mass (c : Fin (k + 1) → ℝ) (end0 : c (Fin.last k) = 0) (i : Fin (k + 1)) :
    charge c (fun _ => 1) i = c i := by
  induction i using Fin.reverseInduction with
  | last => rw [last_zero, end0]
  | cast j ih => rw [step, ih, mul_one]; ring

private lemma bands (c w : Fin (k + 1) → ℝ) (hc : Antitone c) (hw : Antitone w)
    (end0 : c (Fin.last k) = 0) (nn : ∀ i, 0 ≤ w i) (j : Fin k) :
    0 ≤ charge c w j.castSucc ∧ charge c w j.castSucc ≤ c j.castSucc * w j.succ := by
  have hd (a : Fin k) := sub_nonneg.mpr (hc (Fin.castSucc_le_succ a))
  constructor
  · apply sum_nonneg; intro a _; split_ifs <;> first | exact mul_nonneg (hd a) (nn _) | rfl
  · rw [← mass c end0 j.castSucc]; unfold charge; rw [sum_mul]; apply sum_le_sum; intro a _
    split_ifs with h
    · rw [mul_one]; exact mul_le_mul_of_nonneg_left (hw (Fin.succ_le_succ_iff.mpr h)) (hd _)
    · simp

/-- **Least envy-free impression prices for quality-sorted positions.**
Fix a weakly decreasing rate schedule ending at zero and weakly decreasing effective values.
Each bidder weakly prefers its assigned position at the displacement charges to every other
position at those charges. Any other envy-free vector with outside price zero is at least as
large at every rank. The quality-sorted assignment maximizes total impression value among
all permutations. The algebra also permits zero rate differences and tied effective values.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Lemma 15.5.2, p. 277 (unweighted no envy), and Exercises 15.6–15.7, p. 286 (quality model). The explicit least envy-free impression prices and finite permutation optimum for effective values are proved here. -/
theorem supporting_prices (c w : Fin (k + 1) → ℝ) (hc : Antitone c) (hw : Antitone w)
    (end0 : c (Fin.last k) = 0) :
    (∀ i j, c j * w i - charge c w j ≤ c i * w i - charge c w i) ∧
    (∀ P : Fin (k + 1) → ℝ, P (Fin.last k) = 0 →
      (∀ i j, c j * w i - P j ≤ c i * w i - P i) → ∀ i, charge c w i ≤ P i) ∧
    (∀ σ : Equiv.Perm (Fin (k + 1)), ∑ i, c i * w (σ i) ≤ ∑ i, c i * w i) := by
  have expand (i j : Fin (k + 1)) : c j * w i - charge c w j =
      ∑ a : Fin k, if j ≤ a.castSucc then (c a.castSucc - c a.succ) * (w i - w a.succ) else 0 := by
    rw [← mass c end0 j]; unfold charge; rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl; intro a _; split_ifs <;> ring
  refine ⟨fun i j => ?_, ?_, fun _ => (hc.monovary hw).sum_mul_comp_perm_le_sum_mul⟩
  · rw [expand, expand]; apply sum_le_sum; intro a _
    have hd := sub_nonneg.mpr (hc (Fin.castSucc_le_succ a))
    split_ifs with h h' h''
    · rfl
    · have le := Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge h')
      exact mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr (hw le))
    · exact mul_nonneg hd (sub_nonneg.mpr (hw (h''.trans (Fin.castSucc_le_succ a))))
    · rfl
  · intro P out envy i; induction i using Fin.reverseInduction with
    | last => rw [last_zero, out]
    | cast j ih => have h := envy j.succ j.castSucc; rw [step]; nlinarith only [h, ih]

/-- **The marginal impression charge is the actual VCG externality with bidder quality.**
Fix an ordered slot-rate vector, including a last zero rate, and bids at true per-click values
in order of decreasing effective values $w=qv$. After deleting rank $i$, every remaining
bidder can be assigned a different position. The maximum rival welfare over these bijections
is exactly the original rivals' welfare plus the charge at $i$. Thus the matching GSP
transfer is a pivot charge measured per impression, not a rival bidder's per-click price.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, (15.3), p. 275 (unweighted externality), and Exercise 15.6, p. 286 (weighted extension question). The deletion optimum for effective values, allowing weak order and a dummy rank, is proved here. -/
theorem deletion_price (c w : Fin (k + 1) → ℝ) (hc : Antitone c) (hw : Antitone w)
    (i : Fin (k + 1)) : IsGreatest (Set.range (fun σ : Equiv.Perm (Fin k) =>
      ∑ a, c a.castSucc * w (i.succAbove (σ a))))
    (charge c w i + ∑ a, c (i.succAbove a) * w (i.succAbove a)) := by
  let o := w ∘ i.succAbove
  have eq : charge c w i + ∑ a, c (i.succAbove a) * w (i.succAbove a) =
      ∑ a, c a.castSucc * o a := by
    unfold charge; rw [← sum_add_distrib]; apply sum_congr rfl; intro a _
    by_cases le : i ≤ a.castSucc
    · simp only [o, Function.comp_apply, ite_eq_left le, Fin.succAbove_of_le_castSucc _ _ le]; ring
    · simp [o, le, Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge le)]
  rw [eq]; refine ⟨⟨Equiv.refl _, rfl⟩, ?_⟩; rintro _ ⟨σ, rfl⟩
  have ord := (hc.comp_monotone Fin.strictMono_castSucc.monotone).monovary
    (hw.comp_monotone (Fin.strictMono_succAbove i).monotone)
  exact ord.sum_mul_comp_perm_le_sum_mul

private lemma capped_mono (f : Fin (k + 1) → ℝ) (i : Fin (k + 1))
    (left : ∀ a : Fin k, a.castSucc < i → f a.castSucc ≤ f a.succ)
    (right : ∀ a : Fin k, i ≤ a.castSucc → f a.succ ≤ f a.castSucc) (j : Fin (k + 1)) :
    f j ≤ f i := by
  have up : Monotone (fun t => f (min t i)) := by
    apply Fin.monotone_iff_le_succ.mpr; intro a
    by_cases h : a.castSucc < i
    · simp [min_eq_left h.le, min_eq_left (Fin.castSucc_lt_iff_succ_le.mp h), left a h]
    · have le := le_of_not_gt h
      simp [min_eq_right le, min_eq_right (le.trans (Fin.castSucc_le_succ a))]
  have down : Monotone (fun t => OrderDual.toDual (f (max t i))) := by
    apply Fin.monotone_iff_le_succ.mpr; intro a; change f (max a.succ i) ≤ f (max a.castSucc i)
    by_cases h : a.castSucc < i
    · simp [max_eq_right h.le, max_eq_right (Fin.castSucc_lt_iff_succ_le.mp h)]
    · have le := le_of_not_gt h
      simp [max_eq_left le, max_eq_left (le.trans (Fin.castSucc_le_succ a)), right a le]
  rcases le_total j i with le | le
  · simpa [min_eq_left le] using up le
  · have h : f (max j i) ≤ f (max i i) := down le; simpa [max_eq_left le] using h

/-- **Exact interval constraints on all envy-free impression payments.**
For decreasing effective values $w$ and rates $c$, a vector $P$ of amounts per impression
supports the ordered allocation without envy exactly when every adjacent price difference
lies between its rate difference times the lower and upper bidders' effective values.
Equal-rate positions must have equal impression payments. This is a characterization of
envy-free supporting prices, not a claim that every GSP equilibrium is envy-free.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Lemmas 15.5.2–15.5.3, pp. 277–279 (envy and a supporting equilibrium), and Exercise 15.7, p. 286. The entire adjacent-difference characterization for the fixed quality-score model is proved here. -/
theorem envy_free_iff (c w P : Fin (k + 1) → ℝ) (hc : Antitone c) (hw : Antitone w) :
    (∀ i j, c j * w i - P j ≤ c i * w i - P i) ↔
      ∀ a : Fin k, let Δ := c a.castSucc - c a.succ
        Δ * w a.succ ≤ P a.castSucc - P a.succ ∧ P a.castSucc - P a.succ ≤ Δ * w a.castSucc := by
  constructor
  · intro h a
    exact ⟨by nlinarith only [h a.succ a.castSucc], by nlinarith only [h a.castSucc a.succ]⟩
  · intro bands i; apply capped_mono
    · intro a h; have v := hw (Fin.castSucc_lt_iff_succ_le.mp h)
      have diff := sub_nonneg.mpr (hc (Fin.castSucc_le_succ a))
      nlinarith only [(bands a).1, mul_nonneg diff (sub_nonneg.mpr v)]
    · intro a h; have v := hw h; have diff := sub_nonneg.mpr (hc (Fin.castSucc_le_succ a))
      nlinarith only [(bands a).2, mul_nonneg diff (sub_nonneg.mpr v)]

/-- **Equilibrium scores in a quality-ranked auction.**
Given sorted effective values $w$, let the top bidder submit its own effective value as its
score. At each successive rank, submit the preceding rank's impression charge divided by its
slot rate. If that preceding rate is zero, use the bidder's own effective value instead.
The actual bid in currency per click is this score divided by the bidder's positive quality.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Lemma 15.5.3, p. 278 (shifted price bids in the unweighted case), and Exercise 15.7, p. 286 (weighted analogue requested). The score construction, fallback on zero rates and weak-order equilibrium are proved here. -/
noncomputable def score (c w : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : ℝ :=
  Fin.cases (w 0) (fun j => if c j.castSucc = 0 then w j.succ
    else charge c w j.castSucc / c j.castSucc) i

private lemma score_spec (c w : Fin (k + 1) → ℝ) (hc : Antitone c) (hw : Antitone w)
    (end0 : c (Fin.last k) = 0) (nn : ∀ i, 0 ≤ w i) :
    (∀ i, 0 ≤ score c w i ∧ score c w i ≤ w i) ∧ Antitone (score c w) ∧
      ∀ j : Fin k, c j.castSucc * score c w j.succ = charge c w j.castSucc := by
  have cp (i : Fin (k + 1)) : 0 ≤ c i := end0 ▸ hc i.le_last
  have localB (j : Fin k) := bands c w hc hw end0 nn j
  have bound (i : Fin (k + 1)) : 0 ≤ score c w i ∧ score c w i ≤ w i := by
    refine Fin.cases ⟨nn 0, le_rfl⟩ (fun j => ?_) i
    simp only [score, Fin.cases_succ]; split_ifs with h
    · exact ⟨nn _, le_rfl⟩
    · have pos := lt_of_le_of_ne (cp _) (Ne.symm h)
      refine ⟨div_nonneg (localB j).1 pos.le, (div_le_iff₀ pos).mpr ?_⟩
      simpa [mul_comm] using (localB j).2
  have formula (j : Fin k) : c j.castSucc * score c w j.succ = charge c w j.castSucc := by
    simp only [score, Fin.cases_succ]; split_ifs with h
    · rw [h, zero_mul]; exact le_antisymm (localB j).1 (by simpa [h] using (localB j).2)
    · field_simp
  refine ⟨bound, ?_, formula⟩
  change Monotone (OrderDual.toDual ∘ score c w)
  apply Fin.monotone_iff_le_succ.mpr; intro j; change score c w j.succ ≤ score c w j.castSucc
  cases k with
  | zero => exact j.elim0
  | succ n =>
    refine Fin.cases ?_ (fun a => ?_) j
    · exact (bound _).2.trans (hw (Fin.zero_le _))
    · let l := a.castSucc
      have bridge : l.succ = a.succ.castSucc := rfl
      by_cases z : c l.castSucc = 0
      · have eq : score c w l.succ = w l.succ := by simp [score, z]
        rw [← bridge, eq]; exact (bound _).2.trans (hw (bridge ▸ Fin.castSucc_le_succ a.succ))
      · have p : 0 < c l.castSucc := lt_of_le_of_ne (cp _) (Ne.symm z)
        have f := formula l; rw [step, bridge, ← formula a.succ] at f
        have diff := sub_nonneg.mpr (hc (Fin.castSucc_le_succ l))
        have v := (bound a.succ.succ).2.trans (hw (Fin.castSucc_le_succ a.succ))
        rw [bridge] at diff
        apply le_of_mul_le_mul_left (a := c l.castSucc) _ p
        nlinarith only [f, mul_nonneg diff (sub_nonneg.mpr v)]

/-- **Critical per-click price for a specified sorted bid profile.**
A ranking permutation lists bidder labels in slot order, with the last rank outside. At a
rank other than the last, divide the next bidder's submitted quality-times-bid score by the
*current* bidder's positive quality. The final rank pays zero. At a tie this is the critical
infimum; whether equality retains the position depends on the priority convention.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.7, p. 286 (quality-weighted ordering and retention price). The ratio, explicit rank and final-rank conventions and their consequences are proved here. -/
noncomputable def perClick (q b : Fin (k + 1) → ℝ) (σ : Equiv.Perm (Fin (k + 1)))
    (j : Fin (k + 1)) : ℝ :=
  Fin.lastCases 0 (fun a : Fin k => (q (σ a.succ) * b (σ a.succ)) / q (σ a.castSucc)) j

private lemma next_bound (s t : Fin (k + 1) → ℝ) (i : Fin (k + 1)) (σ : Equiv.Perm (Fin (k + 1)))
    (hs : Antitone s) (ht : Antitone (t ∘ σ)) (fixed : ∀ a, a ≠ i → t a = s a)
    (j : Fin k) (rank : σ j.castSucc = i) : s j.succ ≤ t (σ j.succ) := by
  by_contra! small
  have maps : Set.MapsTo σ.symm (Iic j.succ : Finset _) (Iic j.castSucc : Finset _) := by
    intro a ha; have ha' := mem_Iic.mp ha; apply mem_Iic.mpr
    by_cases e : a = i
    · rw [e, ← rank, σ.symm_apply_apply]
    · by_contra! late
      have lower := ht (Fin.castSucc_lt_iff_succ_le.mp late)
      change t (σ (σ.symm a)) ≤ t (σ j.succ) at lower
      rw [σ.apply_symm_apply, fixed a e] at lower; exact small.not_ge ((hs ha').trans lower)
  have count := card_le_card_of_injOn _ maps σ.symm.injective.injOn
  simp only [Fin.card_Iic, Fin.val_succ, Fin.val_castSucc] at count; omega

private lemma safe_move (c q v b s P : Fin (k + 1) → ℝ) (cp : ∀ i, 0 ≤ c i)
    (end0 : c (Fin.last k) = 0) (qp : ∀ i, 0 < q i) (hs : Antitone s)
    (eff : ∀ i, q i * b i = s i) (out : P (Fin.last k) = 0)
    (pay : ∀ j : Fin k, c j.castSucc * s j.succ = P j.castSucc)
    (envy : ∀ i j, c j * (q i * v i) - P j ≤ c i * (q i * v i) - P i)
    (i : Fin (k + 1)) (x : ℝ) (σ : Equiv.Perm (Fin (k + 1)))
    (ht : Antitone ((fun a => q a * update b i x a) ∘ σ)) : let r := σ.symm i
      q i * c r * (v i - perClick q (update b i x) σ r) ≤ c i * (q i * v i) - P i := by
  intro r; let t := fun a => q a * update b i x a
  have fixed (a) (h : a ≠ i) : t a = s a := by simp [t, h, eff]
  have dep (r : Fin (k + 1)) (equal : σ r = i) :
      P r ≤ q i * c r * perClick q (update b i x) σ r := by
    revert equal; refine Fin.lastCases ?_ (fun j h => ?_) r
    · intro _; simp [out, end0]
    · have le := next_bound s t i σ hs ht fixed j h
      rw [← pay]; simp only [perClick, Fin.lastCases_castSucc, h]
      have ident : q i * c j.castSucc * (t (σ j.succ) / q i) = c j.castSucc * t (σ j.succ) := by
        field_simp [(qp _).ne']
      change _ ≤ q i * c j.castSucc * (t (σ j.succ) / q i); rw [ident]
      exact mul_le_mul_of_nonneg_left le (cp _)
  nlinarith only [envy i r, dep r (σ.apply_symm_apply i)]

/-- **VCG-matching Nash bids for fixed values and positive bidder qualities.**
Index bidders in weakly decreasing order of $q_i v_i$. The common slot rates decrease weakly
and the last rank has no clicks. Divide each constructed score by its own positive quality
to obtain a nonnegative bid no greater than value. With initial equal-score ties resolved by
index, this profile implements the quality-sorted allocation and its VCG impression charges.
For every replacement bid and *every* compatible new ranking, true utility after the change
is at most the original utility. This is an equilibrium, not a dominance assertion. Extra
losers may be represented by trailing zero rates; their expected charges vanish.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercises 15.6–15.7, p. 286, and Lemma 15.5.3, pp. 278–279 (unweighted equilibrium). The fixed-input construction for positive qualities, general finite weak orders, non-overbidding and arbitrary ties after deviations is proved here. -/
theorem weighted_equilibrium (c q v : Fin (k + 1) → ℝ) (hc : Antitone c)
    (end0 : c (Fin.last k) = 0) (pos : ∀ i, 0 < q i) (nn : ∀ i, 0 ≤ v i)
    (sorted : Antitone (fun i => q i * v i)) :
    let w := fun i => q i * v i
    let b := fun i => score c w i / q i
    (∀ i, 0 ≤ b i ∧ b i ≤ v i) ∧ Tuple.sortDesc (fun i => q i * b i) = Equiv.refl _ ∧
    (∀ i, q i * c i * perClick q b (Equiv.refl _) i = charge c w i) ∧
    ∀ (i : Fin (k + 1)) (x : ℝ) (σ : Equiv.Perm (Fin (k + 1))), let d := update b i x
      Antitone ((fun a => q a * d a) ∘ σ) → let j := σ.symm i
        q i * c j * (v i - perClick q d σ j) ≤
          q i * c i * (v i - perClick q b (Equiv.refl _) i) := by
  intro w b
  have spec := score_spec c w hc sorted end0 (fun i => mul_nonneg (pos i).le (nn i))
  have scaled (i) : q i * b i = score c w i := by dsimp only [b]; field_simp [(pos i).ne']
  have cp (i) : 0 ≤ c i := end0 ▸ hc (Fin.le_last i)
  have pay (i) : q i * c i * perClick q b (Equiv.refl _) i = charge c w i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [perClick, end0, last_zero]
    · simp only [perClick, Fin.lastCases_castSucc, Equiv.refl_apply, scaled, ← spec.2.2]
      field_simp [(pos _).ne']
  refine ⟨fun i => ⟨div_nonneg (spec.1 _).1 (pos _).le,
    (div_le_iff₀ (pos _)).mpr (by simpa only [w, mul_comm] using (spec.1 i).2)⟩, ?_, pay, ?_⟩
  · symm; apply Tuple.eq_sortDesc_iff.mpr; constructor
    · simpa only [scaled, Equiv.coe_refl, Function.comp_id] using spec.2.1
    · exact fun _ _ h _ => h
  · intro i x σ d ht r
    have le := safe_move c q v b (score c w) (charge c w) cp end0 pos spec.2.1 scaled
      (last_zero c w) spec.2.2 (supporting_prices c w hc sorted end0).1 i x σ ht
    change q i * c r * (v i - perClick q d σ r) ≤ _ at le
    nlinarith only [le, pay i]

/-- **Implementing every normalized envy-free supporting price vector.**
There is one outside bidder, all allocated ranks have positive rates and every bidder has
positive quality. Index by decreasing effective value, and break initial score ties by that
index. Every envy-free impression-price vector with outside price zero is realized by a
nonnegative pure GSP equilibrium. Each unilateral replacement is tested against all new tie
orders. Unlike the least-price construction, the bids realizing other supports need not all
be bounded by the corresponding values.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.7, p. 286 and Lemma 15.5.3, p. 278 (an equilibrium reproducing VCG). The implementation of every normalized envy-free price vector with positive real slot rates is proved here. -/
theorem realize_support (c q v P : Fin (k + 1) → ℝ) (hc : Antitone c)
    (last : c (Fin.last k) = 0) (slots : ∀ j : Fin k, 0 < c j.castSucc)
    (qp : ∀ i, 0 < q i) (nn : ∀ i, 0 ≤ v i) (hw : Antitone (fun i => q i * v i))
    (out : P (Fin.last k) = 0)
    (envy : ∀ i j, c j * (q i * v i) - P j ≤ c i * (q i * v i) - P i) :
    ∃ b : Fin (k + 1) → ℝ, (∀ i, 0 ≤ b i) ∧
      Tuple.sortDesc (fun i => q i * b i) = Equiv.refl _ ∧
      (∀ i, q i * c i * perClick q b (Equiv.refl _) i = P i) ∧
      ∀ (i : Fin (k + 1)) (x : ℝ) (σ : Equiv.Perm (Fin (k + 1))), let d := update b i x
        Antitone ((fun a => q a * d a) ∘ σ) → let r := σ.symm i
          q i * c r * (v i - perClick q d σ r) ≤
            q i * c i * (v i - perClick q b (Equiv.refl _) i) := by
  let w := fun i => q i * v i
  let s : Fin (k + 1) → ℝ := Fin.cases (motive := fun _ => ℝ) (w 0)
    (fun j => P j.castSucc / c j.castSucc)
  let b := fun j => s j / q j
  have sc (j) : q j * b j = s j := by dsimp only [b]; field_simp [(qp _).ne']
  have cp (i : Fin (k + 1)) : 0 ≤ c i := last ▸ hc i.le_last
  have bound (i) : 0 ≤ P i ∧ P i ≤ c i * w i := by
    constructor
    · have l := envy (Fin.last k) i; rw [last, out, zero_mul, sub_zero] at l
      linarith [mul_nonneg (cp i) (mul_nonneg (qp (Fin.last k)).le (nn (Fin.last k)))]
    · have l := envy i (Fin.last k); rw [last, out, zero_mul, sub_zero] at l
      exact sub_nonneg.mp l
  have adj := (envy_free_iff c w P hc hw).mp envy
  have formula (j : Fin k) : c j.castSucc * s j.succ = P j.castSucc := by
    simp only [s, Fin.cases_succ]; field_simp [(slots _).ne']
  have upper (j : Fin k) : s j.succ ≤ w j.castSucc := by
    apply le_of_mul_le_mul_left (a := c j.castSucc) _ (slots j); rw [formula]; exact (bound _).2
  have hs : Antitone s := by
    change Monotone (OrderDual.toDual ∘ s); apply Fin.monotone_iff_le_succ.mpr; intro j
    change s j.succ ≤ s j.castSucc; cases k with
    | zero => exact j.elim0
    | succ n =>
      refine Fin.cases (upper 0) (fun a => ?_) j
      let l := a.castSucc
      have e : l.succ = a.succ.castSucc := rfl
      have inc := (adj l).1; rw [e, ← formula l, ← formula a.succ, e] at inc
      have diff := sub_nonneg.mpr (hc (Fin.castSucc_le_succ l)); rw [e] at diff
      apply le_of_mul_le_mul_left (a := c l.castSucc) _ (slots l)
      nlinarith only [inc, mul_nonneg diff (sub_nonneg.mpr (upper a.succ))]
  have receipt (i) : q i * c i * perClick q b (Equiv.refl _) i = P i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [last, out]
    · simp only [perClick, Fin.lastCases_castSucc, Equiv.refl_apply, sc, ← formula]
      field_simp [(qp _).ne']
  refine ⟨b, fun i => div_nonneg ?_ (qp _).le, ?_, receipt, ?_⟩
  · refine Fin.cases (mul_nonneg (qp 0).le (nn 0)) (fun j => ?_) i
    exact div_nonneg (bound _).1 (slots _).le
  · symm; apply Tuple.eq_sortDesc_iff.mpr
    exact ⟨by simpa only [sc, Equiv.coe_refl, Function.comp_id] using hs, fun _ _ h _ => h⟩
  · intro i x σ d ht r
    have le := safe_move c q v b s P cp last qp hs sc out formula envy i x σ ht
    change q i * c r * (v i - perClick q d σ r) ≤ _ at le; nlinarith only [le, receipt i]

/-- **Affordable VCG-matching click prices and exact units.**
With strictly positive bidder qualities and decreasing nonnegative effective values, the
critical price per click in a winning rank is between zero and that bidder's value. At each
positive-rate rank it equals the displacement charge divided by the product of that slot's
rate and its occupant's quality. The upper bound can be sharpened to the effective value of
the next bidder divided by the winner's quality. At rate zero the impression transfer vanishes;
the payment identity then does not by itself determine a click price.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, (15.3)–(15.4), p. 275 and Exercises 15.6–15.7, p. 286 (weighted VCG and GSP questions). The unit conversion and quality-sensitive adjacent-value bound at the constructed equilibrium are proved here. -/
theorem click_price_bounds (c q v : Fin (k + 1) → ℝ) (hc : Antitone c)
    (end0 : c (Fin.last k) = 0) (pos : ∀ i, 0 < q i) (nn : ∀ i, 0 ≤ v i)
    (ord : Antitone (fun i => q i * v i)) (j : Fin k) :
    let w := fun i => q i * v i
    let b := fun i => score c w i / q i
    let p := perClick q b (Equiv.refl _) j.castSucc
    0 ≤ p ∧ p ≤ w j.succ / q j.castSucc ∧ w j.succ / q j.castSucc ≤ v j.castSucc ∧
      (0 < c j.castSucc → p = charge c w j.castSucc / (q j.castSucc * c j.castSucc)) ∧
      (c j.castSucc = 0 → charge c w j.castSucc = 0) := by
  intro w b p
  have bounds := (score_spec c w hc ord end0 (fun i => mul_nonneg (pos _).le (nn i))).1 j.succ
  have price := (weighted_equilibrium c q v hc end0 pos nn ord).2.2.1 j.castSucc
  change q j.castSucc * c j.castSucc * p = charge c w j.castSucc at price
  have eq : p = score c w j.succ / q j.castSucc := by
    simp only [p, perClick, Fin.lastCases_castSucc, Equiv.refl_apply, b]; field_simp [(pos _).ne']
  refine ⟨eq ▸ div_nonneg bounds.1 (pos _).le, eq ▸ div_le_div_of_nonneg_right bounds.2 (pos _).le,
    (div_le_iff₀ (pos _)).mpr ?_, fun h => (eq_div_iff (mul_pos (pos _) h).ne').mpr ?_, ?_⟩
  · simpa only [w, mul_comm] using ord (Fin.castSucc_le_succ j)
  · rwa [mul_comm]
  · intro h; simpa [h] using price.symm

/-- **Tie attainment of the quality-adjusted bid cutoff.**
For a positive quality $q$ and a fixed rival score $s\ge0$, the least upper-rank bid with
priority at equality is $s/q$. If the rival wins equality, $s/q$ is the infimum over
competitive nonnegative real bids but is not a minimum. At quality zero no bid can beat a
positive rival score, so dividing by zero cannot produce a valid retention price.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.7, p. 286 (minimum bid to retain a slot). The weak/strict cutoffs, nonattainment and zero-quality obstruction are proved here. -/
theorem retention_boundary {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) :
    IsLeast {x : ℝ | 0 ≤ x ∧ s ≤ q * x} (s / q) ∧
    IsGLB {x : ℝ | 0 ≤ x ∧ s < q * x} (s / q) ∧
    (¬ ∃ x, IsLeast {y : ℝ | 0 ≤ y ∧ s < q * y} x) ∧
    (0 < s → ∀ x : ℝ, ¬ s ≤ 0 * x) := by
  have pos := div_nonneg hs hq.le
  have le (a : ℝ) : s ≤ q * a ↔ s / q ≤ a := by rw [div_le_iff₀ hq, mul_comm]
  have lt (a : ℝ) : s < q * a ↔ s / q < a := by rw [div_lt_iff₀ hq, mul_comm]
  refine ⟨⟨⟨pos, (le _).mpr le_rfl⟩, fun _ h => (le _).mp h.2⟩, ⟨fun _ h => ((lt _).mp h.2).le, ?_⟩,
    ?_, fun p x => by simpa using p.not_ge⟩
  · intro z lb; by_contra! h
    obtain ⟨m, hm, hz⟩ := exists_between h
    have mem : m ∈ {x : ℝ | 0 ≤ x ∧ s < q * x} := ⟨pos.trans hm.le, (lt _).mpr hm⟩
    exact hz.not_ge (lb mem)
  · rintro ⟨x, hx, minx⟩; obtain ⟨m, hm, hmx⟩ := exists_between ((lt _).mp hx.2)
    exact hmx.not_ge (minx ⟨pos.trans hm.le, (lt _).mpr hm⟩)

end MathlibExt.GameTheory.QualityGSP
