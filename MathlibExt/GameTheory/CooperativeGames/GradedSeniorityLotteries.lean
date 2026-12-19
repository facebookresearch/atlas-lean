/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Public estate grades for lotteries over seniority -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.GradedSeniorityLotteries

/-- **Expected recovery error when only the estate grade is disclosed.** Claims
are $a<b$. For any estate $z$ between the two claim sizes, the smaller creditor
gets all $a$ when senior and nothing when junior. If that creditor is senior with
probability $f$, subtract its proportional share of the estate from its expected
payment. The other creditor has exactly the opposite discrepancy.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares allocations.
The seniority lottery and proportional recovery benchmark are specified here. -/
def error (a b f z : ℝ) := a * f - a * z / (a + b)

/-- **The optimal estate grades are equally spaced and use different seniority lotteries.**
With $0<a<b$ and $n>0$ ordered grades covering $[a,b]$, the least possible worst
absolute expected recovery error is $a(b-a)/(2n(a+b))$. The cutoffs must divide
the interval into equal pieces. Each grade gives the smaller creditor seniority
with probability equal to that grade's midpoint divided by total claims. These
choices are forced at the minimum even when arbitrary zero-width grades are
permitted. Both adjacent lotteries are tested at a shared endpoint; interior
estates use the lottery of their own grade.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns claims on
a resource. The optimal disclosure grades and equality conditions are derived here. -/
theorem grades (a b : ℝ) (claims : 0 < a ∧ a < b) (n : ℕ) (count : 0 < n) :
    let T := a + b; let W := (b - a) / n; let E := a * W / (2 * T)
    let C := fun j : ℕ => a + j * W; let P := fun j => (C j + W / 2) / T
    let safe := fun (c f : ℕ → ℝ) e => c 0=a ∧ c n=b ∧ ∀ j<n,
      c j≤c (j + 1) ∧ f j ∈ Set.Icc 0 1 ∧ ∀ z ∈ Set.Icc (c j) (c (j + 1)),|error a b (f j) z|≤e
    (∀ e, (∃ c f, safe c f e) ↔ E≤e) ∧
      ∀ c f, safe c f E ↔ (∀ j≤n, c j=C j) ∧ ∀ j<n, f j=P j := by
  intro T W E C P safe; obtain ⟨ap, ab⟩ := claims; have bp := ap.trans ab
  have tp : 0<T := add_pos ap bp; have np : (0 : ℝ)<n := by exact_mod_cast count
  have wp : 0<W := div_pos (sub_pos.mpr ab) np
  have width : W * n=b - a := div_mul_cancel₀ _ np.ne'
  have val : E * (2 * T)=a * W := div_mul_cancel₀ _ (by positivity)
  have ev f z : error a b f z * T=a * (f * T - z) := by dsimp [error, T]; field_simp [tp.ne']
  have cover e (en : E≤e) : safe C P e := by
    refine ⟨by simp [C], by dsimp [C]; linarith only [width], ?_⟩; intro j jn
    have step : C (j + 1)=C j + W := by dsimp [C]; push_cast; ring
    have non : 0≤C j := by dsimp [C]; positivity
    have le : C (j + 1)≤b := by
      have ij : ((j : ℝ) + 1)≤n := by exact_mod_cast jn
      dsimp [C]; push_cast; nlinarith only [width, mul_le_mul_of_nonneg_right ij wp.le]
    have pay : P j * T=C j + W / 2 := div_mul_cancel₀ _ tp.ne'
    refine ⟨by linarith only [step, wp],⟨div_nonneg (by linarith) tp.le, (div_le_one tp).2 ?_⟩, ?_⟩
    · dsimp [T]; linarith only [le, step, wp, ap]
    · intro z hz; apply le_trans _ en; apply abs_le.mpr; constructor
      · apply (mul_le_mul_iff_of_pos_right tp).mp
        nlinarith only [ev (P j) z, congrArg (fun y : ℝ => a * y) pay, val,
          mul_nonneg ap.le (sub_nonneg.mpr hz.2), congrArg (fun y : ℝ => a * y) step]
      · apply (mul_le_mul_iff_of_pos_right tp).mp
        nlinarith only [ev (P j) z, congrArg (fun y : ℝ => a * y) pay, val,
          mul_nonneg ap.le (sub_nonneg.mpr hz.1)]
  have increments c f e (ok : safe c f e) j (hi : j<n) :
      a * (c (j + 1) - c j)≤2 * e * T ∧
        a * (f j * T - c j)≤e * T ∧ -e * T≤a * (f j * T - c (j + 1)) := by
    obtain ⟨ord, _, h⟩ := ok.2.2 j hi
    have l := mul_le_mul_of_nonneg_right (abs_le.mp (h (c j) ⟨le_rfl, ord⟩)).2 tp.le
    have u := mul_le_mul_of_nonneg_right (abs_le.mp (h (c (j + 1)) ⟨ord, le_rfl⟩)).1 tp.le
    rw [ev] at l u; exact ⟨by nlinarith only [u, l], l, by linarith only [u]⟩
  have sumBound c f e (ok : safe c f e) j k (ord : j≤k) (cap : k≤n) :
      a * (c k - c j)≤((k : ℝ) - j) * (2 * e * T) := by
    induction k with
    | zero => have z : j=0 := by omega
              subst j; simp
    | succ k ih =>
      rcases eq_or_lt_of_le ord with eq|lt
      · subst j; simp
      · have prev := ih (by omega) (by omega); have step := (increments c f e ok k (by omega)).1
        push_cast; nlinarith only [prev, step]
  have lower c f e (ok : safe c f e) : E≤e := by
    have lim := sumBound c f e ok 0 n (Nat.zero_le _) le_rfl; rw [ok.1, ok.2.1] at lim
    push_cast at lim
    by_contra no
    have bad := mul_pos (mul_pos np (show 0<2 * T by positivity)) (sub_pos.mpr (lt_of_not_ge no))
    nlinarith only [lim, bad, congrArg (fun z : ℝ => z * a) width,
      congrArg (fun z : ℝ => z * (n : ℝ)) val]
  refine ⟨fun e => ⟨fun ⟨c, f, ok⟩ => lower c f e ok, fun h => ⟨C, P, cover e h⟩⟩, ?_⟩
  intro c f; constructor
  · intro ok; have cuts j (ord : j≤n) : c j=C j := by
      have l := sumBound c f E ok 0 j (Nat.zero_le _) ord
      have u := sumBound c f E ok j n ord le_rfl; rw [ok.1] at l; rw [ok.2.1] at u
      apply (mul_left_cancel₀ ap.ne'); dsimp [C]; push_cast at l
      nlinarith only [l, u, congrArg (fun z : ℝ => z * (j : ℝ)) val,
        congrArg (fun z : ℝ => z * (n : ℝ)) val, congrArg (fun z : ℝ => a * z) width]
    refine ⟨cuts, ?_⟩; intro j small; have data := (increments c f E ok j small).2
    rw [cuts j (by omega), cuts (j + 1) small] at data; dsimp only [P]
    apply (eq_div_iff tp.ne').2; apply (mul_left_cancel₀ ap.ne')
    dsimp [C] at data ⊢; push_cast at data
    nlinarith only [data.1, data.2, val]
  · rintro ⟨cuts, probs⟩; have ok := cover E le_rfl
    refine ⟨(cuts 0 (by omega)).trans ok.1, (cuts n le_rfl).trans ok.2.1, ?_⟩
    intro j small; rw [cuts j (by omega), cuts (j + 1) small, probs j small]; exact ok.2.2 j small

end MathlibExt.GameTheory.GradedSeniorityLotteries
