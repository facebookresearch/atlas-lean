/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Retiming sales across equal commission periods -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SalesRebookingCommission
open Finset

/-- **Commission paid in a period of whole-unit sales.** Selling $j$ units earns
the sum of the first $j$ marginal commission rates. The same ladder is restarted
in each period. Rebooking $k$ sales from one of two periods of size $m$ produces
period sizes $m-k$ and $m+k$ without changing the two-period sales total.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares returns
on feasible actions. The reset and rebooking rules are specified here. -/
def bill (r : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range j, r i

/-- **The sharp charge per shifted sale does not shrink when fewer shifts are allowed.**
Start with $m>0$ sales per period. The same unknown marginal rates are weakly
increasing, lie between zero and one, and pay a known total $P$ at $2m$ units,
where $0≤P≤2m$. Across compatible ladders, moving $k≤m$ sales between periods
can raise the bill by at most $k\min(P,2m-P)/m$. One ladder attains this for every
$k$ simultaneously, including zero. For every positive cap of at most $m$ rebooked
units, a charge per moved unit deters every strictly profitable shift under every
compatible ladder exactly from this same per-unit threshold upwards. Equal-payoff
moves need not be deterred. The upper certificate uses the increasing rates even
when the known total is near the bottom or the top of the allowed range.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses feasible
payoff comparisons. The uniform rebooking bound and sharp charge are derived here. -/
theorem safeguard (m : ℕ) (live : 0 < m) (P : ℝ) (total : P ∈ Set.Icc 0 (2 * (m : ℝ))) :
    let ok := fun r : ℕ → ℝ => (∀ i<2 * m, r i ∈ Set.Icc 0 1) ∧
      MonotoneOn r (Set.Iio (2 * m)) ∧ bill r (2 * m)=P
    let gain := fun r k => bill r (m + k) + bill r (m - k) - 2 * bill r m
    let W := min P (2 * m - P) / m
    (∀ r, ok r → ∀ k≤m, gain r k≤k * W) ∧ (∃ r, ok r ∧ ∀ k≤m, gain r k=k * W) ∧
      ∀ s : ℕ, 0<s → s≤m → ∀ f : ℝ, (∀ r, ok r → ∀ k≤s, gain r k≤k * f) ↔ W≤f := by
  classical
  intro ok gain W; have mp : 0<(m : ℝ) := by exact_mod_cast live
  have inc r j : bill r (j + 1)=bill r j + r j := sum_range_succ ..
  have step r j (h : j<m) : gain r (j + 1)=gain r j + (r (m + j) - r (m - 1 - j)) := by
    dsimp [gain]; rw [show m + (j + 1)=m + j + 1 by omega, inc,
      show m - j=(m - 1 - j) + 1 by omega, inc, show m - (j + 1)=m - 1 - j by omega]; ring
  have endVal r (h : ok r) : gain r m≤min P (2 * (m : ℝ) - P) := by
    have left : 0≤bill r m :=
      sum_nonneg (fun i hi => (h.1 i (by have z := mem_range.mp hi; omega)).1)
    have last : (∑ i ∈ range m, r (m + i))≤m := by
      calc _ ≤ ∑ _i ∈ range m, (1 : ℝ) :=
             sum_le_sum fun i hi => (h.1 _ (by have z := mem_range.mp hi; omega)).2
           _ = _ := by simp
    have add : bill r m + (∑ i ∈ range m, r (m + i))=P := by
      rw [← h.2.2, show 2 * m=m + m by omega]; exact (sum_range_add ..).symm
    dsimp [gain]; rw [← two_mul, h.2.2, Nat.sub_self]; have zero : bill r 0=0 := by simp [bill]
    rw [zero]; exact le_min (by linarith only [left]) (by linarith only [add, last])
  have bound r (h : ok r) k (km : k≤m) : gain r k≤k * W := by
    let v := fun j : ℕ => r (m + j) - r (m - 1 - j)
    have mono i j (ij : i≤j) (jm : j<m) : v i≤v j := sub_le_sub
      (h.2.1 (by change m + i<2 * m; omega) (by change m + j<2 * m; omega) (by omega))
      (h.2.1 (by change m - 1 - j<2 * m; omega) (by change m - 1 - i<2 * m; omega) (by omega))
    have form j (jm : j≤m) : gain r j=∑ i ∈ range j, v i := by
      induction j with
      | zero => simp [gain]; ring
      | succ j ih => rw [step r j (by omega), ih (by omega), sum_range_succ]
    have prefixBound j (hj : k≤j) (jm : j≤m) : (j : ℝ) * gain r k≤(k : ℝ) * gain r j := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j lo ih =>
        have upper : gain r k≤(k : ℝ) * v j := by
          rw [form k km]
          calc _ ≤ ∑ _i ∈ range k, v j :=
                 sum_le_sum fun i hi => mono _ _ (by have e := mem_range.mp hi; omega) (by omega)
               _ = _ := by simp
        rw [step r j (by omega), Nat.cast_add_one]; change _≤(k : ℝ) * (gain r j + v j)
        nlinarith only [upper, ih (by omega)]
    change _≤(k : ℝ) * (min P (2 * (m : ℝ) - P) / m); rw [← mul_div_assoc, le_div_iff₀ mp]
    have z := mul_le_mul_of_nonneg_left (endVal r h) (Nat.cast_nonneg k)
    nlinarith only [prefixBound m km le_rfl, z]
  let l := max 0 (P / m - 1); let u := min 1 (P / m)
  have facts : 0≤l ∧ l≤u ∧ u≤1 ∧ l + u=P / m ∧ u - l=W := by
    have lo : 0≤P / m := div_nonneg total.1 mp.le
    have hi : P / m≤2 := (div_le_iff₀ mp).2 total.2
    have id : (2 * (m : ℝ) - P) / m=2 - P / m := by field_simp [mp.ne']
    have w : W=min (P / m) (2 - P / m) := by
      dsimp [W]; rcases le_total P (2 * (m : ℝ) - P) with left|right
      · rw [min_eq_left left,
          min_eq_left (by rw [← id]; exact div_le_div_of_nonneg_right left mp.le)]
      · rw [min_eq_right right,
          min_eq_right (by rw [← id]; exact div_le_div_of_nonneg_right right mp.le), id]
    rw [w]; dsimp [l, u]; simp only [min_def, max_def]; split_ifs <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let r := fun i : ℕ => if i<m then l else u
  have pre j (jm : j≤m) : bill r j=j * l := by
    dsimp [bill]
    calc _ = ∑ _i ∈ range j, l :=
           sum_congr rfl fun i hi => by simp [r, (mem_range.mp hi).trans_le jm]
         _ = _ := by simp
  have post j : bill r (m + j)=m * l + j * u := by
    induction j with
    | zero => simpa using pre m le_rfl
    | succ j ih =>
      rw [show m + (j + 1)=m + j + 1 by omega, inc, ih, Nat.cast_add_one]; simp [r]; ring
  have good : ok r := by
    refine ⟨?_, ?_, ?_⟩
    · intro i _; dsimp [r]; split_ifs
      · exact ⟨facts.1, facts.2.1.trans facts.2.2.1⟩
      · exact ⟨facts.1.trans facts.2.1, facts.2.2.1⟩
    · intro i _ j _ ij; dsimp [r]; split_ifs <;> first | rfl | exact facts.2.1 | omega
    · rw [two_mul, post]; have z := (eq_div_iff mp.ne').1 facts.2.2.2.1; linarith only [z]
  have attain k (km : k≤m) : gain r k=k * W := by
    dsimp [gain]
    rw [post, pre (m - k) (by omega), pre m le_rfl, Nat.cast_sub km,← facts.2.2.2.2]; ring
  refine ⟨bound,⟨r, good, attain⟩, ?_⟩; intro s ps sm f; constructor
  · intro works; have one : 1≤s := by omega
    have e := works r good 1 one; rw [attain 1 (one.trans sm), Nat.cast_one, one_mul, one_mul] at e
    exact e
  · intro fee v hv k ks
    exact (bound v hv k (ks.trans sm)).trans (mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg k))

end MathlibExt.GameTheory.SalesRebookingCommission
