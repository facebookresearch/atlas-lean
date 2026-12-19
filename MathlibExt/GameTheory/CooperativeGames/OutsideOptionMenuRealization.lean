/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Designing bargaining indifferences with fixed joint surpluses -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OutsideOptionMenuRealization
open Finset

/-- **Bargaining product above a common outside option.** An agreement pays real
amounts $u,v$ to the two parties. If either rejects, each has outside payoff $d$.
For individually acceptable agreements compare the products of the two gains over
rejection. Gross joint surplus is fixed separately for each agreement; its division
between the parties is the menu designer's choice.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares allocations
with rejection payoffs. The product criterion and menu design are specified here. -/
def product (u v d : ℝ) := (u - d) * (v - d)

/-- **The first and last surplus constraints decide whether a switch calendar can be met.**
Choose agreements zero through $n$ with strictly decreasing total surpluses $S_i$
at least $2D$, where $D$ is the largest common outside option. Specify an outside
payoff $t_i$ in $[0,D]$ at which each successive pair must tie. The $t_i$ need not be
ordered; the requirement is for adjacent agreements, not for any third alternative.
Put $B_j=\sum_{i<j}t_i(S_i-S_{i+1})$. Given initial gross product $P$, a division of
all surpluses keeping both parties at least $D$ exists with these ties exactly when
$D(S_0-D)≤P≤S_n^2/4+B_n$. The product at each date is forced to be $P-B_j$;
its unordered pair of payoffs is thus determined. At any real common outside option
the next agreement's product lead equals the surplus drop times the amount by which
the outside option exceeds its specified tie level.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns the value
of reaching agreement. The sharp feasibility interval for a menu is derived here. -/
theorem calendar (n : ℕ) (S t : ℕ → ℝ) (D : ℝ)
    (enough : ∀ j ≤ n, 2 * D ≤ S j) (drop : ∀ i < n, S (i + 1) < S i)
    (level : ∀ i < n, t i ∈ Set.Icc 0 D) :
    let B := fun j => ∑ i ∈ range j, t i * (S i - S (i + 1))
    let ok := fun (u v : ℕ → ℝ) P => u 0 * v 0=P ∧
      (∀ i≤n, D≤u i ∧ D≤v i ∧ u i + v i=S i) ∧
      ∀ i<n, product (u i) (v i) (t i)=product (u (i + 1)) (v (i + 1)) (t i)
    (∀ P, (∃ u v, ok u v P) ↔ D * (S 0 - D)≤P ∧ P≤(S n) ^ 2 / 4 + B n) ∧
      ∀ u v P, ok u v P → (∀ j≤n, u j * v j=P - B j) ∧ ∀ i<n,∀ d : ℝ,
        product (u (i + 1)) (v (i + 1)) d - product (u i) (v i) d=
          (S i - S (i + 1)) * (d - t i) := by
  classical
  intro B ok
  have inc i : B (i + 1)=B i + t i * (S i - S (i + 1)) := sum_range_succ ..
  have lead u v P (valid : ok u v P) i (hi : i<n) d :
      product (u (i + 1)) (v (i + 1)) d - product (u i) (v i) d=
          (S i - S (i + 1)) * (d - t i) := by
    have tie := valid.2.2 i hi; have s := (valid.2.1 i hi.le).2.2
    have z := (valid.2.1 (i + 1) (by omega)).2.2; dsimp [product] at *
    linear_combination -tie + (d - t i) * s - (d - t i) * z
  have forced u v P (h : ok u v P) j (jn : j≤n) : u j * v j=P - B j := by
    induction j with
    | zero => simpa [B] using h.1
    | succ i ih =>
      have e := lead u v P h i (by omega) 0; dsimp [product] at e
      rw [inc]; linarith only [e, ih (by omega)]
  have lower j (jn : j≤n) : D * (S j - D) + B j≤D * (S 0 - D) := by
    induction j with
    | zero => simp [B]
    | succ i ih =>
      rw [inc]; have g := mul_nonneg (sub_nonneg.mpr (level i (by omega)).2)
        (sub_nonneg.mpr (drop i (by omega)).le)
      nlinarith only [g, ih (by omega)]
  have upper i j (ij : i≤j) (jn : j≤n) : (S j) ^ 2 / 4 + B j≤(S i) ^ 2 / 4 + B i := by
    induction j, ij using Nat.le_induction with
    | base => rfl
    | succ j le ih =>
      rw [inc]; have high := (level j (by omega)).2
      have ls := enough j (by omega); have rs := enough (j + 1) jn
      have g := mul_nonneg (sub_nonneg.mpr (drop j (by omega)).le)
        (show 0≤S j + S (j + 1) - 4 * t j by linarith only [ls, rs, high])
      nlinarith only [g, ih (by omega)]
  refine ⟨?_, fun u v P h => ⟨forced u v P h, lead u v P h⟩⟩; intro P; constructor
  · rintro ⟨u, v, h⟩; obtain ⟨l, r, s⟩ := h.2.1 0 (Nat.zero_le _)
    have e := (h.2.1 n le_rfl).2.2; have f := forced u v P h n le_rfl
    constructor
    · rw [← h.1,← s]; nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
    · rw [← e]; nlinarith only [sq_nonneg (u n - v n), f]
  · rintro ⟨l, h⟩; let z := fun i => Real.sqrt ((S i) ^ 2 - 4 * (P - B i))
    let u := fun i => (S i - z i) / 2; let v := fun i => (S i + z i) / 2
    have facts i (hi : i≤n) : D≤u i ∧ D≤v i ∧ u i + v i=S i ∧ u i * v i=P - B i := by
      have big := upper i n hi le_rfl; have low := lower i hi
      have sq := Real.sq_sqrt (show 0≤(S i) ^ 2 - 4 * (P - B i) by linarith only [h, big])
      change (z i) ^ 2=_ at sq
      have nn : 0≤z i := Real.sqrt_nonneg _
      have max : z i≤S i - 2 * D := by
        by_contra no; have pos := lt_of_not_ge no
        have strict := mul_pos (sub_pos.mpr pos)
          (show 0<z i + (S i - 2 * D) by linarith only [pos, enough i hi])
        nlinarith only [strict, low, l, sq]
      dsimp only [u, v]
      refine ⟨by linarith only [max], by linarith only [nn, enough i hi], by ring, ?_⟩
      nlinarith only [sq]
    refine ⟨u, v, by simpa [B] using (facts 0 (Nat.zero_le _)).2.2.2,
      fun i hi => ⟨(facts i hi).1, (facts i hi).2.1, (facts i hi).2.2.1⟩, ?_⟩
    intro i hi; have a := facts i hi.le; have b := facts (i + 1) (by omega)
    dsimp [product]
    linear_combination a.2.2.2 - b.2.2.2 - (t i) * a.2.2.1 + (t i) * b.2.2.1 + inc i

end MathlibExt.GameTheory.OutsideOptionMenuRealization
