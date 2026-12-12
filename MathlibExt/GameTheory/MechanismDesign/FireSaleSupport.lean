/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Liquidity support against distressed price fixed points -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FireSaleSupport
open Finset

/-- **Price loss after forced sales.** Each position starts liquidating at price loss
$l_i$ and finishes at $h_i≥l_i$. Its contribution to further price loss rises with
slope $w_i≥0$ while it is selling and is flat outside that interval. Unadjusted pressure
adds those contributions to an initial shock $b$. A support amount $s$ reduces pressure
before clipping the loss below at zero. Clearing means the resulting loss equals the
loss used to calculate sales.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, concerns assets
and claims. The liquidation response and its price pressure are defined here. -/
def pressure {I : Type*} [Fintype I] (l h w : I → ℝ) (b x : ℝ) :=
  b+∑ i, w i * min (h i - l i) (max 0 (x - l i))

/-- **An exact support cutoff for every distressed equilibrium.** Fix a positive distress
boundary $L$ and $X≥L$ large enough to cover shock plus saturated sale pressure. All
nonnegative clearing losses are at most $X$. Include $L,X$ and every start or finish of
liquidation lying in $[L,X]$ in a finite price-loss grid. The greatest pressure minus
loss on that grid is $T$. For any nonnegative support $s$, a clearing loss of at least
$L$ exists exactly when $s≤T$. Equality can therefore sustain distress, even if the only
maximizing grid point is $L$. If $T<0$ no intervention is needed. This rules out all
distressed fixed points, without assuming a particular adjustment path or a unique price.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, describes an estate
and its obligations. The support cutoff for price-mediated sales is proved here. -/
theorem threshold {I : Type*} [Fintype I] (l h w : I → ℝ) (ord : ∀ i, l i ≤ h i)
    (impact : ∀ i, 0 ≤ w i) (b L X : ℝ) (distress : 0 < L) (endL : L ≤ X)
    (capacity : b + (∑ i, w i * (h i - l i)) ≤ X) :
    let F := pressure l h w b; let g := fun x => F x - x
    let corners := (univ.image l ∪ univ.image h).filter (fun x => L ≤ x ∧ x ≤ X)
    let B := insert L (insert X corners); let T := B.sup' (insert_nonempty ..) g
    IsGreatest (g '' Set.Icc L X) T ∧ ∀ s ≥ 0,
      (∀ x, x=max 0 (F x - s) → x ≤ X) ∧ ((∃ x, L ≤ x ∧ x=max 0 (F x - s)) ↔ s ≤ T) := by
  classical
  intro F g corners B T
  have bl : L ∈ B := mem_insert_self ..; have bx : X ∈ B := mem_insert_of_mem (mem_insert_self ..)
  have legal j (hj : j ∈ B) : j ∈ Set.Icc L X := by
    dsimp [B, corners] at hj; simp at hj; grind
  have up j (hj : j ∈ B) : g j ≤ T := le_sup' g hj
  obtain ⟨j, mem, mx⟩ := exists_mem_eq_sup' (s := B) (insert_nonempty ..) g; change T=g j at mx
  have edge z (hz : z ∈ Set.Icc L X) : g z ≤ T := by
    let A := B.filter fun k => k ≤ z; let C := B.filter fun k => z ≤ k
    have an : A.Nonempty := ⟨L, mem_filter.mpr ⟨bl, hz.1⟩⟩
    have cn : C.Nonempty := ⟨X, mem_filter.mpr ⟨bx, hz.2⟩⟩
    let u := A.max' an; let v := C.min' cn
    obtain ⟨ub, uz⟩ := mem_filter.mp (max'_mem A an)
    obtain ⟨vb, zv⟩ := mem_filter.mp (min'_mem C cn)
    change u ∈ B at ub; change v ∈ B at vb; change u ≤ z at uz; change z ≤ v at zv
    have clear k (grid : k ∈ B) : k ≤ u ∨ v ≤ k := by
      rcases le_total k z with p|p
      · exact Or.inl (le_max' A k (mem_filter.mpr ⟨grid, p⟩))
      · exact Or.inr (min'_le C k (mem_filter.mpr ⟨grid, p⟩))
    have outside k (m : k ∈ univ.image l ∪ univ.image h) : k ≤ u ∨ v ≤ k := by
      by_cases a : L ≤ k ∧ k ≤ X
      · exact clear k (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨m, a⟩)))
      · have ul := (legal u ub).1; have vx := (legal v vb).2; grind
    rcases eq_or_lt_of_le (uz.trans zv) with same|lt
    · have eq : z=u := by linarith
      rw [eq]; exact up _ ub
    let t := (z - u) / (v - u); have span := sub_pos.mpr lt
    have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr uz) span.le
    have t1 : t ≤ 1 := (div_le_one span).2 (by linarith only [zv])
    have mix : (1 - t) * u + t * v=z := by linarith only [div_mul_cancel₀ (z - u) span.ne']
    let f := fun i x => min (h i - l i) (max 0 (x - l i))
    have aff i : (1 - t) * f i u + t * f i v=f i z := by
      have li := outside (l i) (mem_union_left _ (mem_image_of_mem l (mem_univ i)))
      have hi := outside (h i) (mem_union_right _ (mem_image_of_mem h (mem_univ i)))
      have base := ord i; dsimp [f]; rcases li with l0|l0 <;> rcases hi with h0|h0
      all_goals repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)] |
          rw [min_eq_left (by linarith)] | rw [min_eq_right (by linarith)]
      all_goals linarith only [mix]
    have whole : (1 - t) * g u + t * g v=g z := by
      let C := fun x => ∑ i, w i * f i x
      have sum : (1 - t) * C u + t * C v=C z := by
        dsimp [C]; rw [mul_sum, mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro i _
        linear_combination w i * aff i
      change (1 - t) * (b + C u - u) + t * (b + C v - v)=b + C z - z; linear_combination sum - mix
    nlinarith only [whole, mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr (up u ub)),
      mul_nonneg t0 (sub_nonneg.mpr (up v vb))]
  have bounded x : F x ≤ X := le_trans (add_le_add_right (sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (min_le_left ..) (impact i))) b) capacity
  refine ⟨⟨⟨j, legal j mem, mx.symm⟩, by rintro _ ⟨z, hz, rfl⟩; exact edge z hz⟩, ?_⟩; intro s ns
  have limit x (eq : x=max 0 (F x - s)) : x ≤ X := by rw [eq]; apply max_le <;> linarith [bounded x]
  refine ⟨limit,⟨?_, ?_⟩⟩
  · rintro ⟨x, lx, eq⟩; have z : x=F x - s := by rcases max_cases 0 (F x - s) with a|a <;> grind
    have le := edge x ⟨lx, limit x eq⟩; dsimp [g] at le; linarith only [z, le]
  · intro ts; have con : Continuous (fun x => -g x) := by dsimp [g, F, pressure]; fun_prop
    have jx := (legal j mem).2; have yl := (legal j mem).1
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc jx con.continuousOn
      (show -s ∈ Set.Icc (-g j) (-g X) by dsimp [g] at mx ⊢; constructor <;> linarith [bounded X])
    change -(F x - x)= -s at e; refine ⟨x, yl.trans hx.1, ?_⟩
    rw [max_eq_right (by linarith [yl.trans hx.1] : 0 ≤ F x - s)]; linarith

end MathlibExt.GameTheory.FireSaleSupport
