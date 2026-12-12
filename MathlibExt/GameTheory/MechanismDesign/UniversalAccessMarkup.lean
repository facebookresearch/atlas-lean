/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # A two-part usage tariff when every customer must be able to join -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UniversalAccessMarkup
open Finset

/-- **Net usage utility under a uniform subscription.** A customer with marginal value
$v-bq$ for the $q$th unit pays access fee $F$ and unit price $p$. Utility from subscribing
and buying $q≥0$ units is $(v-p)q-bq^2/2-F$. Abstention pays zero. At indifference the
customer is willing to subscribe even if optimal use is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, describes aggregate
value. The common access and metered-usage charges are defined here. -/
def utility (v b p F q : ℝ) := (v - p) * q - b * q ^ 2 / 2 - F

/-- **The gap between average and lowest willingness determines the usage markup.** A
finite nonempty population has public intercepts $v_i$ and common slope $b>0$. The
constant unit cost is $c≥0$ and the smallest intercept is $m≥c$. Restrict usage prices
to $[c,m]$ and fees to be nonnegative. Among tariffs retaining everyone the unique best
price is $P=\min(m,c+\bar v-m)$ and the fee is $(m-P)^2/(2b)$. The least-willing buyer
sets the participation limit, not the average buyer. The optimal fee vanishes exactly
when dispersion $\bar v-m$ reaches $m-c$. Below this threshold the markup equals the
entire dispersion. The loss in true surplus per customer from usage price $p$ is
$(p-c)^2/(2b)$ throughout the admissible range.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, measures surplus.
The universal-participation optimum and zero-fee threshold are proved here. -/
theorem tariff {I : Type*} [Fintype I] (v : I → ℝ) (j : I) (low : ∀ i, v j ≤ v i)
    (b c : ℝ) (slope : 0 < b) (cost : 0 ≤ c) (viable : c ≤ v j) :
    let n := (Fintype.card I : ℝ); let m := v j; let mean := (∑ i, v i) / n
    let q := fun p i => (v i - p) / b; let fee := fun p : ℝ => (m - p) ^ 2 / (2 * b)
    let P := min m (c + mean - m); let profit := fun p F => n * F+∑ i, (p - c) * q p i
    let ok := fun p F : ℝ => p ∈ Set.Icc c m ∧ 0 ≤ F ∧ ∀ i, 0 ≤ utility (v i) b p F (q p i)
    0 ≤ P ∧ ok P (fee P) ∧ (fee P=0 ↔ m - c ≤ mean - m) ∧
      (∀ p ∈ Set.Icc c m,∀ (i : I) (x : ℝ), (utility (v i) b p 0 (q p i) - utility (v i) b p 0 x=
        b * (x - q p i) ^ 2 / 2) ∧
        utility (v i) b c 0 (q c i) - utility (v i) b c 0 (q p i)=(p - c) ^ 2 / (2 * b)) ∧
      ∀ p F, ok p F → profit p F ≤ profit P (fee P) ∧
        (profit p F=profit P (fee P) ↔ p=P ∧ F=fee P) := by
  classical
  intro n m mean q fee P profit ok
  let _ : Nonempty I := ⟨j⟩
  have nn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have den : 0 < 2 * b := by linarith
  have sum : mean * n=∑ i, v i := div_mul_cancel₀ _ nn.ne'
  have bound := sum_le_sum (fun i (_ : i ∈ univ) => low i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at bound
  have avg : m ≤ mean := (mul_le_mul_iff_left₀ nn).1 (by
    change m * n ≤ mean * n; change n * m ≤ _ at bound; linarith only [bound, sum])
  have pp : P ∈ Set.Icc c m := ⟨le_min viable (by linarith), min_le_left ..⟩
  have suit i p F : utility (v i) b p F (q p i)=(v i - p) ^ 2 / (2 * b) - F := by
    dsimp [q, utility]; field_simp [slope.ne']; ring
  have feasible p F : ok p F ↔ p ∈ Set.Icc c m ∧ F ∈ Set.Icc 0 (fee p) := by
    constructor
    · rintro ⟨hp, hF, all⟩; have z := all j; rw [suit] at z
      exact ⟨hp, hF, by dsimp [fee, m]; linarith⟩
    · rintro ⟨hp, nf, limit⟩; refine ⟨hp, nf, ?_⟩; intro i; rw [suit]; dsimp [fee] at limit
      have l : m - p ≤ v i - p := sub_le_sub_right (low i) _
      have sq := sq_le_sq₀ (sub_nonneg.mpr hp.2) (by linarith [hp.2, low i] : 0 ≤ v i - p) |>.2 l
      linarith only [limit, div_le_div_of_nonneg_right sq den.le]
  have boundP : ok P (fee P) := (feasible _ _).2 ⟨pp, div_nonneg (sq_nonneg _) den.le, le_rfl⟩
  let t := c + mean - m
  have agg p : profit p (fee p)=n / (2 * b) * ((m - p) ^ 2 + 2 * (p - c) * (mean - p)) := by
    dsimp [profit, q, fee]
    rw [← mul_sum,← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,← sum]
    dsimp [n]; field_simp [slope.ne']
  have gap p :
      profit P (fee P) - profit p (fee p)=n / (2 * b) * ((p - P) ^ 2 + 2 * (t - P) * (P - p)) := by
    rw [agg, agg]; dsimp [t]; ring
  have proj p (hp : p ∈ Set.Icc c m) : 0 ≤ (t - P) * (P - p) := by
    rcases le_total m t with l|l
    · change 0 ≤ (t - min m t) * (min m t - p); rw [min_eq_left l]
      exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hp.2)
    · change 0 ≤ (t - min m t) * (min m t - p); rw [min_eq_right l]; simp
  refine ⟨cost.trans pp.1, boundP, ?_, ?_, ?_⟩
  · dsimp [fee]; rw [div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]; dsimp [P]; grind
  · intro p _ i x; dsimp [q, utility]; constructor <;> field_simp [slope.ne'] <;> ring
  · intro p F valid; obtain ⟨hp, _, hF⟩ := (feasible p F).1 valid
    have z : profit p (fee p) - profit p F=n * (fee p - F) := by dsimp [profit]; ring
    have a := div_pos nn den; have g := gap p; have pr := proj p hp
    have total : profit p F ≤ profit P (fee P) := by
      nlinarith only [z, g, mul_nonneg nn.le (sub_nonneg.mpr hF),
        mul_nonneg a.le (sq_nonneg (p - P)),
        mul_nonneg a.le pr]
    refine ⟨total,⟨?_, ?_⟩⟩
    · intro eq; have same : p=P := by
        by_contra ne; nlinarith only [z, g, eq, mul_nonneg nn.le (sub_nonneg.mpr hF),
          mul_pos a (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)), mul_nonneg a.le pr]
      rw [same] at z eq; have none : n * (fee P - F)=0 := by linarith only [eq, z]
      exact ⟨same, (sub_eq_zero.mp ((mul_eq_zero.mp none).resolve_left nn.ne')).symm⟩
    · rintro ⟨rfl, rfl⟩; rfl

end MathlibExt.GameTheory.UniversalAccessMarkup
