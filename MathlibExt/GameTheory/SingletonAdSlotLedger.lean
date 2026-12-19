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

/-! # Singleton revenue records for three advertisers in two slots -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SingletonAdSlotLedger
open Finset

/-- **Readouts from a joint morning/evening schedule.** Write $z,w$ for all-evening and
all-morning frequencies, $u_i$ for a lone morning advertiser and $v_i$ for a lone evening
advertiser. These eight cells have total one in a schedule. The readouts are each firm's
morning frequency, its mean receipt under positive singleton prices $A,B$ for morning
and evening, and the overall frequency of days when all three chose the same slot.
Independence and optimality of the individual choices are not assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.8, p. 95, gives the two-slot
singleton payoffs and asks for an equilibrium. The observation ledger is defined here. -/
def obs (A B z w : ℝ) (u v : Fin 3 → ℝ) :=
  ((fun i => w + u i + (∑ j, v j) - v i), (fun i => A * u i + B * v i), z + w)

/-- **Unequal singleton prices recover all eight cell frequencies.** Let $A,B>0$ be
unequal. For readings $m_i$ (morning rates), $r_i$ (receipts) and $c$ (all-same rate),
let $S=(\sum r_i-B(1-c))/(A-B)$ and $T=1-c-S$ be the two singleton totals. The
all-morning cell is $W=(\sum m_i-S-2T)/3$ and the all-evening cell is $c-W$. Set
$D=W+T$. The two lone-advertiser cells of firm $i$ are $(r_i+B(m_i-D))/(A+B)$ in
the morning and $(r_i-A(m_i-D))/(A+B)$ in the evening. The readings come from an
actual schedule exactly when all eight recovered entries are nonnegative, including
boundary schedules with absent cells. No equal-price claim is made.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.8, p. 95, specifies receipts for
a lone advertiser. The unequal-price inversion and realizability are proved here. -/
theorem identify (A B c : ℝ) (m r : Fin 3 → ℝ) (ap : 0 < A) (bp : 0 < B) (unequal : A ≠ B) :
    let S := ((∑ i, r i) - B * (1 - c)) / (A - B); let T := 1 - c - S
    let W := ((∑ i, m i) - S - 2 * T) / 3; let Z := c - W; let D := W + T
    let U := fun i => (r i + B * (m i - D)) / (A + B)
    let V := fun i => (r i - A * (m i - D)) / (A + B)
    let ok := 0 ≤ Z ∧ 0 ≤ W ∧ ∀ i, 0 ≤ U i ∧ 0 ≤ V i
    let fit := fun z w u v => (0 ≤ z ∧ 0 ≤ w ∧ ∀ i, 0 ≤ u i ∧ 0 ≤ v i) ∧
      z + w + (∑ i, u i) + (∑ i, v i)=1 ∧ obs A B z w u v=(m, r, c)
    ((∃ z w u v, fit z w u v) ↔ ok) ∧
      ∀ z w u v, fit z w u v ↔ ok ∧ z=Z ∧ w=W ∧ u=U ∧ v=V := by
  intro S T W Z D U V ok fit
  have den := (add_pos ap bp).ne'; have ab := sub_ne_zero.mpr unequal
  have sr : (∑ i, r i)=A * S + B * T := by
    have e : S * (A - B)=(∑ i, r i) - B * (1 - c) := div_mul_cancel₀ _ ab
    dsimp [T]; linarith only [e]
  have sm : (∑ i, m i)=3 * W + S + 2 * T := by dsimp only [W]; ring
  have eu i : U i * (A + B)=r i + B * (m i - D) := div_mul_cancel₀ _ den
  have ev i : V i * (A + B)=r i - A * (m i - D) := div_mul_cancel₀ _ den
  have sumU : (∑ i, U i)=S := by
    apply mul_right_cancel₀ den; rw [sum_mul]; simp_rw [eu, mul_sub];
    rw [sum_add_distrib, sum_sub_distrib,← mul_sum]; simp only [sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; dsimp only [D];
    linear_combination sr + B * sm
  have sumV : (∑ i, V i)=T := by
    apply mul_right_cancel₀ den; rw [sum_mul]; simp_rw [ev, mul_sub];
    rw [sum_sub_distrib, sum_sub_distrib,← mul_sum]; simp only [sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; dsimp only [D];
    linear_combination sr - A * sm
  have real (good : ok) : fit Z W U V := by
    refine ⟨good, ?_, ?_⟩
    · rw [sumU, sumV]; dsimp only [Z, T]; ring
    · dsimp [obs]; refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
      · change W + U i + (∑ j, V j) - V i=m i; rw [sumV]; apply mul_right_cancel₀ den
        have l := eu i; have v := ev i; dsimp only [D] at l v; linear_combination l - v
      · change A * U i + B * V i=r i; apply mul_right_cancel₀ den
        linear_combination A * (eu i) + B * (ev i)
      · dsimp only [Z]; ring
  have unique z w u v (f : fit z w u v) : z=Z ∧ w=W ∧ u=U ∧ v=V := by
    obtain ⟨_, unit, read⟩ := f; change (_, _, _)=(_, _, _) at read
    have rm (i : Fin 3) : w + u i + (∑ j, v j) - v i=m i := congrFun (congrArg Prod.fst read) i
    have rr (i : Fin 3) : A * u i + B * v i=r i := congrFun (congrArg (fun e => e.2.1) read) i
    have rc := congrArg (fun e => e.2.2) read
    change z + w=c at rc
    have re : A * (∑ i, u i) + B * (∑ i, v i)=∑ i, r i := by
      rw [mul_sum, mul_sum,← sum_add_distrib]; exact sum_congr rfl (fun i _ => rr i)
    have me : 3 * w + (∑ i, u i) + 2 * (∑ i, v i)=∑ i, m i := by
      calc _ = ∑ i, (w + u i + (∑ j, v j) - v i) := by
             simp [sum_sub_distrib, sum_add_distrib]; ring
           _ = _ := sum_congr rfl (fun i _ => rm i)
    have su : (∑ i, u i)=S := by
      apply mul_right_cancel₀ ab; dsimp only [T] at sr
      linear_combination re + sr - B * unit + B * rc
    have sv : (∑ i, v i)=T := by dsimp only [T]; linarith only [su, rc, unit]
    have we : w=W := by linarith only [sm, me, su, sv]
    refine ⟨by dsimp only [Z]; linarith only [rc, we], we, ?_, ?_⟩
    · funext i; apply mul_right_cancel₀ den; have mi := rm i; rw [sv, we] at mi
      have h := eu i; dsimp only [D] at h; linear_combination rr i + B * mi - h
    · funext i; apply mul_right_cancel₀ den; have mi := rm i; rw [sv, we] at mi
      have h := ev i; dsimp only [D] at h; linear_combination rr i - A * mi - h
  have valid z w u v (f : fit z w u v) : ok := by
    obtain ⟨ez, ew, eu, ev⟩ := unique z w u v f
    dsimp only [ok]; rw [← ez,← ew,← eu,← ev]; exact f.1
  refine ⟨⟨fun ⟨z, w, u, v, f⟩ => valid z w u v f, fun h => ⟨Z, W, U, V, real h⟩⟩, ?_⟩
  intro z w u v; exact ⟨fun h => ⟨valid _ _ _ _ h, unique _ _ _ _ h⟩,
    fun ⟨h, ez, ew, eu, ev⟩ => by rw [ez, ew, eu, ev]; exact real h⟩

end MathlibExt.GameTheory.SingletonAdSlotLedger
