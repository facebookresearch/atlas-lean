/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Observing marginal contributions from two-member projects -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairDividendOrderReconstruction
open Finset

/-- **Marginal-credit totals from weighted pair projects.** In a given arrival
order the partners on each project are named $u$ (earlier) and $v$ (later). A
project pays its positive dividend $w$ when both have arrived, so giving the whole
amount to the later arrival corresponds to $p=0$. A competing schedule may divert
a fraction $p$ of that dividend to the earlier arrival. Each agent's aggregate
includes all incident projects, allowing repeated pairs and equal dividends.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, contrasts separate
and joint worths. The two-member projects and marginal-credit observations are defined here. -/
def credit {I E : Type*} [DecidableEq I] [Fintype E] (u v : E → I) (w p : E → ℝ) (i : I) :=
  ∑ e, ((if i=u e then p e else 0) + (if i=v e then 1 - p e else 0)) * w e

/-- **Marginal credits reveal each productive pair's precedence even with equal weights.**
Take arbitrary agents and finitely many projects and a positive weight for each project. A supplied
integer rank places $u$ strictly before $v$ on every project. Even fractional
reallocations toward earlier partners cannot preserve all observed totals unless
nothing moves. More sharply, if every coalition's aggregate gain is at most $B$,
the amount diverted on any one project is at most $B$. Among changes reversing at
least one entire project the least possible such bound equals the smallest positive
dividend, attained by reversing just a lightest project. The last assertion uses a
designated lightest project; unrelated pairs need not have distinct weights.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, considers coalition
worths. The reconstruction and sharp separation conclusions are proved here. -/
theorem reconstruct {I E : Type*} [Fintype E] [DecidableEq I]
    (u v : E → I) (w : E → ℝ) (pos : ∀ e, 0 < w e) (rank : I → ℕ)
    (later : ∀ e, rank (u e) < rank (v e)) (j : E) (light : ∀ e, w j ≤ w e) :
    let A := credit u v w; let zero := fun _ : E => (0 : ℝ)
    let law := fun p : E → ℝ => ∀ e, p e ∈ Set.Icc 0 1
    let bounded := fun p B => ∀ T : Finset I, (∑ i ∈ T, (A p i - A zero i))≤B
    (∀ p, law p → (A p=A zero ↔ p=zero)) ∧ (∀ p B, law p → bounded p B → ∀ e, w e * p e≤B) ∧
      IsLeast {B | ∃ p, law p ∧ bounded p B ∧ ∃ e, p e=1} (w j) := by
  classical
  intro A zero law bounded
  let jump := fun (T : Finset I) e => (if u e ∈ T then (1 : ℝ) else 0) - (if v e ∈ T then 1 else 0)
  have expand (T : Finset I) (p : E → ℝ) : (∑ i ∈ T, (A p i - A zero i))=
      ∑ e, p e * w e * jump T e := by
    dsimp [A, credit, zero]; simp_rw [← sum_sub_distrib]; rw [sum_comm]
    apply sum_congr rfl; intro e _
    have one i : ((if i=u e then p e else 0) + (if i=v e then 1 - p e else 0)) * w e-
        ((if i=u e then (0 : ℝ) else 0) + (if i=v e then 1 - 0 else 0)) * w e=
        (if i=u e then p e * w e else 0) - (if i=v e then p e * w e else 0) := by split_ifs <;> ring
    simp_rw [one]; rw [sum_sub_distrib]; dsimp [jump]; simp; split_ifs <;> ring
  have bound p B (legal : law p) (limit : bounded p B) e : w e * p e≤B := by
    let T := (univ.image u ∪ univ.image v).filter fun i => rank i≤rank (u e)
    have memU f : u f ∈ T ↔ rank (u f)≤rank (u e) := by simp [T]
    have memV f : v f ∈ T ↔ rank (v f)≤rank (u e) := by simp [T]
    have jn f : 0≤jump T f := by
      dsimp [jump]; split_ifs with l r r <;> norm_num
      exact False.elim (l ((memU _).2 ((later f).le.trans ((memV _).1 r))))
    have plus : jump T e=1 := by simp [jump, memU, memV, not_le.mpr (later e)]
    have lower := single_le_sum (f := fun f => p f * w f * jump T f)
      (fun f _ => mul_nonneg (mul_nonneg (legal f).1 (pos f).le) (jn f)) (mem_univ e)
    have total := limit T; rw [expand] at total; rw [plus, mul_one, mul_comm (p e)] at lower
    exact lower.trans total
  refine ⟨?_, bound, ?_, ?_⟩
  · intro p legal; constructor
    · intro eq; have lim : bounded p 0 := by intro T; rw [eq]; simp
      funext e; have h := bound p 0 legal lim e
      change p e=0; by_contra ne
      exact (mul_pos (pos e) (lt_of_le_of_ne (legal e).1 (Ne.symm ne))).not_ge h
    · rintro rfl; rfl
  · let p := fun e : E => if j=e then (1 : ℝ) else 0
    refine ⟨p, ?_, ?_, j, by simp [p]⟩
    · intro e; dsimp [p]; split_ifs <;> constructor <;> norm_num
    · intro T; rw [expand]; dsimp [p]; simp only [ite_mul, zero_mul, one_mul]; rw [sum_ite_eq]
      simp only [mem_univ,↓reduceIte]; dsimp [jump]; split_ifs <;> nlinarith only [pos j]
  · rintro B ⟨p, legal, ok, e, flip⟩; have h := bound _ _ legal ok e
    rw [flip, mul_one] at h; exact (light e).trans h

end MathlibExt.GameTheory.PairDividendOrderReconstruction
