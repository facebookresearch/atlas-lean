/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CyclicImplementability
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.CyclicImplementability

open MathlibExt.GameTheory.MechanismDesign
open SocialChoiceMonotonicity Taxation
open scoped BigOperators

private theorem unit_update {T : Type*} (v : Unit → T) (r : T) :
    Function.update v () r = fun _ ↦ r := by
  funext i
  cases i
  exact Function.update_self ..

-- Every real-valued report on two outcomes is admissible. The buyer can get the
-- second outcome at price 1 (strictly above the first outcome's price).
private def unrestricted (_ : Unit) : Set (Bool → ℝ) := Set.univ

private noncomputable def offered (b : ∀ i, unrestricted i) : Bool :=
  if (b ()).val false + 1 ≤ (b ()).val true then true else false

private def price (a : Bool) : ℝ := if a then 1 else 0

private theorem priced_offer_dsic :
    IsDominantStrategyIncentiveCompatible (quasilinearUtility (fun _ r ↦ r.val))
      (fun b ↦ (offered b, fun _ ↦ price (offered b))) := by
  intro i b r
  cases i
  change (b ()).val (offered (Function.update b () r)) -
      price (offered (Function.update b () r)) ≤ (b ()).val (offered b) - price (offered b)
  by_cases h : (b ()).val false + 1 ≤ (b ()).val true <;>
    cases offered (Function.update b () r) <;> simp [offered, h, price] <;> linarith only [h]

private theorem offered_cyclic : IsCyclicallyMonotone offered :=
  isCyclicallyMonotone_of_dsic priced_offer_dsic

example : ∃ p, HasTaxationMenus (fun _ r ↦ r.val) offered p :=
  isCyclicallyMonotone_iff_exists_taxationMenus.mp offered_cyclic

-- A report values its chosen outcome at 2, the preceding outcome at 3, and the next at 0.
private def values (t : Fin 3) : Fin 3 → ℝ :=
  (![![2, 0, 3], ![3, 2, 0], ![0, 3, 2]] : Fin 3 → Fin 3 → ℝ) t

private def threeReports (_ : Unit) : Set (Fin 3 → ℝ) := Set.range values

private def report (t : Fin 3) : threeReports () := ⟨values t, ⟨t, rfl⟩⟩

private noncomputable def select (v : ∀ i, threeReports i) : Fin 3 :=
  if (v ()).val 0 = 2 then 0 else if (v ()).val 1 = 2 then 1 else 2

private theorem select_report (t : Fin 3) : select (fun _ ↦ report t) = t := by
  fin_cases t <;> norm_num [select, report, values, Matrix.cons_val_zero, Matrix.cons_val_one]

-- In fact every off-diagonal two-cycle has cost +1, not just a nonnegative cost.
private theorem pair_cost (a b : Fin 3) (hne : a ≠ b) :
    values a a - values a b + (values b b - values b a) = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [values] <;> norm_num

private theorem select_weak : IsWeaklyMonotone select := by
  intro i v r
  cases i
  obtain ⟨a, ha⟩ := (v ()).property
  obtain ⟨b, hb⟩ := r.property
  have hv : v = fun _ ↦ report a := by
    funext i
    cases i
    exact Subtype.ext ha.symm
  have hr : r = report b := Subtype.ext hb.symm
  subst v r
  rw [unit_update, select_report, select_report]
  change values a b - values a a ≤ values b b - values b a
  by_cases hab : a = b
  · simp [hab]
  · linarith only [pair_cost a b hab]

private theorem select_not_cyclic : ¬ IsCyclicallyMonotone select := by
  intro h
  let c : Fin 4 → threeReports () := fun j ↦ report (![0, 1, 2, 0] j)
  have hc := h () (fun _ ↦ report 0) 3 c (by rfl)
  simp only [c, unit_update, select_report, Fin.sum_univ_three] at hc
  change 0 ≤ (values 1 1 - values 1 0) + (values 2 2 - values 2 1) +
    (values 0 0 - values 0 2) at hc
  norm_num [values] at hc

private noncomputable def threeEquiv : Fin 3 ≃ threeReports () :=
  Equiv.ofBijective report ⟨fun a b h ↦ by
    have he := congrArg (fun r ↦ select (fun _ ↦ r)) h
    simpa only [select_report] using he,
    fun r ↦ by
      obtain ⟨t, ht⟩ := r.property
      exact ⟨t, Subtype.ext ht⟩⟩

private noncomputable instance (i : Unit) : Fintype (threeReports i) :=
  Fintype.ofEquiv (Fin 3) threeEquiv

private theorem card_threeReports : Fintype.card (threeReports ()) = 3 :=
  (Fintype.card_congr threeEquiv).symm.trans (Fintype.card_fin 3)

-- The finite test really needs length three here: all cycles of length at most two pass.
private theorem select_short_cycles (v : ∀ i, threeReports i) {n : ℕ} (hn : n ≤ 2)
    (c : Fin (n + 1) → threeReports ()) (hc : c (Fin.last n) = c 0) :
    0 ≤ ∑ j : Fin n, ((c j.succ).val (select (Function.update v () (c j.succ))) -
      (c j.succ).val (select (Function.update v () (c j.castSucc)))) := by
  interval_cases n
  · simp
  · rw [Fin.sum_univ_one]
    change c 1 = c 0 at hc
    change 0 ≤ (c 1).val (select (Function.update v () (c 1))) -
      (c 1).val (select (Function.update v () (c 0)))
    rw [hc, sub_self]
  · rw [Fin.sum_univ_two]
    change c 2 = c 0 at hc
    change 0 ≤ ((c 1).val (select (Function.update v () (c 1))) -
      (c 1).val (select (Function.update v () (c 0)))) +
      ((c 2).val (select (Function.update v () (c 2))) -
        (c 2).val (select (Function.update v () (c 1))))
    rw [hc, unit_update v (c 0), unit_update v (c 1)]
    have hw := select_weak () (fun _ ↦ c 0) (c 1)
    rw [unit_update] at hw
    linarith only [hw]

-- The bounded finite test locates the failure: some cycle of exactly three steps, the number
-- of reports, has negative cost.
example : ∃ (v : ∀ i, threeReports i) (c : Fin 4 → threeReports ()), c (Fin.last 3) = c 0 ∧
    ∑ j : Fin 3, ((c j.succ).val (select (Function.update v () (c j.succ))) -
      (c j.succ).val (select (Function.update v () (c j.castSucc)))) < 0 := by
  have h := mt (isCyclicallyMonotone_iff_bounded_cycles (f := select)).mpr select_not_cyclic
  push Not at h
  obtain ⟨i, v, n, hn, c, hc, hneg⟩ := h
  cases i
  rw [card_threeReports] at hn
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · exact absurd (select_short_cycles v (by omega) c hc) (not_le.mpr hneg)
  · obtain rfl : n = 3 := by omega
    exact ⟨v, c, hc, hneg⟩

example : IsWeaklyMonotone select ∧ ¬ IsCyclicallyMonotone select :=
  ⟨select_weak, select_not_cyclic⟩

example : ¬ ∃ p : (∀ i, threeReports i) → Unit → ℝ,
    IsDominantStrategyIncentiveCompatible (quasilinearUtility (fun _ r ↦ r.val))
      (fun b ↦ (select b, p b)) :=
  fun hp ↦ select_not_cyclic (isCyclicallyMonotone_iff_exists_dsic.mpr hp)

-- ABHM §2 uses finite alternatives, their probability simplex, and raw valuations.
private def lotteryValue {B : Type*} [Fintype B] (v : B → ℝ) (z : Convexity.StdSimplex ℝ B) : ℝ :=
  ∑ a, v a * z.weights a

private theorem lotteryValue_injective {B : Type*} [Fintype B] :
    Function.Injective (lotteryValue (B := B)) := by
  classical
  intro x y h
  funext a
  let z : Convexity.StdSimplex ℝ B := Convexity.StdSimplex.single a
  simpa [lotteryValue, z, Convexity.StdSimplex.single, Finsupp.single_apply, mul_ite] using
    congrFun h z

private theorem closed_sum {T O : Type*} (eval : T → O → ℝ) (f : T → O)
    {n : ℕ} (c : Fin (n + 1) → T) (hc : c (Fin.last n) = c 0) :
    (∑ j : Fin n, (eval (c j.succ) (f (c j.succ)) - eval (c j.succ) (f (c j.castSucc)))) =
      ∑ j : Fin n,
        (eval (c j.castSucc) (f (c j.castSucc)) - eval (c j.succ) (f (c j.castSucc))) := by
  let q (j : Fin (n + 1)) := eval (c j) (f (c j))
  have he : q (Fin.last n) = q 0 := congrArg (fun x ↦ eval x (f x)) hc
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  change (∑ j : Fin n, q j.succ) - _ = (∑ j : Fin n, q j.castSucc) - _
  linarith only [Fin.sum_univ_succ q, Fin.sum_univ_castSucc q, he]

/-- ABHM §2, Theorem 1 in the paper's probability-vector and raw-valuation notation.
The extra zero- and one-edge cycles have cost zero. -/
private theorem lotteryRochet {B : Type*} [Fintype B] (D : Set (B → ℝ))
    (f : D → Convexity.StdSimplex ℝ B) :
    (∀ (n : ℕ) (c : Fin (n + 1) → D), c (Fin.last n) = c 0 →
      0 ≤ ∑ j : Fin n, (lotteryValue (c j.castSucc).val (f (c j.castSucc)) -
        lotteryValue (c j.succ).val (f (c j.castSucc)))) ↔
    ∃ p : D → ℝ, ∀ v r : D,
      lotteryValue v.val (f r) - p r ≤ lotteryValue v.val (f v) - p v := by
  let enc (v : D) := lotteryValue v.val
  let e : D ≃ Set.range enc := Equiv.ofInjective enc
    (lotteryValue_injective.comp Subtype.val_injective)
  let d (_ : Unit) := Set.range enc
  let F (b : ∀ i, d i) := f (e.symm (b ()))
  have he (v : D) : (e v).val = lotteryValue v.val := rfl
  have hval (v : Set.range enc) : v.val = lotteryValue (e.symm v).val := by
    rw [← he, e.apply_symm_apply]
  have hcycles : IsCyclicallyMonotone F ↔ ∀ (n : ℕ) (c : Fin (n + 1) → D),
      c (Fin.last n) = c 0 →
      0 ≤ ∑ j : Fin n, (lotteryValue (c j.castSucc).val (f (c j.castSucc)) -
        lotteryValue (c j.succ).val (f (c j.castSucc))) := by
    constructor
    · intro h n c hc
      rw [← closed_sum (fun (v : D) ↦ lotteryValue v.val) f c hc]
      have h' := h () (fun _ ↦ e (c 0)) n (fun j ↦ e (c j)) (congrArg e hc)
      simpa only [unit_update, F, he, Equiv.symm_apply_apply] using h'
    · intro h i b n c hc
      cases i
      have h' := h n (fun j ↦ e.symm (c j)) (congrArg e.symm hc)
      rw [← closed_sum (fun (v : D) ↦ lotteryValue v.val) f (fun j ↦ e.symm (c j))
        (congrArg e.symm hc)] at h'
      simpa only [F, hval, Function.update_self] using h'
  rw [← hcycles, isCyclicallyMonotone_iff_exists_dsic]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨fun v ↦ p (fun _ ↦ e v) (), fun v r ↦ ?_⟩
    have hr := hp () (fun _ ↦ e v) (e r)
    simpa only [quasilinearUtility, unit_update, F, he, Equiv.symm_apply_apply] using hr
  · rintro ⟨p, hp⟩
    refine ⟨fun b _ ↦ p (e.symm (b ())), fun i b r ↦ ?_⟩
    cases i
    simpa only [quasilinearUtility, F, hval, Function.update_self] using
      hp (e.symm (b ())) (e.symm r)

#print axioms lotteryRochet
#print axioms isCyclicallyMonotone_iff_bounded_cycles
#print axioms IsCyclicallyMonotone.exists_dsic
#print axioms isCyclicallyMonotone_of_dsic
#print axioms isCyclicallyMonotone_iff_exists_dsic
#print axioms isCyclicallyMonotone_iff_exists_taxationMenus
#print axioms select_weak
#print axioms select_not_cyclic

end MathlibExtTest.GameTheory.MechanismDesign.CyclicImplementability
