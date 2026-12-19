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

/-! # Anonymous concentration measurements for constrained equal awards -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EstateConcentrationTrace
universe u
open Finset

/-- **Squared-award observations at integer estate sizes.** A finite roster has
nonnegative integer claims. At any nonnegative real water level each creditor gets
the smaller of its claim and that level. Whenever the resulting estate total is an
integer, the table records the sum of squared payments, not their individual amounts
or the water level. A roster may be empty and zero claims need not be reported.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, describes creditor
claims on an estate. The anonymous concentration observations are specified here. -/
def observes {I : Type*} [Fintype I] (c : I → ℕ) (Q : ℕ → ℝ) :=
  ∀ (E : ℕ) (u : ℝ), 0≤u → (∑ i, min (c i : ℝ) u)=E → Q E=∑ i, (min (c i : ℝ) u) ^ 2

/-- **Anonymous integer-estate concentrations recover all positive claim multiplicities.**
Two finite rosters, possibly of different sizes, have nonnegative integral claims,
the same total face amount and the same squared-award observations at integer estates.
Then the numbers of claims strictly above every integer level agree, as do the counts
at every positive face. Neither observation names a creditor. The result does not
identify the number of zero claims. The key observation uses just one extra estate
unit: at level $k$ with $m>0$ uncapped creditors it increases concentration by
$2k+1/m$, even if the new level reaches a claim cap exactly.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, gives the bankruptcy
allocation setting. The reconstruction from anonymous measurements is proved here. -/
theorem identify {I J : Type u} [Fintype I] [Fintype J] (c : I → ℕ) (d : J → ℕ)
    (Q : ℕ → ℝ) (total : (∑ i, c i) = ∑ j, d j) (first : observes c Q) (second : observes d Q) :
    (∀ k, (univ.filter (fun i => k<c i)).card=(univ.filter (fun j => k<d j)).card) ∧
      ∀ k, (univ.filter (fun i => c i=k + 1)).card=(univ.filter (fun j => d j=k + 1)).card := by
  classical
  let A {K : Type u} [Fintype K] (v : K → ℕ) k := ∑ i, min (v i) k
  let M {K : Type u} [Fintype K] (v : K → ℕ) k := (univ.filter (fun i => k<v i)).card
  have advance {K : Type u} [Fintype K] (v : K → ℕ) k : A v (k + 1)=A v k + M v k := by
    have point i : min (v i) (k + 1)=min (v i) k + (if k<v i then 1 else 0) := by
      split_ifs <;> omega
    simp [A, M, point, sum_add_distrib]
  have zero {K : Type u} [Fintype K] (v : K → ℕ) k : M v k=0 ↔ A v k=∑ i, v i := by
    have small : A v k≤∑ i, v i := sum_le_sum (fun i _ => min_le_left (v i) k)
    constructor
    · intro eq; have all : ∀ i, v i≤k := by
        intro i; by_contra! gt; have mem : i ∈ univ.filter (fun z => k<v z) := by simp [gt]
        have pos : 0<M v k := card_pos.mpr ⟨_, mem⟩; omega
      dsimp [A]; simp only [min_eq_left (all _)]
    · intro eq; have le := sum_le_sum (s := univ) (fun i _ => min_le_left (v i) (k + 1))
      change A v (k + 1)≤_ at le; rw [advance, eq] at le; omega
  have rise {K : Type u} [Fintype K] (v : K → ℕ) (obs : observes v Q) k (live : 0<M v k) :
      Q (A v k + 1) - Q (A v k)=2 * k + 1 / (M v k : ℝ) := by
    let h := 1 / (M v k : ℝ); have mp : (0 : ℝ)<M v k := by exact_mod_cast live
    have hp : 0<h := one_div_pos.mpr mp
    have h1 : h≤1 := (div_le_one mp).2 (by exact_mod_cast live)
    have mh : (M v k : ℝ) * h=1 := mul_one_div_cancel mp.ne'
    let ok := fun i => k<v i
    have step i : min (v i : ℝ) (k + h)=min (v i : ℝ) k + (if ok i then h else 0) := by
      by_cases a : ok i
      · have b : (k : ℝ) + 1≤v i := by exact_mod_cast a
        rw [ite_eq_left a, min_eq_right (by linarith), min_eq_right (by linarith)]
      · have b : (v i : ℝ)≤k := by exact_mod_cast (le_of_not_gt a)
        rw [ite_eq_right a, min_eq_left (by linarith), min_eq_left b, add_zero]
    have start : (∑ i, min (v i : ℝ) k)=(A v k : ℝ) := by dsimp [A]; push_cast; rfl
    have add (z : ℝ) : (∑ i, if ok i then z else 0)=(M v k : ℝ) * z := by
      rw [← sum_filter]; simp [ok, M]
    have base := obs (A v k) k (by positivity) start
    have amount : (∑ i, min (v i : ℝ) (k + h))=((A v k + 1 : ℕ) : ℝ) := by
      simp only [step, sum_add_distrib, add, start, mh, Nat.cast_add, Nat.cast_one]
    have above := obs (A v k + 1) (k + h) (by positivity) amount
    have square i : (min (v i : ℝ) (k + h)) ^ 2=(min (v i : ℝ) k) ^ 2+
        (if ok i then 2 * k * h + h ^ 2 else 0) := by
      rw [step]; by_cases a : ok i
      · have b : (k : ℝ)≤v i := by exact_mod_cast (Nat.le_of_lt a)
        simp only [ite_eq_left a, min_eq_right b]; ring
      · simp only [ite_eq_right a]; ring
    rw [above, base]; simp only [square, sum_add_distrib, add]; change _=2 * k + h
    linear_combination (2 * (k : ℝ) + h) * mh
  have pair k : A c k=A d k ∧ M c k=M d k := by
    induction k with
    | zero =>
      have eq : A c 0=A d 0 := by simp [A]
      refine ⟨eq, ?_⟩; by_cases endc : M c 0=0
      · exact endc.trans ((zero d 0).2 (eq.symm.trans (((zero c 0).1 endc).trans total))).symm
      · have endd : M d 0≠0 := fun e =>
           endc ((zero c 0).2 (eq.trans (((zero d 0).1 e).trans total.symm)))
        have a := rise c first 0 (Nat.pos_of_ne_zero endc)
        have b := rise d second 0 (Nat.pos_of_ne_zero endd)
        rw [eq] at a; have e : 1 / (M c 0 : ℝ)=1 / (M d 0 : ℝ) := by linarith only [a, b]
        simpa only [one_div, inv_inj, Nat.cast_inj] using e
    | succ k ih =>
      have eq : A c (k + 1)=A d (k + 1) := by rw [advance, advance, ih.1, ih.2]
      refine ⟨eq, ?_⟩; by_cases a : M c (k + 1)=0
      · exact a.trans ((zero d _).2 (eq.symm.trans (((zero c _).1 a).trans total))).symm
      · have b : M d (k + 1)≠0 := fun b =>
           a ((zero c _).2 (eq.trans (((zero d _).1 b).trans total.symm)))
        have u := rise c first _ (Nat.pos_of_ne_zero a)
        have w := rise d second _ (Nat.pos_of_ne_zero b)
        rw [eq] at u
        have e : 1 / (M c (k + 1) : ℝ)=1 / (M d (k + 1) : ℝ) := by linarith only [u, w]
        simpa only [one_div, inv_inj, Nat.cast_inj] using e
  refine ⟨fun k => (pair k).2, ?_⟩; intro k
  have split {K : Type u} [Fintype K] (v : K → ℕ) :
      M v k=M v (k + 1) + (univ.filter (fun i => v i=k + 1)).card := by
    have p i : (if k<v i then 1 else 0)=
        (if k + 1<v i then 1 else 0) + (if v i=k + 1 then 1 else 0) := by
      split_ifs <;> omega
    simpa [M, sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun i _ => p i)
  have a := split c; have b := split d; have x := (pair k).2; have y := (pair (k + 1)).2; omega

end MathlibExt.GameTheory.EstateConcentrationTrace
