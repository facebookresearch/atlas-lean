/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Siting a service with fixed-cost outsourcing -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OutsourcedServiceSiting
open Finset

/-- **Saving over outsourcing a job after choosing a site.** Outsourcing costs one;
serving directly costs the distance between the provider's site $s$ and the job $x$.
Once both are known the cheaper alternative is used. The provider chooses a lottery
before the job location is revealed. Its guaranteed saving is the smallest expected
saving over the corridor, with no assumed distribution of job locations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.12, p. 51, concerns service on a
road. The commitment lottery and outsourcing option are specified here. -/
def saving (s x : ℝ) := max 0 (1-|s - x|)

/-- **With an outsourcing option an increasingly large site menu becomes indispensable.**
On the corridor $[0,2n]$, the uniform lottery on all $2n+1$ integer sites saves exactly
$1/(2n+1)$ at every possible job location. No finite lottery over arbitrary real sites
in the corridor can guarantee more, even against jobs only at the integer locations.
Moreover, *any* lottery guaranteeing even a strictly positive saving everywhere needs
at least $n+1$ possible sites. Thus a fixed menu eventually cannot strictly improve
on outsourcing every job, whereas sufficiently varied commitments always improve on it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.12, p. 51, uses roadside locations.
The minimax saving and lower bound on the number of sites are proved here. -/
theorem corridor (n : ℕ) :
    let m := 2 * n; let I := Set.Icc (0 : ℝ) m; let t := 1 / ((m : ℝ) + 1)
    (∀ x ∈ I, (∑ j ∈ range (m + 1), t * saving j x)=t) ∧
      ∀ {A : Type} [Fintype A] (s p : A → ℝ), (∀ i, s i ∈ I) → (∀ i, 0≤p i) → (∑ i, p i)=1 →
        let G := fun x => ∑ i, p i * saving (s i) x
        (∃ j : ℕ, j≤m ∧ G j≤t) ∧ ((∀ x ∈ I, 0<G x) → n + 1≤Fintype.card A) := by
  intro m I t; classical
  have swap x y : saving x y=saving y x := by dsimp [saving]; rw [abs_sub_comm]
  have sum (x : ℝ) (pos : 0≤x) (k : ℕ) : (∑ i ∈ range (k + 1), saving i x)=
      if x≤k then 1 else max 0 (1 - (x - k)) := by
    induction k with
    | zero =>
      suffices x≤0 → max 0 (1 - x)=1 by simpa [saving, abs_of_nonneg pos] using this
      intro h; rw [le_antisymm h pos]; norm_num
    | succ k ih =>
      rw [sum_range_succ, ih]; dsimp [saving]; push_cast
      rcases le_or_gt x k with l|l
      · rw [abs_of_nonneg (by linarith only [l])]; grind
      · rcases le_or_gt x ((k : ℝ) + 1) with u|u
        · rw [abs_of_nonneg (by linarith only [u])]; grind
        · rw [abs_of_nonpos (by linarith only [u])]; grind
  have addUp x (hx : x ∈ I) : (∑ i ∈ range (m + 1), saving i x)=1 := by
    rw [sum _ hx.1, ite_eq_left hx.2]
  refine ⟨fun x hx => by rw [← mul_sum, addUp _ hx, mul_one], ?_⟩
  intro A inst s p hs _ mass G
  have total : (∑ j ∈ range (m + 1), G j)=1 := by
    dsimp [G]; rw [sum_comm]; simp_rw [← mul_sum]; convert mass using 1
    apply sum_congr rfl; intro i _; rw [show (∑ j ∈ range (m + 1), saving (s i) j)=1 from by
      calc _ = ∑ j ∈ range (m + 1), saving j (s i) := sum_congr rfl fun j _ => swap ..
           _ = 1 := addUp _ (hs i), mul_one]
  constructor
  · by_contra! fail
    have less := sum_lt_sum (s := range (m + 1)) (f := fun _ => t) (g := fun j : ℕ => G j)
      (fun j mem => (fail j (by have := mem_range.mp mem; omega)).le)
      ⟨0, mem_range.mpr (by omega), fail 0 (by omega)⟩
    rw [total, sum_const, card_range, nsmul_eq_mul] at less; dsimp [t] at less
    push_cast at less; rw [mul_one_div_cancel (by positivity)] at less; exact less.false
  · intro all
    have hit (i : Fin (n + 1)) : ∃ j : A,|s j - 2 * i.val|<1 := by
      have hi : (2 * (i.val : ℝ)) ∈ I := by
        constructor
        · positivity
        · dsimp [m]; exact_mod_cast (show 2 * i.val≤2 * n by omega)
      by_contra! none; have g := all _ hi
      have no j : saving (s j) (2 * i.val)=0 := max_eq_left (by linarith only [none j])
      dsimp [G] at g; simp only [no, mul_zero, sum_const_zero, lt_self_iff_false] at g
    choose f hf using hit
    have inj : Function.Injective f := by
      intro i j eq; apply Fin.ext; by_contra ne
      have a := abs_lt.mp (hf i); have b := abs_lt.mp (hf j); rw [eq] at a
      rcases lt_or_gt_of_ne ne with l|l
      · have h : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast l
        linarith only [a.2, b.1, h]
      · have h : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast l
        linarith only [a.1, b.2, h]
    simpa using Fintype.card_le_of_injective f inj

end MathlibExt.GameTheory.OutsourcedServiceSiting
