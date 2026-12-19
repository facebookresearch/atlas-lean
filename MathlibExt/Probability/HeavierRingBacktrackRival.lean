/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# The heavier rival for tagged ring backtracks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walks by local transitions. The
one-sided rival criterion and its edge-by-edge reconstruction are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.HeavierRingBacktrackRival
open Finset

/-- **Reciprocal displacement propagated along the tagged edges of a ring.**
At site $i$ the reference steps clockwise with probability $p_i$, otherwise back.
A competitor preserving the clockwise-out-and-back chance $p_i(1-p_{i+1})$ transports
the reciprocal of its positive clockwise-probability increment by the affine update below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes a walk using local transitions. The
transfer of reciprocal probability increments for edge-tagged backtracks is defined here. -/
noncomputable def transfer (p : ℕ → ℝ) (z : ℝ) : ℕ → ℝ
  | 0 => z
  | i+1 => (p i*transfer p z i+1)/(1-p (i+1))

/-- **A strictly heavier clockwise rival exists exactly below unit lap odds.**
For a ring of at least three sites use indices zero through $n$ with matching ends.
Assume interior transition probabilities and retain only the clockwise-out-and-back
mass at each site. Seek a competing closed walk increasing the clockwise chance at
zero. Its starting increment and all other increments are fixed by the stated affine
transfer. Such a rival exists precisely when the product of the clockwise-to-next-
counterclockwise ratios is less than one. No claim about untagged mixed returns is made.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents walk steps by transition
probabilities. The one-sided rival criterion and its constructive unique in-range fit are proved
here. -/
theorem rival (n : ℕ) (p : ℕ → ℝ) (size : 3 ≤ n) (wrap : p n = p 0)
    (pos : ∀ i ≤ n, 0 < p i ∧ p i < 1) :
    let a := fun i ↦ ∏ j∈range i,p j/(1-p (j+1)); let b := transfer p 0 n
    let fit := fun (q : ℕ → ℝ) ↦ q n=q 0 ∧ p 0<q 0 ∧ (∀ i≤n,0<q i ∧ q i<1) ∧
      ∀ i<n,p i*(1-p (i+1))=q i*(1-q (i+1))
    ((∃ q,fit q) ↔ a n<1) ∧ (∀ q,fit q → ∀ i≤n,q i=p i+(transfer p (b/(1-a n)) i)⁻¹) := by
  intro a b fit
  have affine z i (hi : i≤n) : transfer p z i=a i*z+transfer p 0 i := by
    induction i with
    | zero => simp [transfer,a]
    | succ i ih => simp only [transfer]; rw [ih (by omega)]
                   dsimp only [a]; rw [prod_range_succ]; ring
  have live z (hz : 0≤z) i (hi : i≤n) : 0≤transfer p z i ∧ (0 < i → 0<transfer p z i) := by
    induction i with
    | zero => exact ⟨hz,by omega⟩
    | succ i ih =>
      have k := (ih (by omega)).1; have y := (pos i (by omega)).1
      have d := sub_pos.mpr (pos _ hi).2; rw [transfer]
      have v : 0<(p i*transfer p z i+1)/(1-p (i+1)) := by positivity
      exact ⟨v.le,fun _ ↦ v⟩
  have bp : 0<b := (live 0 le_rfl n le_rfl).2 (by omega)
  have inv q (ok : fit q) : a n<1 ∧ ∀ i≤n,q i=p i+(transfer p (b/(1-a n)) i)⁻¹ := by
    obtain ⟨cycle,start,good,edges⟩ := ok; let d := fun i ↦ q i-p i
    have step i (hi : i<n) : q i*d (i+1)=d i*(1-p (i+1)) := by
      dsimp only [d]; linear_combination edges i hi
    have plus i (hi : i≤n) : 0<d i := by
      induction i with
      | zero => exact sub_pos.mpr start
      | succ i ih =>
        have z := step i (by omega); have s := mul_pos (ih (by omega)) (sub_pos.mpr (pos _ hi).2)
        exact pos_of_mul_pos_right (z.trans_gt s) (good i (by omega)).1.le
    have ray i (hi : i≤n) : transfer p (d 0)⁻¹ i=(d i)⁻¹ := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [transfer,ih (by omega)]; field_simp [(plus i (by omega)).ne',(plus _ hi).ne',
          (sub_pos.mpr (pos _ hi).2).ne']; have e := step i (by omega)
        have f : p i+d i=q i := by dsimp [d]; ring
        linear_combination e+d (i+1)*f
    have closed : d n=d 0 := by dsimp only [d]; rw [cycle,wrap]
    have endp := ray n le_rfl; rw [affine _ n le_rfl,closed] at endp
    have fix : (1-a n)*(d 0)⁻¹=b := by dsimp [b]; linear_combination -endp
    have positive : 0<1-a n :=
      pos_of_mul_pos_left (fix.trans_gt bp) (inv_pos.mpr (plus 0 (by omega))).le
    have coord : b/(1-a n)=(d 0)⁻¹ := (div_eq_iff positive.ne').mpr (by linarith only [fix])
    refine ⟨by linarith,?_⟩; intro i hi; rw [coord,ray i hi,inv_inv]; dsimp [d]; ring
  refine ⟨⟨fun ⟨q,h⟩ ↦ (inv q h).1,?_⟩,fun q h ↦ (inv q h).2⟩
  intro small; let z := b/(1-a n); have pz : 0<z := div_pos bp (sub_pos.mpr small)
  let q := fun i ↦ p i+(transfer p z i)⁻¹
  have tz i (hi : i≤n) : 0<transfer p z i := by cases i with
                                              | zero => exact pz
                                              | succ i => exact (live z pz.le _ hi).2 (by omega)
  have qpos i (hi : i≤n) : 0<q i := add_pos (pos i hi).1 (inv_pos.mpr (tz i hi))
  have endp : transfer p z n=z := by
    rw [affine _ _ le_rfl]; change a n*z+b=z
    have e : z*(1-a n)=b := (div_mul_cancel₀ _ (sub_pos.mpr small).ne'); linear_combination -e
  have qc : q n=q 0 := by dsimp only [q]; rw [wrap,endp]; rfl
  have edge i (hi : i<n) : p i*(1-p (i+1))=q i*(1-q (i+1)) := by
    have t := tz i hi.le; have k := (pos i hi.le).1
    have pn : 0<p i*transfer p z i+1 := by positivity
    have den := sub_pos.mpr (pos (i+1) hi).2; dsimp only [q]
    rw [show transfer p z (i+1)=(p i*transfer p z i+1)/(1-p (i+1)) by rfl]
    field_simp; ring
  have less i (hi : i<n) : q (i+1)<1 := by
    have v := (edge i hi).symm.trans_gt (mul_pos (pos i hi.le).1 (sub_pos.mpr (pos _ hi).2))
    exact sub_pos.mp (pos_of_mul_pos_right v (qpos _ hi.le).le)
  refine ⟨q,qc,by dsimp [q,transfer]; linarith only [inv_pos.mpr pz],fun i hi ↦ ⟨qpos i hi,?_⟩,edge⟩
  cases i with
  | zero => rw [←qc,←Nat.sub_add_cancel (show 1≤n by omega)]; exact less _ (by omega)
  | succ i => exact less _ (by omega)

end MathlibExt.Probability.HeavierRingBacktrackRival
