/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

private def ramp (n d : ℕ) : ℝ := ((n-d : ℕ) : ℝ)

private theorem kink (n k : ℕ) : ramp n k - 2 * ramp n (k + 1) + ramp n (k + 2)=
    if n = k + 1 then 1 else 0 := by
  dsimp [ramp]; split_ifs with h
  · subst n; simp
  · by_cases small : n≤k
    · simp [Nat.sub_eq_zero_of_le small,Nat.sub_eq_zero_of_le (show n≤k+1 by omega),
        Nat.sub_eq_zero_of_le (show n≤k+2 by omega)]
    · push_cast [Nat.cast_sub (show k≤n by omega),Nat.cast_sub (show k+1≤n by omega),
        Nat.cast_sub (show k+2≤n by omega)]; ring

private noncomputable def sep {n : ℕ} (w : Fin n → ℝ) (r : ℝ) (d : ℕ) :=
  ∑ i, (2*((1-r)*w i)/((i.val:ℝ)+1)^2)*ramp (i.val+1) d

private theorem cell {n : ℕ} (w : Fin n → ℝ) (r : ℝ) (i : Fin n) :
    sep w r i-2*sep w r (i.val+1)+sep w r (i.val+2)=2*((1-r)*w i)/((i.val:ℝ)+1)^2 := by
  simp only [sep,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  let f := fun j : Fin n => 2*((1-r)*w j)/((j.val:ℝ)+1)^2
  calc
    _ = ∑ j : Fin n, f j*(ramp (j.val+1) i-2*ramp (j.val+1) (i.val+1)+
        ramp (j.val+1) (i.val+2)) := by apply Finset.sum_congr rfl; intros; dsimp [f]; ring
    _ = _ := by simp [kink, Fin.val_eq_val, mul_ite, f]

/-- **Two-slot distance readings separate copied visits from all nonsingleton length masses.**
A sampled interval has length in $1,\ldots,n$ with an arbitrary probability law on these lengths.
Choose its first slot uniformly. With fixed probability $r\in[0,1)$ copy that slot; otherwise
choose the second uniformly and independently in the same interval. Record the absolute slot
distance. Two such devices give the same probabilities at all positive distances exactly when
their length masses multiplied by their respective noncopy probabilities agree at every length
of at least two. If both exclude singleton intervals, the observations recover both the copy
probability and the whole length law. Otherwise even the two-length experiment can conceal a
change in the copy rate. The masses describe the sampled intervals, not a time-unbiased renewal
law. The statistic does not include either slot location.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.50, p. 186, for finite sampling with replacement.
Proved here: the second-difference inverse and the exact confounding with singleton intervals.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem copied_slot_separation_inverse {n : ℕ} (w W : Fin n → ℝ) (r R : ℝ)
    (rp : r ∈ Set.Ico (0 : ℝ) 1) (Rp : R ∈ Set.Ico (0 : ℝ) 1) (sw : ∑ i, w i = 1)
    (sW : ∑ i, W i = 1) :
    let read := fun {N : ℕ} (p : Fin N → ℝ) (a : ℝ) (d : ℕ) =>
      ∑ i, (2*((1-a)*p i)/((i.val:ℝ)+1)^2)*((i.val+1-d:ℕ):ℝ)
    ((∀ d > 0,read w r d=read W R d) ↔ ∀ i : Fin n, 0 < i.val → (1-r)*w i=(1-R)*W i) ∧
    ((∀ i : Fin n, i.val = 0 → w i=0 ∧ W i=0) → (∀ d > 0,read w r d=read W R d) → r=R ∧ w=W) ∧
    (∀ d > 0,read (fun _ : Fin 2 => 1/2) 0 d=
      read (fun i : Fin 2 => if i=0 then 0 else 1) (1/2) d) := by
  have iff' {m : ℕ} (p q : Fin m → ℝ) (a b : ℝ) :
      (∀ d > 0,sep p a d=sep q b d) ↔ ∀ i : Fin m, 0 < i.val → (1-a)*p i=(1-b)*q i := by
    constructor
    · intro readings i pos; have x := cell p a i
      rw [readings _ pos,readings _ (by omega),readings _ (by omega),cell] at x
      have den : ((i.val:ℝ)+1)^2≠0 := by positivity
      exact mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) ((div_left_inj₀ den).mp x.symm)
    · intro match' d pd; apply Finset.sum_congr rfl; intro i _
      by_cases zero : i.val=0
      · simp [ramp,zero,Nat.sub_eq_zero_of_le (show 1≤d by omega)]
      · rw [match' i (Nat.pos_of_ne_zero zero)]
  refine ⟨iff' w W r R,?_,(iff' _ _ _ _).mpr ?_⟩
  · intro zero obs; have eq (i : Fin n) : (1-r)*w i=(1-R)*W i := by
      by_cases h : i.val=0
      · rw [(zero i h).1,(zero i h).2,mul_zero,mul_zero]
      · exact (iff' w W r R).mp obs i (Nat.pos_of_ne_zero h)
    have sum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n))=Finset.univ)
      (fun i _ => eq i)
    rw [← Finset.mul_sum,← Finset.mul_sum,sw,sW,mul_one,mul_one] at sum
    have e : r=R := by linarith only [sum]
    refine ⟨e,?_⟩; subst R; funext i
    exact mul_left_cancel₀ (sub_pos.mpr rp.2).ne' (eq i)
  · intro i h; fin_cases i <;> norm_num at *

end InformationTheory
