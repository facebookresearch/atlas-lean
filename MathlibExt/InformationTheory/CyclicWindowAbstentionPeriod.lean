/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Exact extraction on translated flat windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan examines flat
sources and deterministic extraction. This translated-window classification and parity obstruction
are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CyclicWindowAbstentionPeriod
open Finset Function

/-- **Signed sum of a translated flat window.** An integer coordinate indexes a cyclic
tape by periodic extension, with minus one and one representing the two emitted bits and
zero an abstention. Exact fairness is a zero sum; repeating an entire lap is allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan considers
deterministic extraction from finite sources. These signed readings for translated contiguous
supports are defined here. -/
def window (f : ℤ → ℤ) (s : ℤ) (n : ℕ) := ∑ i ∈ range n,f (s+i)

private theorem slide (f : ℤ → ℤ) (s : ℤ) (n : ℕ) :
    window f (s+1) n-window f s n=f (s+n)-f s := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    simp only [window,sum_range_succ,Nat.cast_succ] at *
    rw [show s+1+(n:ℤ)=s+(n+1) by ring]; linear_combination ih

private theorem many (f : ℤ → ℤ) (d : ℕ) (period : Periodic f (d : ℤ)) (s : ℤ) (k : ℕ) :
    window f s (d*k)=k*window f s d := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    rw [Nat.mul_succ]; unfold window at *; rw [sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1; apply sum_congr rfl; intro i _
    have e := (period.nat_mul k) (s+i); convert e using 2; push_cast; ring

/-- **Fair cyclic-window decoders are precisely balanced gcd-periodic patterns.**
Take positive cycle size $N$ and window length $k$. An $N$-periodic integer table
balances every translated window exactly when it is periodic at $\gcd(N,k)$ and its
first period sums to zero. For signed values in minus one, zero and one this describes
all fair decoders with abstention. A decoder never abstaining exists exactly when the
gcd is even, including when the window makes more than one lap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan discusses
deterministic extraction and flat sources. This complete periodic characterization and
no-abstention criterion for windows are proved here. -/
theorem classify (N k : ℕ) (pk : 0 < k) (f : ℤ → ℤ) (cycle : Periodic f (N : ℤ)) :
    let d := N.gcd k
    ((∀ s,window f s k=0) ↔ Periodic f (d:ℤ) ∧ window f 0 d=0) ∧
      ((∃ F : ℤ → ℤ,Periodic F (N:ℤ) ∧ (∀ i,F i=1 ∨ F i= -1) ∧ ∀ s,window F s k=0) ↔ Even d) := by
  intro d
  have main (g : ℤ → ℤ) (per : Periodic g (N:ℤ)) :
      (∀ s,window g s k=0) ↔ Periodic g (d:ℤ) ∧ window g 0 d=0 := by
    obtain ⟨m,em⟩ := Nat.gcd_dvd_right N k; change k=d*m at em
    have mp : (m:ℤ)≠0 := by
      have hm : m≠0 := by rintro rfl; simp at em; omega
      exact_mod_cast hm
    constructor
    · intro h; have pp : Periodic g (k:ℤ) := by
        intro s; have v := slide g s k; rw [h,h] at v; linarith
      have pg : Periodic g (d:ℤ) := by
        dsimp only [d]; rw [Nat.gcd_eq_gcd_ab,mul_comm (N:ℤ),mul_comm (k:ℤ)]
        exact (per.int_mul (N.gcdA k)).add_period (pp.int_mul (N.gcdB k))
      refine ⟨pg,?_⟩; have z := h 0; rw [em,many _ _ pg] at z
      exact (mul_eq_zero.mp z).resolve_left mp
    · rintro ⟨pg,zero⟩; have same s : window g (s+1) d=window g s d := by
        have u := slide g s d; rw [pg,sub_self] at u; exact sub_eq_zero.mp u
      have all s : window g s d=0 := by
        induction s using Int.induction_on with
        | zero => exact zero
        | succ i ih => rw [same,ih]
        | pred i ih => rw [← same (-(i:ℤ)-1)]; simpa using ih
      intro s; rw [em,many _ _ pg,all,mul_zero]
  refine ⟨main f cycle,?_⟩; constructor
  · rintro ⟨F,per,bits,all⟩; have e := ((main F per).mp all).2
    have h i : F (0+(i:ℤ))=2*(if F i=1 then (1:ℤ) else 0)-1 := by
      rcases bits i with a|a <;> simp [a]
    have s := (sum_congr (s₁ := range d) rfl (fun i _ ↦ h i)).symm.trans e
    rw [sum_sub_distrib,← mul_sum] at s; simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at s
    refine ⟨(∑ i ∈ range d,if F (i:ℤ)=1 then (1:ℤ) else 0).toNat,?_⟩; omega
  · rintro ⟨v,h⟩; let F := fun i : ℤ ↦ if i%2=0 then (1:ℤ) else -1
    have two : Periodic F 2 := by intro x; simp [F]
    have every (n : ℕ) (hv : 2∣n) : Periodic F (n:ℤ) := by
      obtain ⟨t,rfl⟩ := hv; convert two.nat_mul t using 1; push_cast; ring
    have dv : 2∣d := ⟨v,by omega⟩
    have pn := every N (dv.trans (Nat.gcd_dvd_left ..)); have pd := every d dv
    refine ⟨F,pn,fun i ↦ by dsimp [F]; split <;> simp,(main F pn).mpr ⟨pd,?_⟩⟩
    rw [show d=2*v by omega,many F 2 two]; norm_num [window,F,sum_range_succ]

end MathlibExt.InformationTheory.CyclicWindowAbstentionPeriod
