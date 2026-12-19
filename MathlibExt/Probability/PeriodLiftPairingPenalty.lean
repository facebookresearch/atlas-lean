/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Squared displacement for periodic rank couplings with compensating turn slips

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan models shared-seed sampling over a finite roster. The
coercive periodic matching bound for a uniform rank is local.
-/

@[expose] public section

namespace MathlibExt.Probability.PeriodLiftPairingPenalty
open Finset

private noncomputable def prim (g : ℤ → ℝ) : ℤ → ℝ
  | .ofNat n => ∑ k∈range n,g k
  | .negSucc n => -(∑ k∈range (n+1),g (-(k:ℤ)-1))

private theorem step (g : ℤ → ℝ) (i : ℤ) : prim g (i+1)-prim g i=g i := by
  cases i with
  | ofNat n => change (∑ k∈range (n+1),g k)-(∑ k∈range n,g k)=g (n:ℤ); rw [sum_range_succ]; ring
  | negSucc n =>
    cases n with
    | zero => simp [prim]
    | succ n =>
      change -(∑ k∈range (n+1),g (-(k:ℤ)-1))- -(∑ k∈range (n+1+1),g (-(k:ℤ)-1))=_
      rw [sum_range_succ (n:=n+1)]; simp [Int.negSucc_eq]; ring_nf

private theorem drift (g : ℤ → ℝ) (n : ℕ) (per : ∀ i, g (i + n) = g i) :
    ∃ c : ℝ,∀ i t : ℤ,prim g (i+t*n)=prim g i+(t:ℝ)*c := by
  let P := prim g; let c := P n-P 0
  have one (i : ℤ) : P (i+n)-P i=c := by
    induction i using Int.inductionOn' (b := 0) with
    | zero => simp [c]
    | succ k _ ih =>
      have h := step g (k+n); rw [per] at h
      rw [show k+1+(n:ℤ)=k+n+1 by omega]; dsimp only [P] at *; linarith only [ih,h,step g k]
    | pred k _ ih =>
      have h := step g (k-1+n); rw [per,show k-1+(n:ℤ)+1=k+n by omega] at h
      have j := step g (k-1); rw [sub_add_cancel] at j; dsimp only [P] at *; linarith only [ih,h,j]
  refine ⟨c,?_⟩; intro i t; change P (i+t*n)=P i+(t:ℝ)*c
  induction t using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ k _ ih =>
    rw [add_mul,one_mul,←add_assoc,Int.cast_add,Int.cast_one]; linarith only [one (i+k*n),ih]
  | pred k _ ih =>
    have e := one (i+(k-1)*n); rw [show i+(k-1)*n+n=i+k*n by ring] at e
    push_cast; linarith only [e,ih]

/-- **Balanced whole-turn slips in a periodic rank sampler pay a squared displacement penalty.**
Two increasing infinite time grids have $n$ ranks per turn and a common physical
period. Successive start and end times are separated by at least $a$ and $b$ respectively.
Compare matching equal ranks with a rival that permutes the end ranks and gives each
pair its own integer whole-turn correction. The corrections sum to zero, but are not
all zero. The excess in summed squared time differences divided by the total squared
*unwrapped rank displacement* is at least $ab$. The inequality allows multi-turn slips
of either sign. Equal-spacing grids of the same spacing attain the coefficient. A
uniform choice of start rank divides both costs by the same number of ranks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan models shared-seed sample outputs. The periodic coupling
comparison with a fixed total winding is derived here. -/
theorem price (n : ℕ) (x y : ℤ → ℝ) (L a b : ℝ) (pa : 0 < a) (pb : 0 < b)
    (sx : ∀ i, x (i + 1) - x i ≥ a) (sy : ∀ i, y (i + 1) - y i ≥ b)
    (px : ∀ i, x (i + n) = x i + L) (py : ∀ i, y (i + n) = y i + L)
    (p : Equiv.Perm (Fin n)) (t : Fin n → ℤ) (bal : ∑ i, t i = 0) (moves : ∃ i, t i ≠ 0) :
    let j := fun i : Fin n ↦ (↑(p i).val:ℤ)+t i*n
    let D := ∑ i : Fin n,((j i:ℝ)-(i.val:ℝ))^2
    a*b ≤ ((∑ i : Fin n,(y (j i)-x i.val)^2)-(∑ i : Fin n,(y i.val-x i.val)^2))/D := by
  classical
  intro j D
  let g := fun k : ℤ ↦ (y (k+1)-y k)*(y (k+1)+y k-x (k+1)-x k)
  have per (k : ℤ) : g (k+n)=g k := by
    dsimp [g]; rw [show k+(n:ℤ)+1=k+1+n by omega,px,px,py,py]; ring
  obtain ⟨c,shift⟩ := drift g n per
  have mono : Monotone (fun k : ℤ ↦ x k-a*(k:ℝ)) := monotone_int_of_le_succ (fun k ↦ by
    push_cast; linarith only [sx k])
  have cell (i z : ℤ) : a*b*((z:ℝ)-(i:ℝ))^2+prim g z-prim g i ≤
      (y z-x i)^2-(y i-x i)^2 := by
    let V := fun k : ℤ ↦ (y k-x i)^2-prim g k-a*b*((k:ℝ)-(i:ℝ))^2
    have delta (k : ℤ) : V (k+1)-V k=(y (k+1)-y k)*(x (k+1)+x k-2*x i)-a*b*(2*((k:ℝ)-(i:ℝ))+1) := by
      dsimp [V]; push_cast; have h := step g k; dsimp only [g] at h; linear_combination -h
    suffices hh : V i≤V z by dsimp [V] at hh; linarith only [hh]
    induction z using Int.inductionOn' (b := i) with
    | zero => exact le_rfl
    | succ k ik ih =>
      have s := mono ik; have q := mono (show i≤k+1 by omega); dsimp only at s q; push_cast at q
      have pos : 0 ≤ a*(2*((k:ℝ)-(i:ℝ))+1) := by
        have e : (i:ℝ) ≤ k := by exact_mod_cast ik
        nlinarith [mul_nonneg pa.le (sub_nonneg.mpr e)]
      have h : a*(2*((k:ℝ)-(i:ℝ))+1)≤x (k+1)+x k-2*x i := by linarith only [s,q]
      have v := mul_le_mul (sy k) h pos (pb.le.trans (sy k)); linarith only [delta k,v,ih]
    | pred k ki ih =>
      let z := k-1; have e : z+1=k := by dsimp [z]; omega
      have s := mono (show z ≤ i by dsimp [z]; omega); have q := mono ki; dsimp only at s q
      have h : x k+x z-2*x i≤a*(2*((z:ℝ)-(i:ℝ))+1) := by
        dsimp [z] at *
        push_cast at *
        linarith only [s,q]
      have neg : a*(2*((z:ℝ)-(i:ℝ))+1)≤0 := by
        have m : (k:ℝ) ≤ i := by exact_mod_cast ki
        dsimp [z]; push_cast; nlinarith [mul_nonpos_of_nonneg_of_nonpos pa.le (sub_nonpos.mpr m)]
      have v := mul_le_mul_of_nonpos_right (sy z) (h.trans neg)
      have vv := mul_le_mul_of_nonneg_left h pb.le; have de := delta z; rw [e] at de v
      change V i≤V z; linarith only [v,vv,de,ih]
  obtain ⟨m,tm⟩ := moves
  have different : j m≠(m.val:ℤ) := by
    intro eq; dsimp [j] at eq; have l := m.isLt; have r := (p m).isLt
    rcases lt_or_gt_of_ne tm with h|h
    · have u := mul_le_mul_of_nonneg_right (show t m ≤ -1 by omega) (Int.natCast_nonneg n); omega
    · have u := mul_le_mul_of_nonneg_right (show 1 ≤ t m by omega) (Int.natCast_nonneg n); omega
  have den : 0<D := by
    apply sum_pos' (fun i _ ↦ sq_nonneg _)
    refine ⟨m,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)⟩
    exact_mod_cast different
  have pot : (∑ i : Fin n,prim g (j i))=∑ i : Fin n,prim g i.val := by
    dsimp only [j]
    simp_rw [shift]
    rw [sum_add_distrib,←sum_mul,←Int.cast_sum,bal]
    simp only [Int.cast_zero,zero_mul,add_zero]
    exact Equiv.sum_comp p (fun i : Fin n ↦ prim g i.val)
  apply (le_div_iff₀ den).2
  dsimp only [D]
  rw [mul_sum]
  have v := sum_le_sum (s:=univ) (fun i _ ↦ cell (i.val:ℤ) (j i))
  simp only [sum_sub_distrib,sum_add_distrib,pot,Int.cast_natCast] at v; linarith only [v]

end MathlibExt.Probability.PeriodLiftPairingPenalty
