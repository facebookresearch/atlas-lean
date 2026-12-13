/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Independently registered folded word sums

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan groups consecutive evaluations. Here only their sums
survive, independently rotated at the two widths.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.UnregisteredAdjacentWindowOrbit
open Finset

/-- **Sum of a cyclic word on one forward window.** The starting address is
$i$ and the width is $k$. A periodic word on natural positions represents
the circular tape without a designated final address. Internal order is
preserved when comparing each complete tape of sums.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan folds consecutive polynomial evaluations. Our scanner
sums the symbols of a real word before recording the folded block. -/
noncomputable def scan (k : ℕ) (x : ℕ → ℝ) (i : ℕ) := ∑ j∈range k,x (i+j)

private theorem mult {x : ℕ → ℝ} {d : ℕ} (h : ∀ i, x (i + d) = x i) (a i : ℕ) :
    x (i+a*d)=x i := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul,←Nat.add_assoc,h,ih]

private theorem telescope (x : ℕ → ℝ) (k i : ℕ) :
    scan k x (i+1)-scan k x i=x (i+k)-x i := by
  have h := sum_range_succ' (fun j ↦ x (i+j)) k
  rw [sum_range_succ,add_zero] at h
  rw [show (fun j : ℕ ↦ x (i+(j+1)))=(fun j ↦ x (i+1+j)) by funext j; congr 1; omega] at h
  dsimp only [scan]; linarith only [h]

private theorem commute (k m : ℕ) (x : ℕ → ℝ) (i : ℕ) :
    scan k (scan m x) i=scan m (scan k x) i := by
  dsimp only [scan]; rw [sum_comm]; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro l _
  rw [Nat.add_right_comm i]

private theorem liftPeriod (n k d : ℕ) (x : ℕ → ℝ) (pn : 0 < n) (per : ∀ i, x (i + n) = x i)
    (smooth : ∀ i, scan k x (i + d) = scan k x i) : ∀ i, x (i + k * d) = x i := by
  let e := fun i ↦ x (i+d)-x i; let c := k*d; let h := fun i ↦ x (i+c)-x i
  have ek i : e (i+k)=e i := by
    have a := telescope x k (i+d); have b := telescope x k i
    rw [show i+d+1=i+1+d by omega,smooth,smooth,Nat.add_right_comm i d k] at a
    dsimp [e]; linarith only [a,b]
  have hd i : h (i+d)=h i := by
    have eq := mult ek d i; rw [Nat.mul_comm d k] at eq; dsimp [e] at eq; dsimp [h,c]
    rw [Nat.add_right_comm i d (k*d)]; linear_combination eq
  have hc i : h (i+c)=h i := mult hd k i
  have shift i m : x (i+m*c)=x i+m*h i := by
    induction m with
    | zero => simp
    | succ m ih =>
      have p := mult hc m i; dsimp only [h] at p; rw [Nat.succ_mul,←Nat.add_assoc,Nat.cast_succ]
      linear_combination p+ih
  intro i; have z := shift i n; rw [Nat.mul_comm n c,mult per] at z
  have zero : (n:ℝ)*h i=0 := by linarith only [z]
  have endEq := (mul_eq_zero.mp zero).resolve_left (by exact_mod_cast pn.ne')
  exact sub_eq_zero.mp endEq

/-- **Independent tape registrations at adjacent widths never destroy the word orbit.**
Compare two real words with the same known positive period, not necessarily
their least period. The shorter tape has width $k$ (possibly zero) and the longer
one width $k+1$. Set the shorter registration to zero and let $d$ be the
nonnegative relative shift on the longer tape. If these two registered scans
agree, the rival word is precisely the reference shifted by $(k+1)d$. Thus
periods of either scan can make registration nonunique without creating a
different word orbit. No restriction on repeated symbols or scan periods is
required. At width two alone there are distinct orbits even on a two-cycle.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan uses ordered blocks from an evaluation word.
Independent starting addresses of two sum tapes and the alignment formula are imposed and proved
here. -/
theorem align (n k d : ℕ) (x y : ℕ → ℝ) (period : 0 < n)
    (px : ∀ i, x (i + n) = x i) (py : ∀ i, y (i + n) = y i)
    (small : ∀ i, scan k y i = scan k x i) (large : ∀ i, scan (k + 1) y i = scan (k + 1) x (i +
        d)) :
    (∀ i,y i=x (i+(k+1)*d)) ∧
    (let p := fun _ : ℕ ↦ (1:ℝ); let q := fun i : ℕ ↦ ((i%2:ℕ):ℝ)*2
     (∀ i,scan 2 p i=scan 2 q i) ∧ ∀ s : ℕ,¬∀ i,q i=p (i+s)) := by
  have atShift j (f : ℕ → ℝ) (d i : ℕ) : scan j (fun t ↦ f (t+d)) i=scan j f (i+d) := by
    dsimp only [scan]; apply sum_congr rfl; intro t _; rw [Nat.add_right_comm i]
  have copy j (f g : ℕ → ℝ) (same : ∀ t,f t=g t) i : scan j f i=scan j g i := by rw [funext same]
  have common i : scan k (scan (k+1) x) (i+d)=scan k (scan (k+1) x) i := by
    rw [←atShift]; rw [←copy k (scan (k+1) y) _ large,commute,copy (k+1) _ _ small,commute]
  have periodic j i : scan j x (i+n)=scan j x i := by rw [←atShift,copy j _ _ px]
  have L := liftPeriod n k d (scan (k+1) x) period (periodic _) common
  have S := liftPeriod n (k+1) d (scan k x) period (periodic _) (fun i ↦ by
    rw [commute,commute (k+1) k x i]; exact common i)
  have endpt i : y (i+k)=x ((i+k)+(k+1)*d) := by
    have l := large i; have s := small i; have r := L (i+d)
    rw [show i+d+k*d=i+(k+1)*d by ring] at r; rw [←r] at l
    rw [←S i] at s; dsimp only [scan] at l s; rw [sum_range_succ,sum_range_succ] at l
    rw [Nat.add_right_comm i ((k+1)*d) k] at l; linarith only [l,s]
  constructor
  · intro i; have h := endpt (i+(n-1)*k); have e : i+(n-1)*k+k=i+k*n := by
      rw [Nat.add_assoc,←Nat.succ_mul (n-1) k,show (n-1).succ=n by omega,Nat.mul_comm n k]
    rw [e,mult py,Nat.add_right_comm i (k*n) _,mult px] at h; exact h
  · intro p q; constructor
    · intro i
      have h : i%2+(i+1)%2=1 := by omega
      have e : (2:ℝ) = ((i%2:ℕ):ℝ)*2 + (((i+1)%2:ℕ):ℝ)*2 := by
        exact_mod_cast (show 2=i%2*2+(i+1)%2*2 by omega)
      simpa [scan,p,q,sum_range_succ] using e
    · intro s h; have e := h 0; norm_num [q,p] at e

end MathlibExt.InformationTheory.UnregisteredAdjacentWindowOrbit
