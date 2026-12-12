/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.FibonacciSumDivisibility
public import MathlibExt.NumberTheory.Recurrences.FibonacciPrimitivePart
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic.Ring

/-!
# Fibonacci multipliers, ranks and exact periods

## References

* M. Renault, [*The Fibonacci Sequence Under Various Moduli*](https://webspace.ship.edu/msrenault/fibonacci/FibThesis.html),
  §3.3, Theorem 3.25, Identity 3.26 and Theorem 3.45.
-/

namespace MetaMathlibExt

open MathlibExt.NumberTheory.Recurrences.FibonacciSumDivisibilityWanted (pisanoPeriod)

private lemma pisano_iff (m t : ℕ) : pisanoPeriod m ∣ t ↔
    (Nat.fib t : ZMod m) = 0 ∧ (Nat.fib (t+1) : ZMod m) = 1 := by
  have he : (fun x : ZMod m × ZMod m ↦ (x.2,x.1+x.2))^[t] (0,1) =
      ((Nat.fib t : ZMod m),(Nat.fib (t+1) : ZMod m)) := by
    induction t with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih,Nat.fib_add_two,Nat.cast_add]
  rw [pisanoPeriod, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  change _^[t] _ = _ ↔ _
  rw [he,Prod.mk.injEq]

private lemma entry_spec {m : ℕ} (hm : 0 < m) :
    0 < fibEntryPoint m ∧ m ∣ Nat.fib (fibEntryPoint m) := by
  have _ : NeZero m := ⟨hm.ne'⟩
  have hinj : Function.Injective (fun x : ZMod m × ZMod m ↦ (x.2,x.1+x.2)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h; simp only [Prod.mk.injEq] at *; obtain ⟨rfl,h⟩ := h
    exact ⟨add_right_cancel h,rfl⟩
  have hp := Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts (0,1))
  change 0 < pisanoPeriod m at hp
  have hd := ((pisano_iff m _).mp (dvd_rfl (a := pisanoPeriod m))).1
  exact (Nat.sInf_mem (s := {r : ℕ | 0 < r ∧ m ∣ Nat.fib r})
    ⟨pisanoPeriod m,hp,(ZMod.natCast_eq_zero_iff ..).mp hd⟩)

private lemma shift_zero {m r : ℕ} (hr : m ∣ Nat.fib r) (b : ℕ) :
    (Nat.fib (r+b) : ZMod m) = (Nat.fib (r+1) : ZMod m) * Nat.fib b := by
  have h0 := (ZMod.natCast_eq_zero_iff ..).mpr hr
  induction b using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp
  | more b h₀ h₁ =>
    rw [← Nat.add_assoc r b 2,Nat.fib_add_two,Nat.cast_add,Nat.fib_add_two,Nat.cast_add]
    rw [Nat.add_assoc r b 1,h₀,h₁,mul_add]

/-- **Fibonacci terms after blocks of rank length.** For $m>1$ let $r$ be the least positive
index for which $m$ divides $F_r$. For all natural $a,b$, modulo $m$ one has
$F_{ar+b}=F_{r+1}^{a}F_b$.

Source: M. Renault, [*The Fibonacci Sequence Under Various Moduli*](https://webspace.ship.edu/msrenault/fibonacci/FibThesis.html),
§3.3, Identity 3.26. -/
public theorem fib_shift_entry_mod {m : ℕ} (hm : 1 < m) (a b : ℕ) :
    (Nat.fib (a*fibEntryPoint m+b) : ZMod m) =
      (Nat.fib (fibEntryPoint m+1) : ZMod m)^a * Nat.fib b := by
  have hr := (entry_spec (by omega : 0 < m)).2
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show (a+1)*fibEntryPoint m+b = fibEntryPoint m+(a*fibEntryPoint m+b) by ring,
      shift_zero hr,ih,pow_succ]; ring

/-- **Pisano period as rank times multiplier order.** For $m>1$, let $r$ be the Fibonacci
entry point of $m$. The period modulo $m$ equals $r$ times the multiplicative order of the
residue $F_{r+1}$ modulo $m$.

Source: M. Renault, [*The Fibonacci Sequence Under Various Moduli*](https://webspace.ship.edu/msrenault/fibonacci/FibThesis.html),
§3.3, Theorem 3.25. -/
public theorem pisano_period_eq_entry_mul_order {m : ℕ} (hm : 1 < m) :
    pisanoPeriod m = fibEntryPoint m * orderOf (Nat.fib (fibEntryPoint m+1) : ZMod m) := by
  let r := fibEntryPoint m
  let s : ZMod m := Nat.fib (r+1)
  obtain ⟨hr,hd⟩ := entry_spec (by omega : 0 < m)
  have hz (a : ℕ) : (Nat.fib (r*a) : ZMod m) = 0 := by
    simpa [r,mul_comm] using fib_shift_entry_mod hm a 0
  have hs (a : ℕ) : (Nat.fib (r*a+1) : ZMod m) = s^a := by
    simpa [s,r,mul_comm] using fib_shift_entry_mod hm a 1
  apply Nat.dvd_antisymm
  · exact (pisano_iff ..).mpr ⟨hz _, (hs _).trans (pow_orderOf_eq_one s)⟩
  · obtain ⟨h₀,h₁⟩ := (pisano_iff m _).mp (dvd_rfl (a := pisanoPeriod m))
    have hg : m ∣ Nat.fib (r.gcd (pisanoPeriod m)) := by
      rw [Nat.fib_gcd]; exact Nat.dvd_gcd hd ((ZMod.natCast_eq_zero_iff ..).mp h₀)
    have hle : r ≤ r.gcd (pisanoPeriod m) := Nat.sInf_le ⟨Nat.gcd_pos_of_pos_left _ hr,hg⟩
    obtain ⟨a,ha⟩ := Nat.gcd_eq_left_iff_dvd.mp (le_antisymm (Nat.gcd_le_left _ hr) hle)
    change pisanoPeriod m = r*a at ha
    rw [ha,hs] at h₁
    exact ha ▸ mul_dvd_mul_left r (orderOf_dvd_of_pow_eq_one h₁)

private lemma entry_of_fib {n : ℕ} (hn : 4 ≤ n) : fibEntryPoint (Nat.fib n) = n := by
  apply IsLeast.csInf_eq (s := {j : ℕ | 0 < j ∧ Nat.fib n ∣ Nat.fib j})
  refine ⟨⟨by omega, dvd_rfl⟩,?_⟩
  rintro j ⟨hj₀,hd⟩
  by_contra! hj
  have hlt : Nat.fib j < Nat.fib n := by
    by_cases h : 2 ≤ j
    · exact (Nat.fib_lt_fib h).mpr hj
    · have : j = 1 := by omega
      have H := Nat.fib_mono hn
      simpa [this] using (lt_of_lt_of_le (by decide : 1 < Nat.fib 4) H)
  exact hlt.not_ge (Nat.le_of_dvd (Nat.fib_pos.mpr hj₀) hd)

/-- **Pisano periods at Fibonacci moduli.** For each $n\ge4$, the Fibonacci sequence modulo
$F_n$ has least period $2n$ if $n$ is even and $4n$ if $n$ is odd.

Source: M. Renault, [*The Fibonacci Sequence Under Various Moduli*](https://webspace.ship.edu/msrenault/fibonacci/FibThesis.html),
§3.3, Theorem 3.45(i)–(ii). -/
public theorem pisano_period_at_fibonacci {n : ℕ} (hn : 4 ≤ n) :
    pisanoPeriod (Nat.fib n) = if Even n then 2*n else 4*n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  let m := Nat.fib (k+1)
  let s : ZMod m := Nat.fib (k+2)
  have hm : 2 < m := lt_of_lt_of_le (by decide : 2 < Nat.fib 4) (Nat.fib_mono hn)
  have hs : s = (Nat.fib k : ZMod m) := by
    dsimp [s]; rw [Nat.fib_add_two,Nat.cast_add]; change _ + (m : ZMod m) = _; simp
  have hc := Int.fib_succ_mul_fib_pred_sub_fib_sq ((k+1 : ℕ):ℤ)
  rw [Nat.cast_add_one,add_sub_cancel_right] at hc
  change (Nat.fib (k+2):ℤ)*Nat.fib k-(Nat.fib (k+1):ℤ)^2 = (-1)^(k+1) at hc
  have HH := congrArg (Int.cast : ℤ → ZMod m) hc
  push_cast at HH
  change s*(Nat.fib k : ZMod m)-(m : ZMod m)^2 = (-1)^(k+1) at HH
  rw [← hs,ZMod.natCast_self,zero_pow (by decide : 2 ≠ 0),sub_zero,← sq] at HH
  rw [pisano_period_eq_entry_mul_order (by omega : 1 < m),entry_of_fib hn]
  change (k+1)*orderOf s = _
  split_ifs with he
  · have hu : s ≠ 1 := by
      rw [hs]; intro H
      have h := (ZMod.natCast_eq_natCast_iff' (Nat.fib k) 1 m).mp (by simpa using H)
      rw [Nat.mod_eq_of_lt (Nat.fib_lt_fib_succ (by omega)),Nat.mod_eq_of_lt (by omega : 1<m)] at h
      have hbig := Nat.fib_mono (show 3 ≤ k by omega); change 2 ≤ Nat.fib k at hbig; omega
    rw [he.neg_one_pow] at HH
    rw [orderOf_eq_prime (p := 2) HH hu,mul_comm]
  · have ho := Nat.not_even_iff_odd.mp he
    rw [ho.neg_one_pow] at HH
    have hneg : (-1 : ZMod m) ≠ 1 := by
      intro H; have hd : (m:ℤ) ∣ 2 := by
        simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) 1 m).mp (by simpa using H)
      have hd' : m ∣ 2 := by exact_mod_cast hd
      exact hm.not_ge (Nat.le_of_dvd (by decide) hd')
    have h₄ : orderOf s = 4 := by
      apply orderOf_eq_prime_pow (p := 2) (n := 1)
      · simpa only [pow_one,HH] using hneg
      · change s^4 = 1
        rw [show (4:ℕ) = 2*2 by decide,pow_mul,HH]; ring
    rw [h₄,mul_comm]

end MetaMathlibExt
