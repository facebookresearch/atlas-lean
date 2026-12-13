/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Exact integral moments of the prime-counting staircase -/

namespace MetaMathlibExt
open Finset MeasureTheory
private noncomputable def stair (x : ℝ) : ℝ :=
  (⌊x⌋₊.primeCounting : ℕ)

private def A (x : ℕ) : ℤ :=
  ∑ p ∈ x.primesLE, ((x : ℤ) - p)

private def B (x : ℕ) : ℤ :=
  ∑ p ∈ x.primesLE, ((x : ℤ) - p) ^ 2

private theorem move {x : ℕ} (f : ℕ → ℤ) (hz : f (x + 1) = 0) :
    (∑ p ∈ (x + 1).primesLE, f p) = ∑ p ∈ x.primesLE, f p := by
  rw [Nat.primesLE_succ]; split_ifs;
  · rw [sum_insert (by simp [Nat.mem_primesLE]), hz, zero_add]
  · rfl

private theorem incA (x : ℕ) : A (x + 1) = A x + x.primeCounting := by
  unfold A; rw [move _ (by
  simp)]; simp only [Nat.cast_add, Nat.cast_one]
  have h (p : ℕ) : (x + 1 : ℤ) - p = (x - p : ℤ) + 1 := by ring
  simp_rw [h];
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]

private theorem incB (x : ℕ) : B (x + 1) = B x + 2 * A x + x.primeCounting := by
  unfold B A; rw [move _ (by
  simp)]; simp only [Nat.cast_add, Nat.cast_one]
  have h (p : ℕ) : ((x + 1 : ℤ) - p) ^ 2 = (x - p : ℤ) ^ 2 + 2 * (x - p : ℤ) + 1 := by ring
  simp_rw [h];
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
    Nat.primesLE_card_eq_primeCounting]

private theorem moment (x : ℕ) :
    A x = ∑ i ∈ range x, (i.primeCounting : ℤ) ∧
      B x = ∑ i ∈ range x, (2 * ((x : ℤ) - i) - 1) * i.primeCounting := by
  induction x with
  | zero => simp [A, B]
  | succ x ih =>
    constructor
    · rw [incA, ih.1, sum_range_succ]
    · rw [incB, ih.1, ih.2, sum_range_succ]; push_cast
      have eq (i : ℕ) :
        (2 * ((x : ℤ) + 1 - i) - 1) * (i.primeCounting : ℤ) =
          (2 * ((x : ℤ) - i) - 1) * i.primeCounting + 2 * i.primeCounting :=
        by ring
      simp_rw [eq]; rw [sum_add_distrib, ← mul_sum]; ring

private theorem subtractSum (x : ℕ) :
    A x = (x : ℤ) * x.primeCounting - ∑ p ∈ x.primesLE, (p : ℤ) := by
  unfold A
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting, mul_comm]

private theorem mono : Monotone stair := by
  intro x y h; unfold stair
  exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono h)

private theorem cell (i : ℕ) {x : ℝ} (h : x ∈ Set.Ioo (i : ℝ) ((i + 1 : ℕ) : ℝ)) :
    stair x = i.primeCounting := by
  unfold stair
  rw [(Nat.floor_eq_iff ((Nat.cast_nonneg i).trans h.1.le)).mpr ⟨h.1.le, by simpa using h.2⟩]

private theorem weighted (x : ℕ) : 2 * (∫ t in (0 : ℝ)..x, ((x : ℝ) - t) * stair t) = B x := by
  have step (i : ℕ) :
    (∫ t in (i : ℝ)..(i + 1 : ℕ), ((x : ℝ) - t) * stair t) =
      (2 * ((x : ℝ) - i) - 1) * (i.primeCounting : ℝ) / 2 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by simp) (g := fun t : ℝ ↦
        ((x : ℝ) - t) * (i.primeCounting : ℝ)) (fun _ h ↦ by rw [cell i h]),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (x : ℝ)) (g := fun t : ℝ ↦ t)
        intervalIntegrable_const (continuous_id.intervalIntegrable ..),
      intervalIntegral.integral_const, integral_id];
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have h :=
    intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ ↦ (n : ℝ)) (n := x) (f :=
      fun t : ℝ ↦ ((x : ℝ) - t) * stair t) (μ := volume)
      (fun i _ ↦ mono.intervalIntegrable.continuousOn_mul (by fun_prop))
  rw [Nat.cast_zero] at h; rw [← h]; simp_rw [step]; rw [mul_sum, (moment x).2]; push_cast;
  apply sum_congr rfl; intro i _; ring

private theorem integral (x : ℕ) : (∫ t in (0 : ℝ)..x, stair t) = A x := by
  have step (i : ℕ) : (∫ t in (i : ℝ)..(i + 1 : ℕ), stair t) = i.primeCounting := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by simp) (g := fun _ : ℝ ↦
        (i.primeCounting : ℝ)) (fun _ h ↦ cell i h),
      intervalIntegral.integral_const];
    simp
  have h :=
    intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ ↦ (n : ℝ)) (n := x) (f :=
      stair) (μ := volume) (fun i _ ↦ mono.intervalIntegrable)
  rw [Nat.cast_zero] at h; rw [← h, (moment x).1]; simp_rw [step]; push_cast; rfl

private def ns : Fin 5 → ℕ :=
  ![25, 100, 350, 400, 1000]

private def pis : Fin 5 → ℕ :=
  ![9, 25, 70, 78, 168]

private def as : Fin 5 → ℤ :=
  ![125, 1440, 13613, 17313, 91873]

private def bs : Fin 5 → ℤ :=
  ![2181, 103796, 3407293, 4950161, 65091379]

private def trial : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial.all (fun p ↦ p == n || n % p != 0)

private theorem small_spec {n : ℕ} (bound : n ≤ 1000) : smallPrime n = true ↔ n.Prime := by
  have table : ∀ p : Fin 32, p.val.Prime → p.val ∈ trial := by decide +kernel
  have primeTable : ∀ p ∈ trial, Nat.Prime p := by decide +kernel
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hn, h⟩; by_contra notPrime
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) notPrime
    have lt : n.minFac < 32 := by nlinarith
    have prm := Nat.minFac_prime (by omega : n ≠ 1)
    rcases h _ (table ⟨_, lt⟩ prm) with e | e
    · exact notPrime (e ▸ prm)
    · exact e (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro h; refine ⟨h.two_le, ?_⟩; intro p hp
    by_cases eq : p ∣ n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (primeTable p hp) h).mp eq)
    · exact Or.inr (Nat.dvd_iff_mod_eq_zero.not.mp eq)

private def testPrime (n : ℕ) : Bool :=
  if n ≤ 1000 then smallPrime n else decide n.Prime

private theorem test_spec (n : ℕ) : testPrime n = true ↔ n.Prime := by
  unfold testPrime; split <;> rename_i h
  · exact small_spec h
  · simp

private def fs (n : ℕ) :=
  (range (n + 1)).filter fun p ↦ testPrime p = true

private theorem eqfs (n : ℕ) : n.primesLE = fs n := by
  rw [Nat.primesLE_eq_filter_range]
  apply filter_congr; intro p _; exact (test_spec p).symm

private def row (x : ℕ) :=
  ((fs x).card, (∑ p ∈ fs x, ((x : ℤ) - p)), ∑ p ∈ fs x, ((x : ℤ) - p) ^ 2)

private theorem table : ∀ i : Fin 5, row (ns i) = (pis i, as i, bs i) := by decide +kernel

private theorem data (i : Fin 5) :
    ((ns i).primeCounting, A (ns i), B (ns i)) = (pis i, as i, bs i) := by
  rw [← Nat.primesLE_card_eq_primeCounting, A, B, eqfs]; exact table i

/-- **Two Cesàro moments of the prime counting staircase**

For a nonnegative integer $X$, write $A(X)=\int_0^X\pi(t)\,dt$ and
$B(X)=2\int_0^X(X-t)\pi(t)\,dt$, where the staircase counts primes at or before $t$.
Then $A(X)=\sum_{p\le X}(X-p)=X\pi(X)-\sum_{p\le X}p$ and
$B(X)=\sum_{p\le X}(X-p)^2$. An endpoint prime thus has zero weight in both moments.
The integer sums are $A(X)=\sum_{0\le i<X}\pi(i)$ and
$B(X)=\sum_{0\le i<X}(2(X-i)-1)\pi(i)$. Their increments are $\pi(X)$ and
$2A(X)+\pi(X)$. At $25,100,350,400,1000$ the values of $(\pi,A,B)$ are respectively
$(9,125,2181),(25,1440,103796),(70,13613,3407293),(78,17313,4950161),(168,91873,65091379)$.
At 100 the Cesàro mean $A(X)/X$ is $72/5$; $B(X)/X^2$ is a triangularly weighted mean.

Source: Barry Mazur and William Stein, [Prime Numbers and the Riemann Hypothesis](https://github.com/williamstein/rh/blob/6f31aafa5bfb3f52ba1ae4b39c4ba409bdc01a34/rh/rh.tex#L1885-L1906),
“Cesàro smoothing” and “How many primes are there?” The moments and endpoint differences
are finite specializations, not asymptotic estimates. -/
public theorem cesaro_moments_of_the_prime_counting_staircase :
    let A (x : ℕ) : ℤ := ∑ p ∈ x.primesLE, ((x : ℤ) - p)
    let B (x : ℕ) : ℤ := ∑ p ∈ x.primesLE, ((x : ℤ) - p) ^ 2
    let S (t : ℝ) : ℝ := ⌊t⌋₊.primeCounting
    (∀ x : ℕ,
        (∫ t in (0 : ℝ)..x, S t) = A x ∧
          2 * (∫ t in (0 : ℝ)..x, ((x : ℝ) - t) * S t) = B x ∧
            A x = (x : ℤ) * x.primeCounting - ∑ p ∈ x.primesLE, (p : ℤ) ∧
              A (x + 1) = A x + x.primeCounting ∧
                B (x + 1) = B x + 2 * A x + x.primeCounting ∧
                  A x = ∑ i ∈ range x, (i.primeCounting : ℤ) ∧
                    B x = ∑ i ∈ range x, (2 * ((x : ℤ) - i) - 1) * i.primeCounting) ∧
      (∀ i : Fin 5,
        let x : ℕ := ![25, 100, 350, 400, 1000] i;
        (x.primeCounting, A x, B x) =
          (![9, 25, 70, 78, 168] i, ![125, 1440, 13613, 17313, 91873] i,
            ![2181, 103796, 3407293, 4950161, 65091379] i)) := by
  intro a b s
  exact ⟨fun x ↦ ⟨integral x, weighted x, subtractSum x, incA x, incB x, moment x⟩, data⟩

end MetaMathlibExt
