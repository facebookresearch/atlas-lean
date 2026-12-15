/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingChainTransferMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!+# Lee–Yang zeros of the periodic Ising chain

## i. Overview

The complex-field partition function is the finite Gibbs sum of the existing periodic
chain energy. The coupling `K = β J` and field `h = β H` are dimensionless. Indices are
periodic: a one-site chain retains its self-bond, and a two-site chain counts its bond twice.

## ii. Main results

* `partition_eq_trace`: the actual complex Gibbs sum is a transfer-matrix trace.
* `partition_zeroAngle`: the displayed finite-chain angles give actual Gibbs zeros.
* `partition_ne_zero_before_first_zero`: the first displayed zero is closest on the imaginary axis.
* `leading_zero_tendsto`: the first zero tends to the strictly positive finite-coupling edge.
* `partition_ne_zero_of_lt_edge`: the finite-chain Gibbs sum has a zero-free angular gap.
* `edge_tendsto_zero`: the edge tends to zero at zero temperature with fixed positive coupling.

These results concern the exact one-dimensional chain. They do not assert a general
complex-plane classification of all partition-function roots.

## iii. Table of contents

* A. Complex Gibbs sum and imaginary-field transfer matrix.
* B. Finite-chain zero angles and the Lee–Yang edge.

## iv. References

[A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and large-deviation
statistics of the magnetization in the Ising model* (§II.A, (1)–(5), p. 2; §II.C,
(18)–(25), p. 4)][deger2020isingLeeYang].
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PhyslibExt.CondensedMatter.IsingChainLeeYang

open WantedExt.Analysis.IsingChainTransferMatrixWanted

/-! ## A. Complex Gibbs sum and imaginary-field transfer matrix -/

/-- The actual finite Gibbs sum at dimensionless complex field `h` and real coupling `K`.
The zero-field energy is the existing periodic chain energy, with inverse temperature one. -/
noncomputable def partition (N : ℕ) [NeZero N] (K : ℝ) (h : ℂ) : ℂ :=
  ∑ σ : StatMech.ConfigSpace (ZMod N),
    Complex.exp (-(chainEnergy N K 0 σ : ℂ) +
      h * (∑ i : ZMod N, StatMech.Ising.spin σ i : ℝ))

/-- The full transfer matrix at dimensionless complex field, using the existing spin
convention `true ↦ 1`, `false ↦ -1`. -/
noncomputable def transfer (K : ℝ) (h : ℂ) : Matrix Bool Bool ℂ := fun b b' =>
  Complex.exp ((K : ℂ) * (StatMech.Ising.spin id b : ℝ) *
    (StatMech.Ising.spin id b' : ℝ) +
    h * ((StatMech.Ising.spin id b : ℝ) + (StatMech.Ising.spin id b' : ℝ)) / 2)

/-- The reduced imaginary-field transfer matrix, after extracting the bond factor `exp K`.
Its diagonal entries are `exp (±iθ)` and its off-diagonal entries are `t = exp (-2K)`. -/
noncomputable def reducedTransfer (t θ : ℝ) : Matrix Bool Bool ℂ := fun b b' =>
  if b = b' then Complex.exp ((θ : ℂ) * Complex.I * (StatMech.Ising.spin id b : ℝ))
  else (t : ℂ)

-- The finite-path expansion below adapts the private real-valued proof in
-- PhyslibExt/CondensedMatter/IsingChainTransferMatrix.lean at Atlas commit
-- 40cb3bbabcde055d74401926ce28e9521ea2a79a to complex matrix entries.
private noncomputable def pathWeight (A : Matrix Bool Bool ℂ) :
    (n : ℕ) → Bool → Bool → (Fin n → Bool) → ℂ
  | 0, a, b, _ => A a b
  | n + 1, a, b, σ => A a (σ 0) * pathWeight A n (σ 0) b (Fin.tail σ)

private lemma path_sum (A : Matrix Bool Bool ℂ) (n : ℕ) (a b : Bool) :
    (∑ σ : Fin n → Bool, pathWeight A n a b σ) = (A ^ (n + 1)) a b := by
  induction n generalizing a b with
  | zero => simp [pathWeight]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, pathWeight, Fin.cons_zero,
      Fin.tail_cons, Fintype.sum_prod_type, ← Finset.mul_sum, ih, pow_succ', Matrix.mul_apply]

private lemma path_product (A : Matrix Bool Bool ℂ) (n : ℕ) (a b : Bool)
    (σ : Fin n → Bool) :
    pathWeight A n a b σ = ∏ i : Fin (n + 1),
      A (Fin.cons (α := fun _ => Bool) a σ i) (Fin.snoc (α := fun _ => Bool) σ b i) := by
  induction n generalizing a b with
  | zero => simp [pathWeight, Fin.snoc_zero]
  | succ n ih =>
    rw [pathWeight, ih, Fin.prod_univ_succ (fun i : Fin (n + 2) =>
      A (Fin.cons (α := fun _ => Bool) a σ i) (Fin.snoc (α := fun _ => Bool) σ b i))]
    simp only [Fin.cons_zero, Fin.snoc_apply_zero, Fin.cons_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    · exact congrArg (fun f : Fin (n + 1) → Bool => f i) (Fin.cons_self_tail σ)
    · change Fin.snoc (α := fun _ => Bool) (Fin.tail σ) b i =
        Fin.snoc (α := fun _ => Bool) σ b i.succ
      induction i using Fin.lastCases with
      | last => simp
      | cast j => simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.tail]

private lemma periodic_next (n : ℕ) (σ : Fin n → Bool) (a : Bool) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => Bool) σ a i = Fin.cons (α := fun _ => Bool) a σ (i + 1) := by
  induction i using Fin.lastCases with
  | last => simp
  | cast j =>
    rw [Fin.snoc_castSucc]
    have hj : j.castSucc + 1 = j.succ := by
      apply Fin.ext
      simp
    rw [hj, Fin.cons_succ]

private lemma trace_cycle (A : Matrix Bool Bool ℂ) (n : ℕ) :
    (∑ σ : Fin (n + 1) → Bool, ∏ i : Fin (n + 1), A (σ i) (σ (i + 1))) =
      Matrix.trace (A ^ (n + 1)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  have hp (a : Bool) (σ : Fin n → Bool) :
      (∏ i : Fin (n + 1), A (Fin.cons (α := fun _ => Bool) a σ i)
        (Fin.cons (α := fun _ => Bool) a σ (i + 1))) =
        pathWeight A n a a σ := by
    rw [path_product]
    simp only [periodic_next]
  simp_rw [hp, path_sum]
  rfl

/-- At real dimensionless field, the complex Gibbs sum agrees with the existing real
periodic-chain partition function at inverse temperature one. -/
lemma partition_real (N : ℕ) [NeZero N] (K H : ℝ) :
    partition N K (H : ℂ) = (chainZ N K 1 H : ℂ) := by
  unfold partition chainZ
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Complex.ofReal_exp]
  congr 1
  simp only [chainEnergy, zero_mul, sub_zero, Complex.ofReal_one,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub]
  ring

/-- Restore the physical inverse temperature, coupling and real magnetic field:
`K = β J` and `h = β H` give the existing real Gibbs partition function. -/
lemma partition_rescaled (N : ℕ) [NeZero N] (β J H : ℝ) :
    partition N (β * J) ((β * H : ℝ) : ℂ) = (chainZ N J β H : ℂ) := by
  unfold partition chainZ
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Complex.ofReal_exp]
  congr 1
  simp only [chainEnergy, zero_mul, sub_zero, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_sub]
  ring

/-- Complex conjugation of the actual finite Gibbs sum conjugates the magnetic field. -/
lemma partition_conj (N : ℕ) [NeZero N] (K : ℝ) (h : ℂ) :
    (starRingEnd ℂ) (partition N K h) = partition N K ((starRingEnd ℂ) h) := by
  simp only [partition, map_sum, ← Complex.exp_conj, map_add, map_neg, map_mul,
    Complex.conj_ofReal]

private lemma gibbs_product (N : ℕ) [NeZero N] (K : ℝ) (h : ℂ)
    (σ : StatMech.ConfigSpace (ZMod N)) :
    Complex.exp (-(chainEnergy N K 0 σ : ℂ) +
      h * (∑ i : ZMod N, StatMech.Ising.spin σ i : ℝ)) =
      ∏ i : ZMod N, transfer K h (σ i) (σ (i + 1)) := by
  have hshift : (∑ i : ZMod N, (StatMech.Ising.spin σ (i + 1) : ℂ)) =
      ∑ i : ZMod N, (StatMech.Ising.spin σ i : ℂ) :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ (fun _ => rfl)
  change Complex.exp _ = ∏ i : ZMod N, Complex.exp
    ((K : ℂ) * (StatMech.Ising.spin σ i : ℝ) *
      (StatMech.Ising.spin σ (i + 1) : ℝ) +
      h * ((StatMech.Ising.spin σ i : ℝ) +
        (StatMech.Ising.spin σ (i + 1) : ℝ)) / 2)
  rw [← Complex.exp_sum]
  congr 1
  simp only [chainEnergy, zero_mul, sub_zero, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.sum_add_distrib]
  simp_rw [mul_assoc]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_div]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [hshift]
  ring

/-- **The finite-chain transfer-matrix identity** for the actual complex-field Gibbs sum.
It includes the one-site self-bond and two-site repeated bond.

Source: [A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and
large-deviation statistics of the magnetization in the Ising model* (§II.C, (18)–(19),
p. 4)][deger2020isingLeeYang]. -/
theorem partition_eq_trace (N : ℕ) [NeZero N] (K : ℝ) (h : ℂ) :
    partition N K h = Matrix.trace (transfer K h ^ N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp_rw [partition, gibbs_product]
  exact trace_cycle (transfer K h) n

lemma transfer_imaginary (K θ : ℝ) :
    transfer K ((θ : ℂ) * Complex.I) =
      (Real.exp K : ℂ) • reducedTransfer (Real.exp (-2 * K)) θ := by
  funext b b'
  fin_cases b <;> fin_cases b' <;>
    simp [transfer, reducedTransfer, StatMech.Ising.spin, Complex.ofReal_exp,
      ← Complex.exp_add] <;> congr 1 <;> ring

/-- The imaginary-field Gibbs sum, after extracting the nonzero bond factor. -/
lemma partition_imaginary (N : ℕ) [NeZero N] (K θ : ℝ) :
    partition N K ((θ : ℂ) * Complex.I) =
      (Real.exp K : ℂ) ^ N *
        Matrix.trace (reducedTransfer (Real.exp (-2 * K)) θ ^ N) := by
  rw [partition_eq_trace, transfer_imaginary, smul_pow, Matrix.trace_smul]
  rfl

private lemma bool_quadratic (A : Matrix Bool Bool ℂ) (u v : ℂ)
    (ht : Matrix.trace A = u + v)
    (hd : u * v = A false false * A true true - A false true * A true false) :
    A ^ 2 = (u + v) • A - (u * v) • (1 : Matrix Bool Bool ℂ) := by
  have ht' : A true true + A false false = u + v := by
    simpa [Matrix.trace, Fintype.sum_bool] using ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, ht'.symm, hd] <;> ring

private lemma trace_powers (A : Matrix Bool Bool ℂ) (u v : ℂ)
    (htr : Matrix.trace A = u + v)
    (hq : A ^ 2 = (u + v) • A - (u * v) • (1 : Matrix Bool Bool ℂ)) (n : ℕ) :
    Matrix.trace (A ^ n) = u ^ n + v ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [Matrix.trace]
  | one => simpa using htr
  | more n hn hn1 =>
    have hrec : A ^ (n + 2) = (u + v) • A ^ (n + 1) - (u * v) • A ^ n := by
      rw [pow_add, hq, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one,
        ← pow_succ]
    rw [hrec, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hn1, hn]
    simp only [smul_eq_mul, pow_succ]
    ring

private lemma exp_pair (u : ℝ) :
    Complex.exp ((u : ℂ) * Complex.I) + Complex.exp (-(u : ℂ) * Complex.I) =
      2 * (Real.cos u : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

private lemma reduced_trace (t θ : ℝ) :
    Matrix.trace (reducedTransfer t θ) = 2 * (Real.cos θ : ℂ) := by
  simpa [Matrix.trace, Fintype.sum_bool, reducedTransfer, StatMech.Ising.spin] using
    exp_pair θ

private lemma reduced_det (t θ : ℝ) :
    reducedTransfer t θ false false * reducedTransfer t θ true true -
      reducedTransfer t θ false true * reducedTransfer t θ true false = 1 - (t : ℂ) ^ 2 := by
  simp [reducedTransfer, StatMech.Ising.spin, ← Complex.exp_add]
  ring

private lemma pair_powers (a u : ℝ) (N : ℕ) :
    ((a : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) ^ N +
      ((a : ℂ) * Complex.exp (-(u : ℂ) * Complex.I)) ^ N =
      2 * (a : ℂ) ^ N * (Real.cos ((N : ℝ) * u) : ℂ) := by
  rw [mul_pow, mul_pow, ← mul_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hpos : (N : ℂ) * ((u : ℂ) * Complex.I) =
      (((N : ℝ) * u : ℝ) : ℂ) * Complex.I := by simp; ring
  have hneg : (N : ℂ) * (-(u : ℂ) * Complex.I) =
      -(((N : ℝ) * u : ℝ) : ℂ) * Complex.I := by simp; ring
  rw [hpos, hneg, exp_pair]
  ring

/-- The exact trace formula in the oscillatory regime of the imaginary-field chain. -/
lemma reduced_trace_powers (a t θ u : ℝ) (hdet : a ^ 2 = 1 - t ^ 2)
    (hcos : Real.cos θ = a * Real.cos u) (N : ℕ) :
    Matrix.trace (reducedTransfer t θ ^ N) =
      2 * (a : ℂ) ^ N * (Real.cos ((N : ℝ) * u) : ℂ) := by
  let r : ℂ := (a : ℂ) * Complex.exp ((u : ℂ) * Complex.I)
  let q : ℂ := (a : ℂ) * Complex.exp (-(u : ℂ) * Complex.I)
  have htr : Matrix.trace (reducedTransfer t θ) = r + q := by
    rw [reduced_trace]
    simp only [r, q, ← mul_add, exp_pair, hcos, Complex.ofReal_mul]
    ring
  have hd : r * q = reducedTransfer t θ false false * reducedTransfer t θ true true -
      reducedTransfer t θ false true * reducedTransfer t θ true false := by
    rw [reduced_det]
    simp only [r, q]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    have hz : (u : ℂ) * Complex.I + -(u : ℂ) * Complex.I = 0 := by ring
    rw [hz, Complex.exp_zero, mul_one]
    have hc : (a : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by
      exact_mod_cast hdet
    simpa [pow_two] using hc
  rw [trace_powers _ _ _ htr (bool_quadratic _ _ _ htr hd) N]
  exact pair_powers a u N

/-! ## B. Finite-chain zero angles and the Lee–Yang edge -/

/-- The radius `sqrt (1 - exp (-4K))` appearing in the exact chain zero formula. -/
noncomputable def radius (K : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-4 * K))

/-- The phase of the `k`-th finite-chain zero for a positive chain length `N`. -/
noncomputable def zeroPhase (N k : ℕ) : ℝ := Real.pi * (2 * (k : ℝ) + 1) / (2 * N)

/-- The imaginary magnetic-field angle of the `k`-th exact finite-chain zero.
For `K = 0`, all these angles coincide at `π / 2`.

Source: [A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and
large-deviation statistics of the magnetization in the Ising model* (§II.C, (24),
p. 4)][deger2020isingLeeYang]. -/
noncomputable def zeroAngle (K : ℝ) (N k : ℕ) : ℝ :=
  Real.arccos (radius K * Real.cos (zeroPhase N k))

/-- The positive imaginary-field Lee–Yang edge of the ferromagnetic chain (`K ≥ 0`),
`arcsin (exp (-2K))`.

Source: [A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and
large-deviation statistics of the magnetization in the Ising model* (§II.C, (25),
p. 4)][deger2020isingLeeYang]. -/
noncomputable def edge (K : ℝ) : ℝ := Real.arcsin (Real.exp (-2 * K))

lemma radius_nonneg (K : ℝ) : 0 ≤ radius K := Real.sqrt_nonneg _

lemma radius_le_one (K : ℝ) : radius K ≤ 1 := by
  unfold radius
  apply (Real.sqrt_le_one).2
  linarith [Real.exp_pos (-4 * K)]

lemma radius_sq (K : ℝ) (hK : 0 ≤ K) :
    radius K ^ 2 = 1 - Real.exp (-2 * K) ^ 2 := by
  have he : Real.exp (-4 * K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpow : Real.exp (-2 * K) ^ 2 = Real.exp (-4 * K) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow, radius, Real.sq_sqrt (by linarith)]

lemma zeroAngle_cos (K : ℝ) (N k : ℕ) :
    Real.cos (zeroAngle K N k) = radius K * Real.cos (zeroPhase N k) := by
  apply Real.cos_arccos
  · have hlo := Real.neg_one_le_cos (zeroPhase N k)
    have := mul_le_mul_of_nonneg_left hlo (radius_nonneg K)
    nlinarith [radius_nonneg K, radius_le_one K]
  · exact (mul_le_mul_of_nonneg_left (Real.cos_le_one _) (radius_nonneg K)).trans
      (by simpa using radius_le_one K)

lemma zeroPhase_cos (N k : ℕ) [NeZero N] :
    Real.cos ((N : ℝ) * zeroPhase N k) = 0 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hp : (N : ℝ) * zeroPhase N k = Real.pi / 2 + (k : ℝ) * Real.pi := by
    unfold zeroPhase
    field_simp
    ring
  rw [hp, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]

/-- **The exact finite-chain Lee–Yang zero** at `h = i θ_k`, for every `N > 0` and
`K ≥ 0`. At zero coupling the angles coincide, and the proof includes this degeneracy.

Source: [A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and
large-deviation statistics of the magnetization in the Ising model* (§II.C, (24),
p. 4)][deger2020isingLeeYang].
The source assumes K > 0. The degenerate case K = 0 is derived here. -/
theorem partition_zeroAngle (N : ℕ) [NeZero N] (K : ℝ) (hK : 0 ≤ K) (k : ℕ) :
    partition N K ((zeroAngle K N k : ℂ) * Complex.I) = 0 := by
  rw [partition_imaginary, reduced_trace_powers (radius K) (Real.exp (-2 * K))
    (zeroAngle K N k) (zeroPhase N k) (radius_sq K hK) (zeroAngle_cos K N k) N,
    zeroPhase_cos]
  simp

/-- **The negative finite-chain Lee–Yang zero** at h = −i θ_k for N > 0 and K ≥ 0,
paired with the positive one by complex conjugation of the actual Gibbs sum.

Source: [A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and
large-deviation statistics of the magnetization in the Ising model* (§II.C, (24),
p. 4)][deger2020isingLeeYang].
The source assumes K > 0. The degenerate case K = 0 is derived here. -/
theorem partition_zeroAngle_neg (N : ℕ) [NeZero N] (K : ℝ) (hK : 0 ≤ K) (k : ℕ) :
    partition N K (-((zeroAngle K N k : ℂ) * Complex.I)) = 0 := by
  have hz := congrArg (starRingEnd ℂ) (partition_zeroAngle N K hK k)
  rw [partition_conj] at hz
  simpa only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, map_zero] using hz

/-- The edge is strictly positive at every finite real coupling. -/
lemma edge_pos (K : ℝ) : 0 < edge K := Real.arcsin_pos.mpr (Real.exp_pos _)

lemma edge_eq_arccos_radius (K : ℝ) : edge K = Real.arccos (radius K) := by
  rw [edge, Real.arcsin_eq_arccos (Real.exp_pos _).le]
  congr 2
  rw [← Real.exp_nat_mul]
  congr 1
  ring_nf

/-- Every displayed zero lies beyond the positive Lee–Yang edge. -/
lemma edge_le_zeroAngle (K : ℝ) (N k : ℕ) : edge K ≤ zeroAngle K N k := by
  rw [edge_eq_arccos_radius]
  apply Real.arccos_le_arccos
  simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (zeroPhase N k))
    (radius_nonneg K)

/-- **The leading finite-chain zero tends to the Lee–Yang edge** as the chain length
increases through `n + 1`. For K ≥ 0, `partition_zeroAngle` identifies these as actual Gibbs zeros.
For K < 0, the radius is clamped to zero and both angles and edge equal π/2.

Source: [A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and
large-deviation statistics of the magnetization in the Ising model* (§II.C, (24)–(25),
p. 4)][deger2020isingLeeYang].
The source assumes K > 0. The cases K ≤ 0, including the clamped-radius limit,
are derived here. -/
theorem leading_zero_tendsto (K : ℝ) :
    Tendsto (fun n : ℕ => zeroAngle K (n + 1) 0) atTop (𝓝 (edge K)) := by
  have hphase : Tendsto (fun n : ℕ => zeroPhase (n + 1) 0) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := Real.pi / 2)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1
    · ext n
      simp [zeroPhase]
      field_simp
    · simp
  have hc := Real.continuous_cos.continuousAt.tendsto.comp hphase
  have hr := (tendsto_const_nhds (x := radius K)).mul hc
  have ha := Real.continuous_arccos.continuousAt.tendsto.comp hr
  simpa [zeroAngle, Real.cos_zero, edge_eq_arccos_radius, Function.comp_def] using ha

lemma cos_edge (K : ℝ) : Real.cos (edge K) = radius K := by
  rw [edge_eq_arccos_radius]
  exact Real.cos_arccos (by linarith [radius_nonneg K]) (radius_le_one K)

/-- **The Lee–Yang angular gap**: the actual finite Gibbs sum has no zero at
imaginary fields strictly between the two edges, for every `N > 0` and `K ≥ 0`.

Source: [A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and
large-deviation statistics of the magnetization in the Ising model* (§II.C, (20),
(24)–(25), p. 4)][deger2020isingLeeYang].
The finite-volume zero-free interval is derived here from the eigenvalues (20)
and zeros (24); the edge is (25). The source assumes K > 0, and the case K = 0
is also derived here. -/
theorem partition_ne_zero_of_lt_edge (N : ℕ) [NeZero N] (K θ : ℝ) (hK : 0 ≤ K)
    (hθ : |θ| < edge K) : partition N K ((θ : ℂ) * Complex.I) ≠ 0 := by
  have hcos : radius K < Real.cos θ := by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ)
      ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])) hθ
    change Real.cos (edge K) < Real.cos |θ| at hc
    rw [cos_edge, Real.cos_abs] at hc
    exact hc
  have hcpos : 0 < Real.cos θ := lt_of_le_of_lt (radius_nonneg K) hcos
  let s := Real.sqrt (Real.cos θ ^ 2 - radius K ^ 2)
  have hsnonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = Real.cos θ ^ 2 - radius K ^ 2 :=
    Real.sq_sqrt (by nlinarith [radius_nonneg K])
  let u := Real.cos θ + s
  let v := Real.cos θ - s
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; nlinarith [radius_nonneg K]
  have htr : Matrix.trace (reducedTransfer (Real.exp (-2 * K)) θ) =
      (u : ℂ) + (v : ℂ) := by
    rw [reduced_trace]
    simp only [u, v, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  have hdreal : u * v = 1 - Real.exp (-2 * K) ^ 2 := by
    dsimp [u, v]
    nlinarith [radius_sq K hK]
  have hd : (u : ℂ) * (v : ℂ) =
      reducedTransfer (Real.exp (-2 * K)) θ false false *
        reducedTransfer (Real.exp (-2 * K)) θ true true -
      reducedTransfer (Real.exp (-2 * K)) θ false true *
        reducedTransfer (Real.exp (-2 * K)) θ true false := by
    rw [reduced_det]
    exact_mod_cast hdreal
  rw [partition_imaginary, trace_powers _ _ _ htr (bool_quadratic _ _ _ htr hd) N]
  apply mul_ne_zero
  · exact pow_ne_zero N (by exact_mod_cast (Real.exp_pos K).ne')
  · have hp : 0 < u ^ N + v ^ N :=
      add_pos_of_pos_of_nonneg (pow_pos hu N) (pow_nonneg hv N)
    exact_mod_cast hp.ne'

lemma zeroPhase_first_pos (N : ℕ) [NeZero N] : 0 < zeroPhase N 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold zeroPhase
  positivity

lemma zeroPhase_first_le_pi_div_two (N : ℕ) [NeZero N] :
    zeroPhase N 0 ≤ Real.pi / 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hpos : (0 : ℝ) < 2 * N := by positivity
  simp only [zeroPhase, Nat.cast_zero, mul_zero, zero_add, mul_one]
  apply (div_le_iff₀ hpos).mpr
  nlinarith [Real.pi_pos]

lemma zeroAngle_first_le_pi_div_two (K : ℝ) (N : ℕ) [NeZero N] :
    zeroAngle K N 0 ≤ Real.pi / 2 := by
  apply Real.arccos_le_pi_div_two.mpr
  apply mul_nonneg (radius_nonneg K)
  apply Real.cos_nonneg_of_mem_Icc
  exact ⟨by linarith [zeroPhase_first_pos N, Real.pi_pos],
    zeroPhase_first_le_pi_div_two N⟩

/-- **The first finite-chain zero is the closest imaginary-field zero to the origin**:
there is no Gibbs zero at a smaller absolute imaginary field, for `N > 0` and `K ≥ 0`.
Together with `partition_zeroAngle`, this proves the claimed minimality.

Source: [A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and
large-deviation statistics of the magnetization in the Ising model* (§II.C, (20) and
(24), p. 4)][deger2020isingLeeYang].
First-zero minimality is derived here from (20) and (24). The source assumes
K > 0, and the degenerate case K = 0 is also derived here. -/
theorem partition_ne_zero_before_first_zero (N : ℕ) [NeZero N] (K θ : ℝ) (hK : 0 ≤ K)
    (hθ : |θ| < zeroAngle K N 0) : partition N K ((θ : ℂ) * Complex.I) ≠ 0 := by
  by_cases hk : K = 0
  · subst K
    apply partition_ne_zero_of_lt_edge N 0 θ le_rfl
    simpa [zeroAngle, radius, edge] using hθ
  have hkpos : 0 < K := lt_of_le_of_ne hK (fun h => hk h.symm)
  have ha : 0 < radius K := by
    apply Real.sqrt_pos.mpr
    have := Real.exp_lt_one_iff.mpr (show -4 * K < 0 by linarith)
    linarith
  by_cases hgap : |θ| < edge K
  · exact partition_ne_zero_of_lt_edge N K θ hK hgap
  have hge : edge K ≤ |θ| := le_of_not_gt hgap
  have hhalf := zeroAngle_first_le_pi_div_two K N
  have hcos_le : Real.cos θ ≤ radius K := by
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (edge_pos K).le
      (show |θ| ≤ Real.pi by linarith [Real.pi_pos]) hge
    change Real.cos |θ| ≤ Real.cos (edge K) at hc
    simpa [Real.cos_abs, cos_edge] using hc
  have hcos_gt : radius K * Real.cos (zeroPhase N 0) < Real.cos θ := by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ)
      (show zeroAngle K N 0 ≤ Real.pi by linarith [Real.pi_pos]) hθ
    simpa [zeroAngle_cos, Real.cos_abs] using hc
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp (hθ.trans_le hhalf))
  let u := Real.arccos (Real.cos θ / radius K)
  have hratio_le : Real.cos θ / radius K ≤ 1 := (div_le_one ha).mpr hcos_le
  have hratio_nonneg : 0 ≤ Real.cos θ / radius K := div_nonneg hcos_pos.le ha.le
  have hratio_gt : Real.cos (zeroPhase N 0) < Real.cos θ / radius K := by
    apply (lt_div_iff₀ ha).mpr
    nlinarith
  have hu : u < zeroPhase N 0 := by
    have hc := Real.arccos_lt_arccos (Real.neg_one_le_cos _) hratio_gt hratio_le
    rw [Real.arccos_cos (zeroPhase_first_pos N).le
      ((zeroPhase_first_le_pi_div_two N).trans (by linarith [Real.pi_pos]))] at hc
    exact hc
  have hcos_u : Real.cos u = Real.cos θ / radius K :=
    Real.cos_arccos (by linarith) hratio_le
  have hrel : Real.cos θ = radius K * Real.cos u := by
    rw [hcos_u]
    field_simp
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hph : (N : ℝ) * zeroPhase N 0 = Real.pi / 2 := by
    unfold zeroPhase
    simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
    field_simp
  have hup : (N : ℝ) * u < Real.pi / 2 := by
    have := mul_lt_mul_of_pos_left hu hN
    rwa [hph] at this
  have hcp : 0 < Real.cos ((N : ℝ) * u) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.arccos_nonneg (Real.cos θ / radius K), Real.pi_pos], hup⟩
  rw [partition_imaginary, reduced_trace_powers (radius K) (Real.exp (-2 * K)) θ u
    (radius_sq K hK) hrel N]
  apply mul_ne_zero
  · exact pow_ne_zero N (by exact_mod_cast (Real.exp_pos K).ne')
  · exact mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero N (by exact_mod_cast ha.ne'))) (by exact_mod_cast hcp.ne')

/-- **The zero-temperature Lee–Yang edge limit**: the positive edge tends to zero as
the dimensionless coupling tends to infinity. At fixed positive physical coupling,
this is the zero-temperature limit.

Source: [A. Deger, F. Brange and C. Flindt, *Lee-Yang theory, high cumulants, and
large-deviation statistics of the magnetization in the Ising model* (§II.C, (25) and
following paragraph, p. 4)][deger2020isingLeeYang]. -/
theorem edge_tendsto_zero : Tendsto edge atTop (𝓝 0) := by
  have hlin : Tendsto (fun K : ℝ => -2 * K) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).2 tendsto_id
  have he := Real.tendsto_exp_atBot.comp hlin
  have ha := Real.continuous_arcsin.continuousAt.tendsto.comp he
  change Tendsto (fun K : ℝ => Real.arcsin (Real.exp (-2 * K))) atTop (𝓝 0)
  simpa only [Function.comp_def, Real.arcsin_zero] using ha

end PhyslibExt.CondensedMatter.IsingChainLeeYang
