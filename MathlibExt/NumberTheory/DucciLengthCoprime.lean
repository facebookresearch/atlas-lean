/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DucciSequence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Length one for Ducci sequences at coprime modulus and even length

For a positive even tuple length and positive modulus `m`, the Ducci image is the
alternating-sum-zero subgroup. When the length is coprime to `m`, the Ducci map is
injective on this finite image, so the first image is periodic. For `m ≥ 2`, the
basic tuple lies outside the image and its preperiod is exactly one.
Source: Lewis and Tefft, INTEGERS 26 (2026), Article A17, Theorem 1(1).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DucciWanted

open Fin.NatCast

private noncomputable def alternatingSum (m n : ℕ) (x : Fin n → ZMod m) : ZMod m :=
  ∑ i : Fin n, (-1 : ZMod m) ^ i.val * x i

private theorem ducci_kernel_alternating {m n : ℕ} [NeZero n]
    (x y : Fin n → ZMod m) (h : ducciMap m n x = ducciMap m n y) (k : ℕ) :
    x (k : Fin n) - y (k : Fin n) = (-1 : ZMod m) ^ k * (x 0 - y 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := congrFun h (k : Fin n)
    change x (k : Fin n) + x ((k : Fin n) + 1) =
      y (k : Fin n) + y ((k : Fin n) + 1) at hh
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    linear_combination hh - ih

private theorem ducci_injective_on_image {m n : ℕ} [NeZero n] (hn : Even n)
    (hnm : Nat.Coprime n m) {x y : Fin n → ZMod m}
    (hx : x ∈ Set.range (ducciMap m n)) (hy : y ∈ Set.range (ducciMap m n))
    (hxy : ducciMap m n x = ducciMap m n y) : x = y := by
  have hzero (z : Fin n → ZMod m) (hz : z ∈ Set.range (ducciMap m n)) :
      alternatingSum m n z = 0 := by
    obtain ⟨a, rfl⟩ := hz
    exact (ducci_pred_iff m n hn _).mp ⟨a, fun _ => rfl⟩
  have hker (i : Fin n) : x i - y i = (-1 : ZMod m) ^ i.val * (x 0 - y 0) := by
    simpa only [Fin.cast_val_eq_self] using ducci_kernel_alternating x y hxy i.val
  have hsum : (∑ i : Fin n, (-1 : ZMod m) ^ i.val * (x i - y i)) = 0 := by
    have hh : alternatingSum m n x - alternatingSum m n y = 0 := by
      rw [hzero x hx, hzero y hy, sub_self]
    simpa only [alternatingSum, mul_sub, Finset.sum_sub_distrib] using hh
  have hmult : (n : ZMod m) * (x 0 - y 0) = 0 := by
    calc
      _ = ∑ _i : Fin n, (x 0 - y 0) := by simp [nsmul_eq_mul, mul_sub]
      _ = ∑ i : Fin n, (-1 : ZMod m) ^ i.val * (x i - y i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hker i, ← mul_assoc, ← mul_pow]
        simp
      _ = 0 := hsum
  have hbase : x 0 - y 0 = 0 := by
    apply ((ZMod.isUnit_iff_coprime n m).mpr hnm).mul_left_cancel
    simpa only [mul_zero] using hmult
  funext i
  apply sub_eq_zero.mp
  rw [hker i, hbase, mul_zero]

/-- **Theorem 1 (1)**: for even `n` and `m ≥ 2` with
`gcd(n, m) = 1`, `L_m(n) = 1`.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
INTEGERS 26 (2026), Article A17, Theorem 1, part 1 (`integers-2026-A17-thm-1`). The
hypothesis `m ≥ 2` is added: for `m = 1` the basic tuple
is `0`, already in its cycle, so `L_1(n) = 0`. -/
theorem ducciMaxLength_eq_one_of_coprime (m n : ℕ) [NeZero m] [NeZero n] (hn : Even n)
    (hm : 2 ≤ m) (hnm : Nat.Coprime n m) :
    ducciMaxLength m n = 1 := by
  let D := ducciMap m n
  let V := Set.range D
  let f : V → V := fun x => ⟨D x.val, ⟨x.val, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact ducci_injective_on_image hn hnm x.property y.property (congrArg Subtype.val h)
  let x₀ : V := ⟨D (ducciBasic m n), ⟨ducciBasic m n, rfl⟩⟩
  obtain ⟨β, hβ, hcycle⟩ := Function.mem_periodicPts.mp (hinj.mem_periodicPts x₀)
  have hi (k : ℕ) (x : V) : (f^[k] x).val = D^[k] x.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have hreturn : D^[1 + β] (ducciBasic m n) = D^[1] (ducciBasic m n) := by
    have hh := congrArg Subtype.val hcycle
    change (f^[β] x₀).val = x₀.val at hh
    rw [hi] at hh
    rw [Nat.add_comm 1 β, Function.iterate_add_apply]
    exact hh
  have hupper : ducciMaxLength m n ≤ 1 := ducciMaxLength_le hβ hreturn
  have hnonempty : {a | ∃ b : ℕ, 1 ≤ b ∧
      D^[a + b] (ducciBasic m n) = D^[a] (ducciBasic m n)}.Nonempty :=
    ⟨1, β, hβ, hreturn⟩
  have hmem := Nat.sInf_mem hnonempty
  change ∃ b : ℕ, 1 ≤ b ∧ D^[ducciMaxLength m n + b] (ducciBasic m n) =
    D^[ducciMaxLength m n] (ducciBasic m n) at hmem
  have hbasic : alternatingSum m n (ducciBasic m n) ≠ 0 := by
    have : Fact (1 < m) := ⟨hm⟩
    let last : Fin n := ⟨n - 1, by have := NeZero.pos n; omega⟩
    have he (i : Fin n) : i.val = n - 1 ↔ i = last := by
      constructor
      · intro hi
        exact Fin.ext hi
      · intro hi
        exact congrArg Fin.val hi
    simp only [alternatingSum, ducciBasic, mul_ite, mul_one, mul_zero, he,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (isUnit_neg_one.pow _).ne_zero
  refine le_antisymm hupper (Nat.one_le_iff_ne_zero.mpr ?_)
  intro hlen
  obtain ⟨b, hb, hh⟩ := hmem
  rw [hlen, zero_add, Function.iterate_zero_apply] at hh
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have hrange : ducciBasic m n ∈ Set.range D := by
    refine ⟨D^[k] (ducciBasic m n), ?_⟩
    simpa only [Function.iterate_succ_apply'] using hh
  have hz : alternatingSum m n (ducciBasic m n) = 0 := by
    obtain ⟨a, ha⟩ := hrange
    exact (ducci_pred_iff m n hn _).mp ⟨a, fun i => congrFun ha i⟩
  exact hbasic hz

end MathlibExt.NumberTheory.DucciWanted
