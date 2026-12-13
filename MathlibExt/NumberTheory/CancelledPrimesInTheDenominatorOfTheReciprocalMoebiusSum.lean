/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Prime cancellations in finite reciprocal Möbius sums -/

namespace MetaMathlibExt
open Finset ArithmeticFunction
private def pref {R : Type} [AddCommMonoid R] (f : ℕ → R) (x : ℕ) :=
  ∑ d ∈ Icc 1 x, f d

private def go {R : Type} [Add R] (f : ℕ → R) (x : ℕ) (v : R) : ℕ → List R
  | 0 => []
  | k + 1 => v :: go f (x + 1) (v + f (x + 1)) k

private theorem walk {R : Type} [AddCommMonoid R] (f : ℕ → R) (x k : ℕ) :
    go f x (pref f x) k = (List.range' x k).map (pref f) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [go, List.range'_succ, List.map_cons,
      show pref f x + f (x + 1) = pref f (x + 1) from (sum_Icc_succ_top (by omega) f).symm,
      ih]

private def cache {R : Type} [AddCommMonoid R] (f : ℕ → R) (bound : ℕ) :=
  (go f 0 0 (bound + 1)).toArray

private theorem atCache {R : Type} [AddCommMonoid R] (f : ℕ → R) {b n : ℕ} (hn : n ≤ b) :
    (cache f b)[n]?.getD 0 = pref f n := by
  have eq : pref f 0 = 0 := by simp [pref]
  unfold cache; rw [← eq, walk];
  simp [List.getElem?_map, List.getElem?_range' (by omega : n < b + 1)]

private def W (n : ℕ) : ℚ :=
  (moebius n : ℚ) / n

private def den (n : ℕ) :=
  (pref W n).den

private def vd (n : ℕ) :=
  if n ≤ 400 then ((cache W 400)[n]?.getD 0).den else den n

private theorem dne : vd = den := by
  funext n; unfold vd; split_ifs with h
  · exact congrArg Rat.den (atCache _ h)
  · rfl

private def lost (D : ℕ → ℕ) (n : ℕ) :=
  n.primesLE.filter fun p ↦ ¬p ∣ D n

private def residue (n p : ℕ) : ZMod p :=
  ∑ k ∈ (Icc 1 (n / p)).filter (fun k ↦ ¬p ∣ k), (moebius k : ZMod p) * (k : ZMod p)⁻¹

private def slots (D : ℕ → ℕ) :=
  (Icc 1 400).biUnion (lost D)

private def Ptest (D : ℕ → ℕ) :=
  (∀ n ∈ Icc 1 400,
      D n ∣ (∏ p ∈ n.primesLE, p) ∧ ∀ p ∈ n.primesLE, (¬p ∣ D n ↔ residue n p = 0)) ∧
    (slots D).max = 23 ∧
      (Icc 1 400).filter (fun n ↦ 23 ∈ lost D n) = Icc 299 321 ∧
        (∀ i : Fin 6,
            ((Icc 1 400).filter (fun n ↦ (![2, 3, 5, 7, 11, 13] i : ℕ) ∈ lost D n)).card =
              ![192, 141, 70, 56, 22, 0] i) ∧
          (∀ n ∈ Icc 1 400, (lost D n).card ≤ 4) ∧
            (Icc 1 400).filter (fun n ↦ (lost D n).card = 4) =
                { 202, 203, 204, 303, 304, 305, 306, 307, 308 } ∧
              lost D 400 = ∅

private theorem census : Ptest vd := by unfold Ptest slots lost; decide +kernel

/-- **Cancelled primes in the denominator of the reciprocal Möbius sum**

For $1\le N\le400$ let $D_N$ be the reduced denominator of $m(N)=\sum_{k=1}^N\mu(k)/k$.
It divides $\prod_{p\le N}p$. For each prime $p\le N$, $p$ cancels precisely when
$\sum_{1\le k\le N/p,\ p\nmid k}\mu(k)k^{-1}=0$ in $\mathbb F_p$. The largest cancelled prime
is 23, and it cancels exactly at $299\le N\le321$. There $\lfloor N/23\rfloor=13$ and
$m(13)=-2323/30030$. The primes $2,3,5,7,11,13$ cancel at $192,141,70,56,22,0$ endpoints
respectively. Four primes cancel exactly at $202,203,204,303,304,305,306,307,308$;
no endpoint loses more, and none cancels at 400. A prime is counted only once $p\le N$.

Source: Olivier Ramaré, [A Moebius sum](https://arxiv.org/pdf/2308.07632#page=1),
p. 1, (2) with $q=1$. The residue test and the denominator counts are finite deductions. -/
public theorem cancelled_primes_in_the_denominator_of_the_reciprocal_moebius_sum :
    let m (n : ℕ) := ∑ k ∈ Icc 1 n, (moebius k : ℚ) / k
    let D (n : ℕ) := (m n).den
    let r (n p : ℕ) : ZMod p :=
      ∑ k ∈ (Icc 1 (n / p)).filter (fun k ↦ ¬p ∣ k), (moebius k : ZMod p) * (k : ZMod p)⁻¹
    let test (d : ℕ → ℕ) :=
      let L (n : ℕ) := n.primesLE.filter fun p ↦ ¬p ∣ d n
      (∀ n ∈ Icc 1 400,
          d n ∣ (∏ p ∈ n.primesLE, p) ∧ ∀ p ∈ n.primesLE, (¬p ∣ d n ↔ r n p = 0)) ∧
        ((Icc 1 400).biUnion L).max = 23 ∧
          (Icc 1 400).filter (fun n ↦ 23 ∈ L n) = Icc 299 321 ∧
            (∀ i : Fin 6,
                ((Icc 1 400).filter (fun n ↦ (![2, 3, 5, 7, 11, 13] i : ℕ) ∈ L n)).card =
                  ![192, 141, 70, 56, 22, 0] i) ∧
              (∀ n ∈ Icc 1 400, (L n).card ≤ 4) ∧
                (Icc 1 400).filter (fun n ↦ (L n).card = 4) =
                    { 202, 203, 204, 303, 304, 305, 306, 307, 308 } ∧
                  L 400 = ∅
    test D ∧ m 13 = -2323 / 30030 := by
  intro m d r t; refine ⟨Eq.mp (congrArg Ptest dne) census, ?_⟩
  exact (by decide +kernel : pref W 13 = -2323 / 30030)

end MetaMathlibExt
