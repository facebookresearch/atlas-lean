/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Signs and size of the finite reciprocal Möbius sum -/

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

private def W (d : ℕ) : ℚ :=
  (moebius d : ℚ) / d

private def m :=
  pref W

private def M :=
  pref moebius

private def v (n : ℕ) :=
  if n ≤ 500 then (cache W 500)[n]?.getD 0 else m n

private def V (n : ℕ) :=
  if n ≤ 500 then (cache moebius 500)[n]?.getD 0 else M n

private theorem eqv : v = m := by
  funext n; unfold v; split_ifs with h
  · exact atCache _ h
  · rfl

private theorem eqV : V = M := by
  funext n; unfold V; split_ifs with h
  · exact atCache _ h
  · rfl

private def locs (f : ℕ → ℚ) : Finset ℕ :=
  (Icc 2 500).filter (fun n ↦ f n * f (n - 1) < 0)

private def opp (f : ℕ → ℚ) (g : ℕ → ℤ) :=
  (Icc 1 500).filter (fun n ↦ (g n : ℚ) * f n < 0)

private def ns : Fin 5 → ℕ :=
  ![5, 10, 20, 30, 50]

private def rs : Fin 5 → ℚ :=
  ![-1 / 30, 19 / 210, -81988 / 1616615, -65721449 / 2156564410,
    -12611493192339623 / 614889782588491410]

private def Checks (f : ℕ → ℚ) (g : ℕ → ℤ) :=
  ((Icc 1 500).filter (fun n ↦ f n > 0)).card = 250 ∧
    ((Icc 1 500).filter (fun n ↦ f n < 0)).card = 250 ∧
      (∀ n ∈ Icc 1 500, f n ≠ 0) ∧
        (locs f).card = 61 ∧
          (locs f).min = 5 ∧
            (locs f).max = 431 ∧
              (opp f g).card = 137 ∧
                (opp f g).min = 3 ∧
                  (opp f g).max = 430 ∧
                    (∀ i : Fin 5, f (ns i) = rs i) ∧
                      (∀ n ∈ Icc (20 : ℕ) 500,
                          (n : ℚ) * f n ^ 2 ≤ 221 * f 221 ^ 2 ∧
                            ((n : ℚ) * f n ^ 2 = 221 * f 221 ^ 2 ↔ n = 221)) ∧
                        221 * f 221 ^ 2 < 1 / 4

private theorem calcW : Checks v V := by unfold Checks locs opp; decide +kernel

private def prim (n : ℕ) :=
  ∏ p ∈ n.primesLE, p

private theorem clears {d n : ℕ} (hd : d ∈ Icc 1 n) (nz : moebius d ≠ 0) : d ∣ prim n := by
  rw [← Nat.prod_primeFactors_of_squarefree (moebius_ne_zero_iff_squarefree.mp nz)];
  apply prod_dvd_prod_of_subset
  intro p hp; obtain ⟨pp, dv, _⟩ := Nat.mem_primeFactors.mp hp;
  exact
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Icc.mp hd).1 dv).trans (mem_Icc.mp hd).2, pp⟩

private theorem scaled {n b : ℕ} (h : n ≤ b) :
    m n * (prim b : ℕ) = ((∑ d ∈ Icc 1 n, moebius d * (prim b / d : ℕ) : ℤ) : ℚ) := by
  unfold m pref; rw [sum_mul, Int.cast_sum]; apply sum_congr rfl; intro d hd;
  by_cases z : moebius d = 0
  · simp [W, z]
  · have d0 : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (mem_Icc.mp hd).1
    have e : prim b / d * d = prim b :=
      Nat.div_mul_cancel
        (clears (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans h⟩) z)
    have ee : ((prim b / d : ℕ) : ℚ) * d = prim b := by exact_mod_cast e
    change (moebius d : ℚ) / d * prim b = ((moebius d * ((prim b / d : ℕ) : ℤ) : ℤ) : ℚ)
    simp only [Int.cast_mul, Int.cast_natCast];
    calc
      _ = (moebius d : ℚ) / d * (((prim b / d : ℕ) : ℚ) * d) := by rw [ee]
      _ = _ := by field_simp

/-- **Signs of the reciprocal Möbius sum through five hundred**

For $m(N)=\sum_{d=1}^N\mu(d)/d$, exactly 250 of the first 500 values are positive and 250
negative. None is zero. There are 61 sign changes, first at 5 and last at 431. The strict
signs of $m(N)$ and $M(N)=\sum_{d=1}^N\mu(d)$ disagree 137 times, first at 3 and last at 430.
At $5,10,20,30,50$ the weighted sums are $-1/30,19/210,-81988/1616615,-65721449/2156564410$
and $-12611493192339623/614889782588491410$. On $20\le N\le500$, $Nm(N)^2$ attains its
unique maximum at 221, strictly less than $1/4$. For $K=\prod_{p\le500}p$ one has
$Km(N)=\sum_{d\le N}\mu(d)\lfloor K/d\rfloor$: every nonzero summand has squarefree index.

Source: Olivier Ramaré and Sebastian Zuniga-Alterman, [From explicit estimates for the primes to explicit estimates for the Möbius function – II](https://arxiv.org/pdf/2408.05969#page=2),
p. 2, (4) and Corollaries 1.2–1.3. The signs and comparisons use finite rational sums. -/
public theorem signs_of_the_reciprocal_moebius_sum_through_five_hundred :
    let f (n : ℕ) := ∑ d ∈ Icc 1 n, (moebius d : ℚ) / d
    let g (n : ℕ) := ∑ d ∈ Icc 1 n, moebius d
    let K := ∏ p ∈ (500 : ℕ).primesLE, p
    let test (f : ℕ → ℚ) (g : ℕ → ℤ) :=
      let flips := (Icc 2 500).filter fun n ↦ f n * f (n - 1) < 0
      let bad := (Icc 1 500).filter fun n : ℕ ↦ (g n : ℚ) * f n < 0
      ((Icc 1 500).filter (fun n ↦ f n > 0)).card = 250 ∧
        ((Icc 1 500).filter (fun n ↦ f n < 0)).card = 250 ∧
          (∀ n ∈ Icc 1 500, f n ≠ 0) ∧
            flips.card = 61 ∧
              flips.min = 5 ∧
                flips.max = 431 ∧
                  bad.card = 137 ∧
                    bad.min = 3 ∧
                      bad.max = 430 ∧
                        (∀ i : Fin 5,
                            f (![5, 10, 20, 30, 50] i) =
                              ![-1 / 30, 19 / 210, -81988 / 1616615, -65721449 / 2156564410,
                                  -12611493192339623 / 614889782588491410]
                                i) ∧
                          (∀ n ∈ Icc (20 : ℕ) 500,
                              (n : ℚ) * f n ^ 2 ≤ 221 * f 221 ^ 2 ∧
                                ((n : ℚ) * f n ^ 2 = 221 * f 221 ^ 2 ↔ n = 221)) ∧
                            221 * f 221 ^ 2 < 1 / 4
    test f g ∧
      ∀ n : ℕ, n ≤ 500 → f n * K = ((∑ d ∈ Icc 1 n, moebius d * (K / d : ℕ) : ℤ) : ℚ) := by
  intro f g k test; have eq : test = Checks := rfl
  rw [eq]; exact ⟨(eqv ▸ eqV ▸ calcW : Checks m M), fun _ hn ↦ scaled hn⟩

end MetaMathlibExt
