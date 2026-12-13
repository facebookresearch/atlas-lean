/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Sign excursions of the finite Mertens staircase -/

namespace MetaMathlibExt
open Finset ArithmeticFunction
set_option maxRecDepth 32768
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

private def check (l : List ℤ) :=
  let pts := l.zipIdx 1
  let hits (v : ℤ) := (pts.filter (fun a ↦ a.1 == v)).map Prod.snd
  let sign (a : ℤ) : ℤ := if 0 < a then 1 else if a < 0 then -1 else 0
  let trace :=
    (pts.foldl
            (fun (s : ℤ × ℕ × List (ℤ × ℕ × ℕ)) a ↦
              let c := sign a.1;
              let k := if c = s.1 then s.2.1 + 1 else 1
              (c, k, (c, k, a.2) :: s.2.2))
            (0, 0, [])).2.2.reverse
  let stops (c : ℤ) (k : ℕ) :=
    (trace.filter (fun a ↦ a.1 == c && decide (k ≤ a.2.1))).map fun a ↦
      (a.2.2 + 1 - a.2.1, a.2.2)
  (l.countP (· > 0), l.count 0, l.countP (· < 0)) = (3965, 406, 5629) ∧
    l.min? = some (-43) ∧
      l.max? = some 35 ∧
        hits (-43) = [9861, 9889] ∧
          hits 35 = [8511, 8512, 8554, 8557, 8561] ∧
            stops (-1) 973 = [(6197, 7169)] ∧
              stops 1 979 = [(8022, 9000)] ∧
                stops 0 4 =
                    [(422, 425), (1518, 1521), (1861, 1864), (2522, 2525), (3607, 3610),
                      (5191, 5194)] ∧
                  (∀ a ∈ pts, 33 ≤ a.2 → 199 * a.1 ^ 2 ≤ 64 * (a.2 : ℤ)) ∧
                    (pts.filter
                              (fun a ↦
                                decide (33 ≤ a.2 ∧ 199 * a.1 ^ 2 = 64 * (a.2 : ℤ)))).map
                          Prod.snd =
                        [199] ∧
                      [33, 100, 500, 1000, 5000, 10000].map (fun n : ℕ ↦ l[n - 1]?.getD 0) =
                        [-3, 1, -6, 2, 2, -23]

private def nums :=
  go moebius 1 1 10000

private theorem certified : check nums := by unfold check; decide +kernel

private theorem actual : check ((List.range' 1 10000).map (pref moebius)) := by
  have h : pref moebius 1 = 1 := by simp [pref]
  have e : nums = (List.range' 1 10000).map (pref moebius) := by
    unfold nums; rw [← h]
    exact walk _ _ _
  exact Eq.mp (congrArg check e) certified

/-- **Mertens sign excursions through ten thousand**

For $M(N)=\sum_{d=1}^N\mu(d)$ and integer $1\le N\le10000$ there are 3965 positive,
406 zero and 5629 negative values. The minimum $-43$ occurs only at $9861,9889$; the
maximum 35 only at $8511,8512,8554,8557,8561$. The longest positive and negative
runs are uniquely $[8022,9000]$ and $[6197,7169]$ and have lengths 979 and 973.
The longest zero runs have length 4 and start at $422,1518,1861,2522,3607,5191$.
On $33\le N\le10000$, $199M(N)^2\le64N$, with equality only at 199. The values at
$33,100,500,1000,5000,10000$ are $-3,1,-6,2,2,-23$. A run continues when the next
sign equals the current sign; a different sign starts a fresh run of length one.

Source: Olivier Ramaré and Sebastian Zuniga-Alterman, [From explicit estimates for the primes to explicit estimates for the Möbius function – II](https://arxiv.org/pdf/2408.05969#page=2),
p. 2, (4)–(6). These sign counts and the squared bound are calculated over the finite range. -/
public theorem mertens_sign_excursions_through_ten_thousand :
    let verify (l : List ℤ) :=
      let pts := l.zipIdx 1
      let hits (v : ℤ) := (pts.filter (fun a ↦ a.1 == v)).map Prod.snd
      let sign (a : ℤ) : ℤ := if 0 < a then 1 else if a < 0 then -1 else 0
      let trace :=
        (pts.foldl
                (fun (s : ℤ × ℕ × List (ℤ × ℕ × ℕ)) a ↦
                  let c := sign a.1;
                  let k := if c = s.1 then s.2.1 + 1 else 1
                  (c, k, (c, k, a.2) :: s.2.2))
                (0, 0, [])).2.2.reverse
      let stops (c : ℤ) (k : ℕ) :=
        (trace.filter (fun a ↦ a.1 == c && decide (k ≤ a.2.1))).map fun a ↦
          (a.2.2 + 1 - a.2.1, a.2.2)
      (l.countP (· > 0), l.count 0, l.countP (· < 0)) = (3965, 406, 5629) ∧
        l.min? = some (-43) ∧
          l.max? = some 35 ∧
            hits (-43) = [9861, 9889] ∧
              hits 35 = [8511, 8512, 8554, 8557, 8561] ∧
                stops (-1) 973 = [(6197, 7169)] ∧
                  stops 1 979 = [(8022, 9000)] ∧
                    stops 0 4 =
                        [(422, 425), (1518, 1521), (1861, 1864), (2522, 2525), (3607, 3610),
                          (5191, 5194)] ∧
                      (∀ a ∈ pts, 33 ≤ a.2 → 199 * a.1 ^ 2 ≤ 64 * (a.2 : ℤ)) ∧
                        (pts.filter
                                  (fun a ↦
                                    decide (33 ≤ a.2 ∧ 199 * a.1 ^ 2 = 64 * (a.2 : ℤ)))).map
                              Prod.snd =
                            [199] ∧
                          [33, 100, 500, 1000, 5000, 10000].map
                              (fun n : ℕ ↦ l[n - 1]?.getD 0) =
                            [-3, 1, -6, 2, 2, -23]
    verify ((List.range' 1 10000).map (fun n ↦ ∑ d ∈ Icc 1 n, moebius d)) :=
  by intro verify; have e : verify = check := rfl; rw [e]; exact actual

end MetaMathlibExt
