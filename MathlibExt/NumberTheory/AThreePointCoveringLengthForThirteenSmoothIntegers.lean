/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # A three-point covering length for thirteen-smooth integers -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def psi (n : ℕ) : ℕ :=
  (Nat.smoothNumbersUpTo n 14).card

private def gain (x L : ℕ) : ℕ :=
  psi (x + L) - psi x

private def step (n : ℕ) : ℕ :=
  if n ∈ Nat.smoothNumbers 14 then 1 else 0

private theorem inc (n : ℕ) : psi (n + 1) = psi n + step (n + 1) := by
  unfold psi Nat.smoothNumbersUpTo step;
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

private def run (x a b : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    decide (3 + a ≤ b + step (x + 104) ∧ (b < a + 3 ↔ x = 4576)) &&
      run (x + 1) (a + step (x + 1)) (b + step (x + 104)) k

private theorem sound (x k : ℕ) (h : run x (psi x) (psi (x + 103)) k = true) (n : ℕ)
    (l : x ≤ n) (u : n < x + k) : 3 ≤ gain n 104 ∧ (gain n 103 < 3 ↔ n = 4576) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [run, Bool.and_eq_true_iff] at h; have nextH := h.2;
    rw [← inc, show x + 104 = x + 103 + 1 by omega, ← inc] at nextH
    rcases eq_or_lt_of_le l with e | e
    · subst n; have z := of_decide_eq_true h.1; have a := inc (x + 103);
      change psi (x + 104) = psi (x + 103) + step (x + 104) at a; unfold gain; omega
    · apply ih (x + 1) _ (by
      omega) (by omega)
      simpa only [show x + 1 + 103 = x + 103 + 1 by omega] using nextH

private def checkpoints : Fin 63 → ℕ × ℕ :=
  ![(242, 256), (251, 262), (258, 270), (266, 277), (273, 285), (280, 292), (288, 299),
    (294, 304), (301, 310), (308, 316), (314, 323), (320, 330), (327, 334), (332, 340),
    (337, 345), (344, 352), (348, 357), (354, 363), (358, 368), (366, 373), (370, 377),
    (374, 381), (379, 387), (384, 393), (389, 396), (395, 403), (399, 407), (404, 411),
    (408, 414), (412, 419), (417, 422), (420, 428), (425, 433), (428, 437), (435, 442),
    (439, 444), (443, 449), (445, 453), (451, 457), (453, 461), (458, 465), (462, 468),
    (466, 472), (470, 475), (472, 479), (477, 482), (480, 486), (485, 490), (488, 494),
    (492, 499), (495, 500), (499, 503), (502, 509), (506, 512), (510, 515), (513, 519),
    (517, 520), (519, 524), (521, 527), (525, 531), (528, 534), (532, 538), (535, 540)]

private def walk (x v : ℕ) : ℕ → ℕ
  | 0 => v
  | k + 1 => walk (x + 1) (v + step (x + 1)) k

private theorem walked (x v : ℕ) (h : v = psi x) (k : ℕ) : walk x v k = psi (x + k) := by
  induction k generalizing x v with
  | zero => simpa [walk] using h
  | succ k ih => rw [walk, ih (x + 1) _ (by rw [h, inc])]; congr 1; omega

private theorem step64 :
    ∀ i : Fin 62,
      let x := 1000 + 64 * i.val;
      let q := checkpoints i.castSucc;
      let r := checkpoints i.succ;
      walk x q.1 64 = r.1 ∧ walk (x + 103) q.2 64 = r.2 :=
  by decide +kernel

private theorem correct (i : Fin 63) :
    (checkpoints i).1 = psi (1000 + 64 * i.val) ∧
      (checkpoints i).2 = psi (1000 + 64 * i.val + 103) := by
  induction i using Fin.induction with
  | zero => decide +kernel
  | succ i ih =>
    have e := step64 i; dsimp only at e; simp only [Fin.val_castSucc] at ih
    rw [← e.1, ← e.2, walked _ _ ih.1, walked _ _ ih.2]; simp only [Fin.val_succ];
    constructor <;> congr 1

private theorem batch :
    ∀ i : Fin 63,
      let p := checkpoints i;
      run (1000 + 64 * i.val) p.1 p.2 (min 64 (4001 - 64 * i.val)) = true :=
  by decide +kernel

private theorem result :
    (psi 1000 = 242 ∧ psi 4680 = 520 ∧ psi 5000 = 537) ∧
      (((List.range' 4577 104).filter (fun n ↦ decide (n ∈ Nat.smoothNumbers 14))) =
          [4608, 4620, 4680]) ∧
        (∀ x : ℕ, 1000 ≤ x → x ≤ 5000 → 3 ≤ gain x 104 ∧ (gain x 103 < 3 ↔ x = 4576)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩; intro x l u
  let i : Fin 63 := ⟨(x - 1000) / 64, by omega⟩; have z := batch i; dsimp only at z;
  rw [(correct i).1, (correct i).2] at z; apply sound _ _ z <;> dsimp [i] <;> omega

private theorem mono : Monotone psi := by
  intro n m h; apply Finset.card_le_card; intro i hi
  obtain ⟨a, b⟩ := Nat.mem_smoothNumbersUpTo.mp hi;
  exact Nat.mem_smoothNumbersUpTo.mpr ⟨a.trans h, b⟩

private theorem least (L : ℕ) : (∀ x : ℕ, 1000 ≤ x → x ≤ 5000 → 3 ≤ gain x L) ↔ 104 ≤ L := by
  constructor
  · intro w; by_contra! h; have a := w 4576 (by
    decide) (by decide)
    have b := ((result.2.2 4576 (by
    decide) (by decide)).2).mpr rfl
    have t := mono (by omega : 4576 + L ≤ 4576 + 103); unfold gain at a b; omega
  · intro h x l u; have a := (result.2.2 x l u).1;
    have t := mono (by omega : x + 104 ≤ x + L); unfold gain at *; omega

/-- **A three-point covering length for thirteen-smooth integers**

Write $\Psi(X,13)$ for the number of positive integers at most $X$ with no prime factor
above 13. Every interval $(x,x+104]$ for integers $1000\le x\le5000$ contains at least
three such integers. With length 103 there is exactly one failing start, $x=4576$:
the first three smooth integers after it are $4608,4620,4680$. Thus 104 is the least
uniform length. The counts at $1000,4680,5000$ are $242,520,537$, respectively.

Source: Andrew Granville, [Smooth numbers: computational number theory and beyond](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf#page=28),
MSRI Publications 44 (2008), §4.1, (4.1), p. 294, and §5.1, p. 302.
The covering length and its unique obstruction are derived here. -/
public theorem a_three_point_covering_length_for_thirteen_smooth_integers :
    let psi (n : ℕ) : ℕ := (Nat.smoothNumbersUpTo n 14).card
    let gain (x L : ℕ) : ℕ := psi (x + L) - psi x
    ((psi 1000 = 242 ∧ psi 4680 = 520 ∧ psi 5000 = 537) ∧
        (((List.range' 4577 104).filter (fun n ↦ decide (n ∈ Nat.smoothNumbers 14))) =
            [4608, 4620, 4680]) ∧
          (∀ x : ℕ, 1000 ≤ x → x ≤ 5000 → 3 ≤ gain x 104 ∧ (gain x 103 < 3 ↔ x = 4576))) ∧
      ∀ L : ℕ, (∀ x : ℕ, 1000 ≤ x → x ≤ 5000 → 3 ≤ gain x L) ↔ 104 ≤ L := by
  intro psi gain
  exact ⟨result, least⟩

end MetaMathlibExt
