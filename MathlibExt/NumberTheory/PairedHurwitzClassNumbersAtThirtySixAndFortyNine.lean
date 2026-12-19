/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib

/-! # Two trace equations for weighted class numbers -/

namespace MetaMathlibExt
open Finset
private def wt (q : ℤ × ℤ × ℤ) : ℚ :=
  if q.1 = q.2.2 ∧ q.2.1 = 0 then 1 / 2 else if q.1 = q.2.1 ∧ q.2.1 = q.2.2 then 1 / 3 else 1

private def H (n : ℕ) : ℚ :=
  if n = 0 then -1 / 12 else ∑ q ∈ reducedFormsOfDiscriminant (-(n : ℤ)), wt q

private def U (m : ℕ) : ℚ :=
  ∑ d ∈ m.divisors, (max d (m / d) : ℕ)

private def V (m : ℕ) : ℚ :=
  ∑ d ∈ m.divisors, ((min d (m / d) : ℕ) : ℚ) ^ 3

private def tailSum (h : ℕ → ℚ) (w : ℕ → ℚ) (m : ℕ) :=
  2 * ∑ j ∈ range ((4 * m).sqrt - 1), w (j + 2) * h (4 * m - (j + 2) ^ 2)

private def full (h : ℕ → ℚ) (w : ℕ → ℚ) (m : ℕ) :=
  w 0 * h (4 * m) + 2 * ∑ j ∈ range (4 * m).sqrt, w (j + 1) * h (4 * m - (j + 1) ^ 2)

private theorem splitTrace (h w : ℕ → ℚ) (m : ℕ) (hm : 0 < m) :
    full h w m = w 0 * h (4 * m) + 2 * w 1 * h (4 * m - 1) + tailSum h w m := by
  have e : (4 * m).sqrt - 1 + 1 = (4 * m).sqrt :=
    Nat.sub_add_cancel (Nat.le_sqrt.mpr (by nlinarith))
  unfold full tailSum; conv_lhs => rhs; rhs; rw [← e, Finset.sum_range_succ'];
  simp only [zero_add, one_pow]; ring

private abbrev w (m i : ℕ) : ℚ :=
  (m : ℚ) - (i : ℚ) ^ 2

private def S (h : ℕ → ℚ) (m : ℕ) :=
  U m - tailSum h (fun _ ↦ 1) m

private def T (h : ℕ → ℚ) (m : ℕ) :=
  V m - tailSum h (w m) m

private theorem solve (h : ℕ → ℚ) (m : ℕ) (hm : 0 < m) (h₁ : full h (fun _ ↦ 1) m = U m)
    (h₂ : full h (w m) m = V m) :
    h (4 * m) = T h m - (m - 1 : ℚ) * S h m ∧ h (4 * m - 1) = (m * S h m - T h m) / 2 := by
  rw [splitTrace _ _ _ hm] at h₁ h₂
  norm_num [w] at h₁ h₂
  unfold S T; constructor
  · linear_combination h₂ - (m - 1 : ℚ) * h₁
  · linear_combination ((m : ℚ) * h₁ - h₂) / 2

private def cells (m : ℕ) : ℚ × ℚ × ℚ × ℚ :=
  (U m, V m, S H m, T H m)

private def imp (n : ℕ) :=
  (reducedFormsOfDiscriminant (-(n : ℤ))).filter fun q ↦
    Int.gcd ((Int.gcd q.1 q.2.1) : ℤ) q.2.2 ≠ 1

private theorem trace36 : full H (fun _ ↦ 1) 36 = U 36 ∧ full H (w 36) 36 = V 36 := by
  decide +kernel

private theorem trace49 : full H (fun _ ↦ 1) 49 = U 49 ∧ full H (w 49) 49 = V 49 := by
  decide +kernel

private theorem cells36 : cells 36 = (156, 416, 55 / 2, 970) := by decide +kernel

private theorem cells49 : cells 49 = (105, 345, 25 / 2, 1209 / 2) := by decide +kernel

private theorem hvals : (H 144, H 143, H 196, H 195) = (15 / 2, 10, 9 / 2, 4) := by
  decide +kernel

private theorem gvals :
    (gaussClassNumber (-144), gaussClassNumber (-143), gaussClassNumber (-196),
        gaussClassNumber (-195)) =
      (4, 10, 4, 4) :=
  by decide +kernel

private theorem imvals :
    imp 144 = {(2, 0, 18), (3, 0, 12), (4, 4, 10), (6, 0, 6)} ∧
      imp 196 = {(7, 0, 7)} ∧ imp 143 = ∅ ∧ imp 195 = ∅ :=
  by decide +kernel

/-- **Paired Hurwitz class numbers at the square indices 36 and 49**

Count all reduced forms of discriminant $-N$ in $H(N)$, with weights $1/2$ for multiples of
$x^2+y^2$, $1/3$ for multiples of $x^2+xy+y^2$, and one otherwise; set $H(0)=-1/12$.
Suppose the sums of $H(4m-t^2)$ and $(m-t^2)H(4m-t^2)$ over $t^2\le4m$ are respectively
$U=\sum_{d\mid m}\max(d,m/d)$ and $V=\sum_{d\mid m}\min(d,m/d)^3$. Subtracting the
terms with $|t|\ge2$ gives $S,T$ and then $H(4m)=T-(m-1)S$, $H(4m-1)=(mS-T)/2$.
At $m=36$ and $49$, including both endpoint terms, the respective pairs are $(15/2,10)$
and $(9/2,4)$. The primitive counts at $-144,-143,-196,-195$ are $4,10,4,4$.

Source: Don Zagier, [Elliptic Modular Forms and Their Applications](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf#page=74),
§6.1, pp. 73–75, (87)–(88), and §1.2, (5). The two numerical trace equations and
class counts are checked by finite reduction; the general elimination assumes the equations. -/
public theorem paired_hurwitz_class_numbers_at_thirty_six_and_forty_nine :
    let H (n : ℕ) : ℚ :=
      if n = 0 then -1 / 12
      else
        ∑ q ∈ reducedFormsOfDiscriminant (-(n : ℤ)),
          if q.1 = q.2.2 ∧ q.2.1 = 0 then 1 / 2
          else if q.1 = q.2.1 ∧ q.2.1 = q.2.2 then 1 / 3 else 1
    let U (m : ℕ) : ℚ := ∑ d ∈ m.divisors, (max d (m / d) : ℕ)
    let V (m : ℕ) : ℚ := ∑ d ∈ m.divisors, ((min d (m / d) : ℕ) : ℚ) ^ 3
    let L (h w : ℕ → ℚ) (m : ℕ) :=
      w 0 * h (4 * m) + 2 * ∑ j ∈ range (4 * m).sqrt, w (j + 1) * h (4 * m - (j + 1) ^ 2)
    let R (h w : ℕ → ℚ) (m : ℕ) :=
      2 * ∑ j ∈ range ((4 * m).sqrt - 1), w (j + 2) * h (4 * m - (j + 2) ^ 2)
    let w (m i : ℕ) : ℚ := (m : ℚ) - (i : ℚ) ^ 2
    let S (h : ℕ → ℚ) (m : ℕ) := U m - R h (fun _ ↦ 1) m
    let T (h : ℕ → ℚ) (m : ℕ) := V m - R h (w m) m
    let imp (n : ℕ) :=
      (reducedFormsOfDiscriminant (-(n : ℤ))).filter fun q ↦
        Int.gcd ((Int.gcd q.1 q.2.1) : ℤ) q.2.2 ≠ 1
    (∀ (h : ℕ → ℚ) (m : ℕ),
        0 < m →
          L h (fun _ ↦ 1) m = U m →
            L h (w m) m = V m →
              h (4 * m) = T h m - (m - 1 : ℚ) * S h m ∧
                h (4 * m - 1) = ((m : ℚ) * S h m - T h m) / 2) ∧
      (∀ m ∈ ({ 36, 49 } : Finset ℕ), L H (fun _ ↦ 1) m = U m ∧ L H (w m) m = V m) ∧
        (U 36, V 36, S H 36, T H 36) = (156, 416, 55 / 2, 970) ∧
          (U 49, V 49, S H 49, T H 49) = (105, 345, 25 / 2, 1209 / 2) ∧
            (H 144, H 143, H 196, H 195) = (15 / 2, 10, 9 / 2, 4) ∧
              (gaussClassNumber (-144), gaussClassNumber (-143), gaussClassNumber (-196),
                    gaussClassNumber (-195)) =
                  (4, 10, 4, 4) ∧
                imp 144 = {(2, 0, 18), (3, 0, 12), (4, 4, 10), (6, 0, 6)} ∧
                  imp 196 = {(7, 0, 7)} ∧ imp 143 = ∅ ∧ imp 195 = ∅ := by
  intro h u v l r weight s t im
  refine ⟨solve, ?_, cells36, cells49, hvals, gvals, imvals⟩
  intro m hm; rcases Finset.mem_insert.mp hm with rfl | h49
  · exact trace36
  · obtain rfl := Finset.mem_singleton.mp h49; exact trace49

end MetaMathlibExt
