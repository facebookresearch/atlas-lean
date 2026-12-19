/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Small primitive directions for split genus-two branch quintics -/

namespace MetaMathlibExt
private def vals : List ℤ :=
  (List.range 41).map fun i : ℕ ↦ (i : ℤ) - 20

private theorem memVals {z : ℤ} (h : |z| ≤ 20) : z ∈ vals := by
  unfold vals
  apply List.mem_map.mpr;
  refine ⟨(z + 20).toNat, List.mem_range.mpr ?_, ?_⟩ <;> obtain ⟨lo, hi⟩ := abs_le.mp h <;>
    omega

private def afterV (z : ℤ) :=
  vals.filter fun w ↦ decide (|z| < |w|)

private def primitive (a b c d e : ℤ) :=
  a.natAbs.gcd (b.natAbs.gcd (c.natAbs.gcd (d.natAbs.gcd e.natAbs))) = 1

private def small (a b c d e : ℤ) :=
  (a, b, c, d, e) = (1, 5, -7, -8, 9) ∨
    (a, b, c, d, e) = (2, 4, -7, -9, 10) ∨ (a, b, c, d, e) = (1, 14, -17, -18, 20)

private theorem enumeration :
    ∀ a ∈ afterV 0,
      ∀ b ∈ afterV a,
        ∀ c ∈ afterV b,
          ∀ d ∈ afterV c,
            let e := -(a + b + c + d);
            |d| < e →
              e ≤ 20 →
                a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 + e ^ 3 = 0 →
                  primitive a b c d e → small a b c d e :=
  by unfold primitive small; decide +kernel

private theorem complete (a b c d e : ℤ)
    (h : 0 < |a| ∧ |a| < |b| ∧ |b| < |c| ∧ |c| < |d| ∧ |d| < e ∧ e ≤ 20)
    (pr : primitive a b c d e) :
    (a + b + c + d + e = 0 ∧ a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 + e ^ 3 = 0) ↔ small a b c d e := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := h; constructor
  · rintro ⟨sum, cub⟩; have eq : e = -(a + b + c + d) := by omega
    have mem (x z : ℤ) (h : |x| < |z|) (b : |z| ≤ 20) : z ∈ afterV x :=
      List.mem_filter.mpr ⟨memVals b, decide_eq_true h⟩
    have l :=
      enumeration a (mem 0 a (by simpa using ha) (by omega)) b (mem a b hb (by omega)) c
        (mem b c hc (by omega)) d (mem c d hd (by omega))
    rw [← eq] at l; exact l he hf cub pr
  · rintro (h | h | h) <;> simp only [Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h <;>
      decide

/-- **Clebsch directions for split branch quintics through height twenty**

On the Clebsch surface $\sum s_i=\sum s_i^3=0$, take primitive integer coordinates with
$0 < |s_1|<\cdots<|s_4|<s_5\le20$. The only possibilities are $(1,5,-7,-8,9)$,
$(2,4,-7,-9,10)$ and $(1,14,-17,-18,20)$. Each gives a curve
$y^2=x^5+(b_2x^2+b_1x+b_0)^2=\prod_i(x+1/s_i^2)$ with five distinct rational branch
coordinates. In the same order, the coefficients $(b_2,b_1,b_0)$ are
$(-2629/2520,-11/252,-1/2520)$, $(-751/1260,-25/1008,-1/5040)$ and
$(-21571/21420,-121/17136,-1/85680)$. The completeness assertion is restricted to height 20.

Source: Tim Dokchitser, Rob de Jeu and Don Zagier, [Numerical verification of Beilinson’s conjecture for K₂ of hyperelliptic curves](https://arxiv.org/pdf/math/0405040#page=19),
Example 7.5, (7.6)–(7.7), pp. 19–20. The height bound and coefficients are checked here. -/
public theorem clebsch_directions_for_split_branch_quintics_through_height_twenty :
    let S : Fin 3 → Fin 5 → ℚ :=
      ![![1, 5, -7, -8, 9], ![2, 4, -7, -9, 10], ![1, 14, -17, -18, 20]]
    let B : Fin 3 → Fin 3 → ℚ :=
      ![![-2629 / 2520, -11 / 252, -1 / 2520], ![-751 / 1260, -25 / 1008, -1 / 5040],
        ![-21571 / 21420, -121 / 17136, -1 / 85680]]
    (∀ a b c d e : ℤ,
        (0 < |a| ∧ |a| < |b| ∧ |b| < |c| ∧ |c| < |d| ∧ |d| < e ∧ e ≤ 20) →
          a.natAbs.gcd (b.natAbs.gcd (c.natAbs.gcd (d.natAbs.gcd e.natAbs))) = 1 →
            ((a + b + c + d + e = 0 ∧ a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 + e ^ 3 = 0) ↔
              (a, b, c, d, e) = (1, 5, -7, -8, 9) ∨
                (a, b, c, d, e) = (2, 4, -7, -9, 10) ∨
                  (a, b, c, d, e) = (1, 14, -17, -18, 20))) ∧
      (∀ i : Fin 3, Function.Injective (fun j : Fin 5 ↦ -(1 / (S i j) ^ 2))) ∧
        ∀ (i : Fin 3) (x : ℚ),
          x ^ 5 + ((B i 0) * x ^ 2 + (B i 1) * x + B i 2) ^ 2 =
            ∏ j : Fin 5, (x + 1 / (S i j) ^ 2) := by
  intro s b; refine ⟨complete, ?_, ?_⟩
  · dsimp only [s]; decide +kernel
  · intro i x; fin_cases i <;> simp [Fin.prod_univ_succ, s, b] <;> ring

end MetaMathlibExt
