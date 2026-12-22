/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # The height-hundred point census on the curve of conductor three hundred eighty-nine -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def disc (a : ℤ) (c : ℕ) : ℤ :=
  (c : ℤ) ^ 6 + 4 * (a ^ 3 + a ^ 2 * c ^ 2 - 2 * a * c ^ 4)

private def ok (a : ℤ) (c : ℕ) (b : ℤ) : Prop :=
  b ^ 2 + b * c ^ 3 = a ^ 3 + a ^ 2 * c ^ 2 - 2 * a * c ^ 4

private def bs (a : ℤ) (c : ℕ) : List ℤ :=
  let t := Int.sqrt (disc a c);
  [t, -t].map (fun v ↦ (v - (c : ℤ) ^ 3) / 2) |>.eraseDups |>.filter
    (fun b ↦ decide (b ^ 2 + b * (c : ℤ) ^ 3 = a ^ 3 + a ^ 2 * c ^ 2 - 2 * a * c ^ 4))

private def grid (c : ℕ) : List (ℤ × ℕ × ℤ) :=
  (List.range 201).flatMap
    (fun n : ℕ ↦
      let a : ℤ := (n : ℤ) - 100;
      if a.natAbs.Coprime c then (bs a c).map (fun b ↦ (a, c, b)) else [])

private def pts : List (ℤ × ℕ × ℤ) :=
  (List.range' 1 10).flatMap grid

private def coord (z : ℤ × ℕ × ℤ) : ℚ × ℚ :=
  ((z.1 : ℚ) / z.2.1 ^ 2, (z.2.2 : ℚ) / z.2.1 ^ 3)

private def flip (t : Option (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  t.map (fun (x, y) ↦ (x, -y - 1))

private def add (t s : Option (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  match t, s with
  | none, q | q, none => q
  | some (x, y), some (u, v) =>
    if x = u ∧ v = -y - 1 then none
    else
      let l := if x = u then (3 * x ^ 2 + 2 * x - 2) / (2 * y + 1) else (v - y) / (u - x);
      let z := l ^ 2 - 1 - x - u;
      some (z, l * (x - z) - y - 1)

private def times (n : ℕ) (p : ℚ × ℚ) : Option (ℚ × ℚ) :=
  Nat.rec none (fun _ q ↦ add q (some p)) n

private def mulZ (i : ℤ) (p : ℚ × ℚ) : Option (ℚ × ℚ) :=
  if i < 0 then flip (times i.natAbs p) else times i.natAbs p

private def comb (i j : ℤ) : Option (ℚ × ℚ) :=
  add (mulZ i (0, 0)) (mulZ j (1, 0))

private theorem eqBs (a : ℤ) (c : ℕ) (b : ℤ) : b ∈ bs a c ↔ ok a c b := by
  unfold ok; unfold bs; rw [List.mem_filter]; constructor
  · intro h; exact of_decide_eq_true h.2
  · intro h; refine ⟨List.mem_eraseDups.mpr ?_, decide_eq_true h⟩; apply List.mem_map.mpr
    let v := 2 * b + (c : ℤ) ^ 3;
    have z : disc a c = v * v := by unfold disc v; linear_combination -4 * h
    refine ⟨v, ?_, by dsimp [v]; omega⟩;
    simp only [List.mem_cons, List.not_mem_nil, or_false];
    rw [z, Int.sqrt_eq, Int.natCast_natAbs]; rcases le_total 0 v with h | h
    · exact Or.inl (abs_of_nonneg h).symm
    · exact Or.inr (by rw [abs_of_nonpos h, neg_neg])

private theorem complete :
    ∀ (a : ℤ) (c : ℕ) (b : ℤ),
      (a, c, b) ∈ pts ↔
        0 < c ∧ c ^ 2 ≤ 100 ∧ a.natAbs ≤ 100 ∧ a.natAbs.Coprime c ∧ ok a c b := by
  intro a c b; unfold pts; rw [List.mem_flatMap]; constructor
  · rintro ⟨d, hd, h⟩; obtain ⟨n, hn, en⟩ := List.mem_flatMap.mp h; dsimp only at en;
    split at en <;> rename_i hp
    · obtain ⟨v, hv, e⟩ := List.mem_map.mp en; cases e; have l := List.mem_range.mp hn;
      have m := List.mem_range'_1.mp hd
      refine
        ⟨by omega, Nat.pow_le_pow_left (by omega : c ≤ 10) 2, by omega, hp,
          (eqBs _ _ _).mp hv⟩
    · simp at en
  · rintro ⟨hc, hm, ha, hp, hb⟩;
    refine
      ⟨c,
        List.mem_range'_1.mpr ⟨hc, by by_contra! u; have z := Nat.pow_le_pow_left u 2; omega⟩,
        ?_⟩
    let n : ℕ := (a + 100).toNat; have e : (n : ℤ) - 100 = a := by unfold n; omega
    apply List.mem_flatMap.mpr; refine ⟨n, List.mem_range.mpr (by
    omega), ?_⟩; dsimp only
    rw [e, ite_eq_left hp]; exact List.mem_map.mpr ⟨b, (eqBs _ _ _).mpr hb, rfl⟩

private theorem counts :
    pts.length = 38 ∧
      (pts.map coord).Nodup ∧
        ((List.range' 1 10).map (fun c ↦ (grid c).length)) = [16, 4, 6, 2, 6, 0, 2, 2, 0, 0] ∧
          (pts.filter (fun z ↦ z.2.1 == 8)).toFinset = {(-95, 8, -1007), (-95, 8, 495)} ∧
            comb 1 3 = some (-95 / 64, 495 / 512) ∧
              comb (-1) (-3) = some (-95 / 64, -1007 / 512) ∧
                (∀ z ∈ pts,
                    let (x, y) := coord z;
                    y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) ∧
                  (∀ z ∈ pts,
                    ∃ i : Fin 7,
                      ∃ j : Fin 7,
                        comb ((i.val : ℤ) - 3) ((j.val : ℤ) - 3) = some (coord z)) :=
  by repeat' apply And.intro <;> decide +kernel

/-- **The height-hundred point census on the curve of conductor three hundred eighty-nine**

On $y^2+y=x^3+x^2-2x$ write $x=a/c^2$, $y=b/c^3$ in reduced coordinates, $c>0$.
Exactly 38 affine rational points have multiplicative height $\max(|a|,c^2)\le100$.
There are $16,4,6,2,6,0,2,2,0,0$ for $c=1,\ldots,10$. Completing the square gives
$(2b+c^3)^2=c^6+4(a^3+a^2c^2-2ac^4)$, so both possible ordinates are tested.
Every point in this finite set is $iP+jQ$ for $P=(0,0)$, $Q=(1,0)$ and
$-3\le i,j\le3$, using chord and tangent addition. The two with $c=8$ are
$P+3Q=(-95/64,495/512)$ and $-P-3Q=(-95/64,-1007/512)$.
No generation claim is made for points of greater height.

Source: J. E. Cremona, [Algorithms for Modular Elliptic Curves](https://johncremona.github.io/book/fulltext/chapter3.pdf#page=14),
second edition, §3.5, pp. 75–76, and Table 1, 389A1, p. 157. The census is derived here. -/
public theorem
  the_height_hundred_point_census_on_the_curve_of_conductor_three_hundred_eighty_nine :
    let disc (a : ℤ) (c : ℕ) : ℤ := (c : ℤ) ^ 6 + 4 * (a ^ 3 + a ^ 2 * c ^ 2 - 2 * a * c ^ 4)
    let ok (a : ℤ) (c : ℕ) (b : ℤ) : Prop :=
      b ^ 2 + b * c ^ 3 = a ^ 3 + a ^ 2 * c ^ 2 - 2 * a * c ^ 4
    let bs (a : ℤ) (c : ℕ) : List ℤ :=
      let t := Int.sqrt (disc a c);
      [t, -t].map (fun v ↦ (v - (c : ℤ) ^ 3) / 2) |>.eraseDups |>.filter
        (fun b ↦ decide (b ^ 2 + b * (c : ℤ) ^ 3 = a ^ 3 + a ^ 2 * c ^ 2 - 2 * a * c ^ 4))
    let grid (c : ℕ) : List (ℤ × ℕ × ℤ) :=
      (List.range 201).flatMap
        (fun n : ℕ ↦
          let a : ℤ := (n : ℤ) - 100;
          if a.natAbs.Coprime c then (bs a c).map (fun b ↦ (a, c, b)) else [])
    let pts : List (ℤ × ℕ × ℤ) := (List.range' 1 10).flatMap grid
    let coord (z : ℤ × ℕ × ℤ) : ℚ × ℚ := ((z.1 : ℚ) / z.2.1 ^ 2, (z.2.2 : ℚ) / z.2.1 ^ 3)
    let flip (t : Option (ℚ × ℚ)) : Option (ℚ × ℚ) := t.map (fun (x, y) ↦ (x, -y - 1))
    let add (t s : Option (ℚ × ℚ)) : Option (ℚ × ℚ) :=
      match t, s with
      | none, q | q, none => q
      | some (x, y), some (u, v) =>
        if x = u ∧ v = -y - 1 then none
        else
          let l := if x = u then (3 * x ^ 2 + 2 * x - 2) / (2 * y + 1) else (v - y) / (u - x);
          let z := l ^ 2 - 1 - x - u;
          some (z, l * (x - z) - y - 1)
    let times (n : ℕ) (p : ℚ × ℚ) : Option (ℚ × ℚ) :=
      Nat.rec none (fun _ q ↦ add q (some p)) n
    let mulZ (i : ℤ) (p : ℚ × ℚ) : Option (ℚ × ℚ) :=
      if i < 0 then flip (times i.natAbs p) else times i.natAbs p
    let comb (i j : ℤ) : Option (ℚ × ℚ) := add (mulZ i (0, 0)) (mulZ j (1, 0))
    pts.length = 38 ∧
      (pts.map coord).Nodup ∧
        ((List.range' 1 10).map (fun c ↦ (grid c).length)) = [16, 4, 6, 2, 6, 0, 2, 2, 0, 0] ∧
          (pts.filter (fun z ↦ z.2.1 == 8)).toFinset = {(-95, 8, -1007), (-95, 8, 495)} ∧
            comb 1 3 = some (-95 / 64, 495 / 512) ∧
              comb (-1) (-3) = some (-95 / 64, -1007 / 512) ∧
                (∀ z ∈ pts,
                    let (x, y) := coord z;
                    y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) ∧
                  (∀ z ∈ pts,
                      ∃ i : Fin 7,
                        ∃ j : Fin 7,
                          comb ((i.val : ℤ) - 3) ((j.val : ℤ) - 3) = some (coord z)) ∧
                    (∀ (a : ℤ) (c : ℕ) (b : ℤ),
                      (a, c, b) ∈ pts ↔
                        0 < c ∧
                          c ^ 2 ≤ 100 ∧ a.natAbs ≤ 100 ∧ a.natAbs.Coprime c ∧ ok a c b) := by
  intro disc ok bs grid pts coord flip add times mulZ comb
  obtain ⟨a, b, c, d, e, f, g, h⟩ := counts; exact ⟨a, b, c, d, e, f, g, h, complete⟩

end MetaMathlibExt
