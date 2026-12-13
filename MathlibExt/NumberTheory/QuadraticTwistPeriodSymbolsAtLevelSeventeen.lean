/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Quadratic twist period symbols at level seventeen -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def idx (c d : ℤ) : Fin 18 :=
  if d % 17 = 0 then 17 else Fin.ofNat 18 ((c * (d % 17) ^ 15) % 17).toNat

private def lift (i : Fin 18) : ℤ × ℤ :=
  if i.val = 17 then (1, 0) else (i.val, 1)

private def sig (i : Fin 18) : Fin 18 :=
  let (c, d) := lift i;
  idx d (-c)

private def rot (i : Fin 18) : Fin 18 :=
  let (c, d) := lift i;
  idx (c + d) (-c)

private def valid (f : Fin 18 → ℚ) : Prop :=
  ∀ i : Fin 18, f i + f (sig i) = 0 ∧ f i + f (rot i) + f (rot (rot i)) = 0

private def free : Fin 3 → Fin 18 :=
  ![14, 15, 17]

private def repr (v : Fin 3 → ℚ) : Fin 18 → ℚ :=
  ![-v 2, 0, v 1, -v 0 + v 1, 0, -v 0 + v 1, -v 0, -v 0, -v 1, -v 1, v 0 + -v 1, v 0 + -v 1,
    v 0, 0, v 0, v 1, 0, v 2]

private def coeff (i : Fin 18) (j : Fin 3) : ℤ :=
  (repr (fun k ↦ if k = j then 1 else 0) i).num

private def conv (fuel : ℕ) : ℤ → ℤ → (ℤ × ℤ) → (ℤ × ℤ) → List (ℤ × ℤ) :=
  Nat.rec (fun _ _ _ _ ↦ [])
    (fun _ rec a b u v ↦
      if b = 0 then []
      else
        let q := a / b;
        let w : ℤ × ℤ := (q * v.1 + u.1, q * v.2 + u.2);
        w :: rec b (a % b) v w)
    fuel

private def path (a b : ℤ) : List (ℤ × ℤ) :=
  (1, 0) :: conv 40 (if b < 0 then -a else a) b.natAbs (0, 1) (1, 0)

private def edges (a b : ℤ) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let l := path a b;
  l.zip l.tail

private def det (v w : ℤ × ℤ) : ℤ :=
  w.1 * v.2 - v.1 * w.2

private def periodCoord (a b : ℤ) (j : Fin 3) : ℤ :=
  ((edges a b).map (fun (v, w) ↦ coeff (idx (det v w * w.2) v.2) j)).sum

private def ps : Fin 9 → ℕ :=
  ![3, 5, 7, 11, 13, 19, 23, 29, 31]

private def weight (p a : ℕ) : ℤ :=
  if a % p = 0 then 0 else if (List.range p).any (fun k ↦ k ^ 2 % p == a % p) then 1 else -1

private def gam (p : ℕ) (j : Fin 3) : ℤ :=
  ((List.range p).map (fun a ↦ weight p a * (periodCoord a p j - periodCoord 0 1 j))).sum

private def values : Fin 9 → Fin 3 → ℤ :=
  ![![-2, 1, 0], ![0, 0, 0], ![-2, 1, 0], ![-2, 1, 0], ![0, -4, 0], ![0, 0, 0], ![-2, 1, 0],
    ![0, 0, 0], ![-2, 1, 0]]

private theorem reduce (f : Fin 18 → ℚ) (h : valid f) : f = repr (f ∘ free) := by
  have hs17 : f 17 + f 0 = 0 := (h 17).1
  have hs16 : f 16 + f 1 = 0 := (h 16).1
  have hr17 : f 17 + f 16 + f 0 = 0 := (h 17).2
  have hs8 : f 8 + f 2 = 0 := (h 8).1
  have hr15 : f 15 + f 8 + f 1 = 0 := (h 15).2
  have hs11 : f 11 + f 3 = 0 := (h 11).1
  have hs12 : f 12 + f 7 = 0 := (h 12).1
  have hs13 : f 13 + f 13 = 0 := (h 13).1
  have hs14 : f 14 + f 6 = 0 := (h 14).1
  have hr11 : f 11 + f 2 + f 7 = 0 := (h 11).2
  have hr13 : f 13 + f 12 + f 6 = 0 := (h 13).2
  have hs10 : f 10 + f 5 = 0 := (h 10).1
  have hs15 : f 15 + f 9 = 0 := (h 15).1
  have hr10 : f 10 + f 4 + f 3 = 0 := (h 10).2
  have hr14 : f 14 + f 5 + f 9 = 0 := (h 14).2
  funext i; fin_cases i
  · change f 0 = -f 17; linear_combination hs17
  · change f 1 = 0; linear_combination hs16 + hs17 + -hr17
  · change f 2 = f 15; linear_combination hs8 + hs16 + hs17 + -hr15 + -hr17
  · change f 3 = -f 14 + f 15;
    linear_combination
      hs8 + hs11 + hs12 + (1 / 2) * hs13 + hs14 + hs16 + hs17 + -hr11 + -hr13 + -hr15 + -hr17
  · change f 4 = 0;
    linear_combination
      -hs8 + -hs10 + -hs11 + -hs12 + (-1 / 2) * hs13 + -hs14 + -hs15 + -hs16 + -hs17 + hr10 +
                hr11 +
              hr13 +
            hr14 +
          hr15 +
        hr17
  · change f 5 = -f 14 + f 15; linear_combination -hs15 + hr14
  · change f 6 = -f 14; linear_combination hs14
  · change f 7 = -f 14; linear_combination hs12 + (1 / 2) * hs13 + hs14 + -hr13
  · change f 8 = -f 15; linear_combination -hs16 + -hs17 + hr15 + hr17
  · change f 9 = -f 15; linear_combination hs15
  · change f 10 = f 14 + -f 15; linear_combination hs10 + hs15 + -hr14
  · change f 11 = f 14 + -f 15;
    linear_combination
      -hs8 + -hs12 + (-1 / 2) * hs13 + -hs14 + -hs16 + -hs17 + hr11 + hr13 + hr15 + hr17
  · change f 12 = f 14; linear_combination (-1 / 2) * hs13 + -hs14 + hr13
  · change f 13 = 0; linear_combination (1 / 2) * hs13
  · rfl
  · rfl
  · change f 16 = 0; linear_combination -hs17 + hr17
  · rfl

private theorem param (v : Fin 3 → ℚ) : valid (repr v) ∧ ∀ j, repr v (free j) = v j := by
  constructor
  · intro i; fin_cases i
    · change (-v 2) + (v 2) = 0 ∧ (-v 2) + (v 2) + (0) = 0; constructor <;> ring
    · change (0) + (0) = 0 ∧ (0) + (v 1) + (-v 1) = 0; constructor <;> ring
    · change (v 1) + (-v 1) = 0 ∧ (v 1) + (-v 0) + (v 0 + -v 1) = 0; constructor <;> ring
    · change (-v 0 + v 1) + (v 0 + -v 1) = 0 ∧ (-v 0 + v 1) + (v 0 + -v 1) + (0) = 0;
      constructor <;> ring
    · change (0) + (0) = 0 ∧ (0) + (-v 0 + v 1) + (v 0 + -v 1) = 0; constructor <;> ring
    · change (-v 0 + v 1) + (v 0 + -v 1) = 0 ∧ (-v 0 + v 1) + (-v 1) + (v 0) = 0;
      constructor <;> ring
    · change (-v 0) + (v 0) = 0 ∧ (-v 0) + (0) + (v 0) = 0; constructor <;> ring
    · change (-v 0) + (v 0) = 0 ∧ (-v 0) + (v 0 + -v 1) + (v 1) = 0; constructor <;> ring
    · change (-v 1) + (v 1) = 0 ∧ (-v 1) + (0) + (v 1) = 0; constructor <;> ring
    · change (-v 1) + (v 1) = 0 ∧ (-v 1) + (v 0) + (-v 0 + v 1) = 0; constructor <;> ring
    · change (v 0 + -v 1) + (-v 0 + v 1) = 0 ∧ (v 0 + -v 1) + (0) + (-v 0 + v 1) = 0;
      constructor <;> ring
    · change (v 0 + -v 1) + (-v 0 + v 1) = 0 ∧ (v 0 + -v 1) + (v 1) + (-v 0) = 0;
      constructor <;> ring
    · change (v 0) + (-v 0) = 0 ∧ (v 0) + (-v 0) + (0) = 0; constructor <;> ring
    · change (0) + (0) = 0 ∧ (0) + (v 0) + (-v 0) = 0; constructor <;> ring
    · change (v 0) + (-v 0) = 0 ∧ (v 0) + (-v 0 + v 1) + (-v 1) = 0; constructor <;> ring
    · change (v 1) + (-v 1) = 0 ∧ (v 1) + (-v 1) + (0) = 0; constructor <;> ring
    · change (0) + (0) = 0 ∧ (0) + (-v 2) + (v 2) = 0; constructor <;> ring
    · change (v 2) + (-v 2) = 0 ∧ (v 2) + (0) + (-v 2) = 0; constructor <;> ring
  · intro j; fin_cases j <;> rfl

private theorem checked :
    (∀ i : Fin 9,
        ∀ a ∈ List.range (ps i),
          a = 0 ∨
            ((path a (ps i)).getLast? = some ((a : ℤ), (ps i : ℤ)) ∧
              ∀ e ∈ edges a (ps i), (det e.1 e.2).natAbs = 1)) ∧
      (∀ i : Fin 9, ∀ j : Fin 3, gam (ps i) j = values i j) ∧
        (gam 3 0 * gam 13 1 - gam 3 1 * gam 13 0 = 8) :=
  by repeat' apply And.intro <;> decide +kernel

private theorem lattice :
    ∀ x y : ℤ,
      (∃ c : Fin 9 → ℤ,
          x = ∑ i : Fin 9, c i * gam (ps i) 0 ∧ y = ∑ i : Fin 9, c i * gam (ps i) 1) ↔
        8 ∣ x + 2 * y := by
  intro x y; constructor
  · rintro ⟨c, rfl, rfl⟩; simp_rw [checked.2.1]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.dvd_sum; intro i _;
    have v : ∀ k : Fin 9, (8 : ℤ) ∣ values k 0 + 2 * values k 1 := by decide +kernel
    convert dvd_mul_of_dvd_right (v i) (c i) using 1; ring
  · rintro ⟨z, h⟩;
    let c : Fin 9 → ℤ := fun i ↦ if i = 0 then y - 4 * z else if i = 4 then -z else 0
    refine ⟨c, ?_, ?_⟩ <;> simp_rw [checked.2.1] <;>
        norm_num [c, Fin.sum_univ_succ, values] <;>
      omega

/-- **Quadratic twist period symbols at level seventeen**

For $\Gamma_0(17)$ use the rational relative Manin basis $(14:1),(15:1),(1:0)$.
For each prime $\ell$ in $3,5,7,11,13,19,23,29,31$, form
$\gamma_\ell=\sum_{a=1}^{\ell-1}(a/\ell)\{0,a/\ell\}$, with the Legendre symbol
as coefficient. Reduction by unimodular Farey edges gives $(-2,1,0)$ at $3,7,11,23,31$,
zero at $5,19,29$ and $(0,-4,0)$ at $13$. In the first two coordinates the integer span
is exactly $\{(x,y):8\mid x+2y\}$, of index eight. These are exact period symbols,
not numerical values of analytic periods or of an $L$-function.

Source: J. E. Cremona, [Algorithms for Modular Elliptic Curves](https://johncremona.github.io/book/fulltext/chapter2.pdf#page=32),
second edition, §2.11, pp. 38–39, and §2.3, p. 18. The nine symbols are derived here. -/
public theorem quadratic_twist_period_symbols_at_level_seventeen :
    let idx (c d : ℤ) : Fin 18 :=
      if d % 17 = 0 then 17 else Fin.ofNat 18 ((c * (d % 17) ^ 15) % 17).toNat
    let lift (i : Fin 18) : ℤ × ℤ := if i.val = 17 then (1, 0) else (i.val, 1)
    let sig (i : Fin 18) : Fin 18 :=
      let (c, d) := lift i;
      idx d (-c)
    let rot (i : Fin 18) : Fin 18 :=
      let (c, d) := lift i;
      idx (c + d) (-c)
    let valid (f : Fin 18 → ℚ) : Prop :=
      ∀ i : Fin 18, f i + f (sig i) = 0 ∧ f i + f (rot i) + f (rot (rot i)) = 0
    let free : Fin 3 → Fin 18 := ![14, 15, 17]
    let repr (v : Fin 3 → ℚ) : Fin 18 → ℚ :=
      ![-v 2, 0, v 1, -v 0 + v 1, 0, -v 0 + v 1, -v 0, -v 0, -v 1, -v 1, v 0 + -v 1,
        v 0 + -v 1, v 0, 0, v 0, v 1, 0, v 2]
    let coeff (i : Fin 18) (j : Fin 3) : ℤ := (repr (fun k ↦ if k = j then 1 else 0) i).num
    let conv (fuel : ℕ) : ℤ → ℤ → (ℤ × ℤ) → (ℤ × ℤ) → List (ℤ × ℤ) :=
      Nat.rec (fun _ _ _ _ ↦ [])
        (fun _ rec a b u v ↦
          if b = 0 then []
          else
            let q := a / b;
            let w : ℤ × ℤ := (q * v.1 + u.1, q * v.2 + u.2);
            w :: rec b (a % b) v w)
        fuel
    let path (a b : ℤ) : List (ℤ × ℤ) :=
      (1, 0) :: conv 40 (if b < 0 then -a else a) b.natAbs (0, 1) (1, 0)
    let edges (a b : ℤ) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
      let l := path a b;
      l.zip l.tail
    let det (v w : ℤ × ℤ) : ℤ := w.1 * v.2 - v.1 * w.2
    let periodCoord (a b : ℤ) (j : Fin 3) : ℤ :=
      ((edges a b).map (fun (v, w) ↦ coeff (idx (det v w * w.2) v.2) j)).sum
    let ps : Fin 9 → ℕ := ![3, 5, 7, 11, 13, 19, 23, 29, 31]
    let weight (p a : ℕ) : ℤ :=
      if a % p = 0 then 0
      else if (List.range p).any (fun k ↦ k ^ 2 % p == a % p) then 1 else -1
    let gam (p : ℕ) (j : Fin 3) : ℤ :=
      ((List.range p).map (fun a ↦ weight p a * (periodCoord a p j - periodCoord 0 1 j))).sum
    let values : Fin 9 → Fin 3 → ℤ :=
      ![![-2, 1, 0], ![0, 0, 0], ![-2, 1, 0], ![-2, 1, 0], ![0, -4, 0], ![0, 0, 0],
        ![-2, 1, 0], ![0, 0, 0], ![-2, 1, 0]]
    ((∀ f, valid f → f = repr (f ∘ free)) ∧
        (∀ v, valid (repr v) ∧ ∀ j, repr v (free j) = v j)) ∧
      ((∀ i : Fin 9,
            ∀ a ∈ List.range (ps i),
              a = 0 ∨
                ((path a (ps i)).getLast? = some ((a : ℤ), (ps i : ℤ)) ∧
                  ∀ e ∈ edges a (ps i), (det e.1 e.2).natAbs = 1)) ∧
          (∀ i : Fin 9, ∀ j : Fin 3, gam (ps i) j = values i j) ∧
            (gam 3 0 * gam 13 1 - gam 3 1 * gam 13 0 = 8)) ∧
        (∀ x y : ℤ,
          (∃ c : Fin 9 → ℤ,
              x = ∑ i : Fin 9, c i * gam (ps i) 0 ∧ y = ∑ i : Fin 9, c i * gam (ps i) 1) ↔
            8 ∣ x + 2 * y) := by
  intro idx lift sig rot valid free repr coeff conv path edges det periodCoord ps weight gam
    values
  exact ⟨⟨reduce, param⟩, checked, lattice⟩

end MetaMathlibExt
