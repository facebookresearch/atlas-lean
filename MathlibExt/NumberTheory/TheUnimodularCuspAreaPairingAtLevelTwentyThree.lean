/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # The unimodular cusp-area pairing at level twenty-three -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def idx (c d : ℤ) : Fin 24 :=
  if d % 23 = 0 then 23 else Fin.ofNat 24 ((c * (d % 23) ^ 21) % 23).toNat

private def lift (i : Fin 24) : ℤ × ℤ :=
  if i.val = 23 then (1, 0) else (i.val, 1)

private def sig (i : Fin 24) : Fin 24 :=
  let (c, d) := lift i;
  idx d (-c)

private def rot (i : Fin 24) : Fin 24 :=
  let (c, d) := lift i;
  idx (c + d) (-c)

private def valid (f : Fin 24 → ℚ) : Prop :=
  ∀ i : Fin 24, f i + f (sig i) = 0 ∧ f i + f (rot i) + f (rot (rot i)) = 0

private def free : Fin 5 → Fin 24 :=
  ![17, 19, 20, 21, 23]

private def repr (v : Fin 5 → ℚ) : Fin 24 → ℚ :=
  ![-v 4, 0, v 3, -v 0 + v 1 + -v 2 + v 3, -v 0, -v 1 + v 2, -v 1, -v 2 + v 3, -v 2,
    v 1 + -v 2, -v 0 + v 1 + -v 2, -v 3, -v 3, v 2 + -v 3, -v 1 + v 2 + -v 3,
    v 0 + -v 1 + v 2 + -v 3, v 0 + -v 1 + v 2, v 0, v 1 + -v 2 + v 3, v 1, v 2, v 3, 0, v 4]

private def coeff (i : Fin 24) (j : Fin 5) : ℤ :=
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

private def periodCoord (a b : ℤ) (j : Fin 5) : ℤ :=
  ((edges a b).map (fun (v, w) ↦ coeff (idx (det v w * w.2) v.2) j)).sum

private def mat : Fin 24 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 0; 0, 1], !![1, 0; 1, 1], !![1, 0; 2, 1], !![1, 0; 3, 1], !![1, 0; 4, 1],
    !![1, 0; 5, 1], !![1, 0; 6, 1], !![1, 0; 7, 1], !![1, -1; 6, -5], !![0, -1; 1, -5],
    !![1, -1; 3, -2], !![0, -1; 1, -2], !![1, -1; 8, -7], !![0, -1; 1, -7], !![1, -1; 4, -3],
    !![0, -1; 1, -3], !![1, -1; 5, -4], !![0, -1; 1, -4], !![1, -1; 7, -6], !![0, -1; 1, -6],
    !![0, -1; 1, -8], !![1, -1; 2, -1], !![0, -1; 1, -1], !![1, -1; 1, 0]]

private def trans (i : Fin 24) : Fin 24 :=
  let (c, d) := lift i;
  idx c (c + d)

private def inv2 (m : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![m 1 1, -m 0 1; -m 1 0, m 0 0]

private def glue (i : Fin 24) : Matrix (Fin 2) (Fin 2) ℤ :=
  mat i * !![1, 1; 0, 1] * inv2 (mat (trans i))

private def w (i : Fin 24) (j : Fin 5) : ℤ :=
  periodCoord ((glue i) 0 0) ((glue i) 1 0) j

private def longO : List (Fin 24) :=
  [1, 12, 8, 6, 14, 4, 10, 3, 18, 7, 21, 2, 16, 5, 20, 13, 19, 9, 17, 15, 11, 22, 23]

private def pairs (l : List (Fin 24)) : List (Fin 24 × Fin 24) :=
  (l.zipIdx).flatMap (fun (i, k) ↦ (l.drop (k + 1)).map (fun j ↦ (i, j)))

private def area2 : Matrix (Fin 4) (Fin 4) ℤ := fun r s ↦
  ((pairs longO).map
      (fun (i, j) ↦
        w i (r.castLE (by decide)) * w j (s.castLE (by decide)) -
          w j (r.castLE (by decide)) * w i (s.castLE (by decide)))).sum

private def form : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, -1, 1, -1; 1, 0, -1, 1; -1, 1, 0, -1; 1, -1, 1, 0]

private theorem reduce (f : Fin 24 → ℚ) (h : valid f) : f = repr (f ∘ free) := by
  have hs23 : f 23 + f 0 = 0 := (h 23).1
  have hs22 : f 22 + f 1 = 0 := (h 22).1
  have hr23 : f 23 + f 22 + f 0 = 0 := (h 23).2
  have hs11 : f 11 + f 2 = 0 := (h 11).1
  have hr21 : f 21 + f 11 + f 1 = 0 := (h 21).2
  have hs13 : f 13 + f 7 = 0 := (h 13).1
  have hs18 : f 18 + f 14 = 0 := (h 18).1
  have hs19 : f 19 + f 6 = 0 := (h 19).1
  have hs21 : f 21 + f 12 = 0 := (h 21).1
  have hr17 : f 17 + f 3 + f 14 = 0 := (h 17).2
  have hr18 : f 18 + f 13 + f 6 = 0 := (h 18).2
  have hr20 : f 20 + f 7 + f 12 = 0 := (h 20).2
  have hs17 : f 17 + f 4 = 0 := (h 17).1
  have hs20 : f 20 + f 8 = 0 := (h 20).1
  have hr19 : f 19 + f 5 + f 8 = 0 := (h 19).2
  have hs15 : f 15 + f 3 = 0 := (h 15).1
  have hs16 : f 16 + f 10 = 0 := (h 16).1
  have hr15 : f 15 + f 2 + f 10 = 0 := (h 15).2
  have hr16 : f 16 + f 9 + f 4 = 0 := (h 16).2
  funext i; fin_cases i
  · change f 0 = -f 23; linear_combination hs23
  · change f 1 = 0; linear_combination hs22 + hs23 + -hr23
  · change f 2 = f 21; linear_combination hs11 + hs22 + hs23 + -hr21 + -hr23
  · change f 3 = -f 17 + f 19 + -f 20 + f 21;
    linear_combination -hs13 + -hs18 + -hs19 + -hs21 + hr17 + hr18 + hr20
  · change f 4 = -f 17; linear_combination hs17
  · change f 5 = -f 19 + f 20; linear_combination -hs20 + hr19
  · change f 6 = -f 19; linear_combination hs19
  · change f 7 = -f 20 + f 21; linear_combination -hs21 + hr20
  · change f 8 = -f 20; linear_combination hs20
  · change f 9 = f 19 + -f 20;
    linear_combination
      -hs11 + -hs13 + -hs15 + -hs16 + -hs17 + -hs18 + -hs19 + -hs21 + -hs22 + -hs23 + hr15 +
                  hr16 +
                hr17 +
              hr18 +
            hr20 +
          hr21 +
        hr23
  · change f 10 = -f 17 + f 19 + -f 20;
    linear_combination
      -hs11 + -hs13 + -hs15 + -hs18 + -hs19 + -hs21 + -hs22 + -hs23 + hr15 + hr17 + hr18 +
            hr20 +
          hr21 +
        hr23
  · change f 11 = -f 21; linear_combination -hs22 + -hs23 + hr21 + hr23
  · change f 12 = -f 21; linear_combination hs21
  · change f 13 = f 20 + -f 21; linear_combination hs13 + hs21 + -hr20
  · change f 14 = -f 19 + f 20 + -f 21;
    linear_combination hs13 + hs18 + hs19 + hs21 + -hr18 + -hr20
  · change f 15 = f 17 + -f 19 + f 20 + -f 21;
    linear_combination hs13 + hs15 + hs18 + hs19 + hs21 + -hr17 + -hr18 + -hr20
  · change f 16 = f 17 + -f 19 + f 20;
    linear_combination
      hs11 + hs13 + hs15 + hs16 + hs18 + hs19 + hs21 + hs22 + hs23 + -hr15 + -hr17 + -hr18 +
            -hr20 +
          -hr21 +
        -hr23
  · rfl
  · change f 18 = f 19 + -f 20 + f 21; linear_combination -hs13 + -hs19 + -hs21 + hr18 + hr20
  · rfl
  · rfl
  · rfl
  · change f 22 = 0; linear_combination -hs23 + hr23
  · rfl

private theorem param (v : Fin 5 → ℚ) : valid (repr v) ∧ ∀ j, repr v (free j) = v j := by
  constructor
  · intro i; fin_cases i
    · change (-v 4) + (v 4) = 0 ∧ (-v 4) + (v 4) + (0) = 0; constructor <;> ring
    · change (0) + (0) = 0 ∧ (0) + (v 3) + (-v 3) = 0; constructor <;> ring
    · change (v 3) + (-v 3) = 0 ∧ (v 3) + (-v 0 + v 1 + -v 2) + (v 0 + -v 1 + v 2 + -v 3) = 0;
      constructor <;> ring
    · change
        (-v 0 + v 1 + -v 2 + v 3) + (v 0 + -v 1 + v 2 + -v 3) = 0 ∧
          (-v 0 + v 1 + -v 2 + v 3) + (-v 1 + v 2 + -v 3) + (v 0) = 0;
      constructor <;> ring
    · change (-v 0) + (v 0) = 0 ∧ (-v 0) + (v 0 + -v 1 + v 2) + (v 1 + -v 2) = 0;
      constructor <;> ring
    · change (-v 1 + v 2) + (v 1 + -v 2) = 0 ∧ (-v 1 + v 2) + (-v 2) + (v 1) = 0;
      constructor <;> ring
    · change (-v 1) + (v 1) = 0 ∧ (-v 1) + (v 1 + -v 2 + v 3) + (v 2 + -v 3) = 0;
      constructor <;> ring
    · change (-v 2 + v 3) + (v 2 + -v 3) = 0 ∧ (-v 2 + v 3) + (-v 3) + (v 2) = 0;
      constructor <;> ring
    · change (-v 2) + (v 2) = 0 ∧ (-v 2) + (v 1) + (-v 1 + v 2) = 0; constructor <;> ring
    · change (v 1 + -v 2) + (-v 1 + v 2) = 0 ∧ (v 1 + -v 2) + (-v 0) + (v 0 + -v 1 + v 2) = 0;
      constructor <;> ring
    · change
        (-v 0 + v 1 + -v 2) + (v 0 + -v 1 + v 2) = 0 ∧
          (-v 0 + v 1 + -v 2) + (v 0 + -v 1 + v 2 + -v 3) + (v 3) = 0;
      constructor <;> ring
    · change (-v 3) + (v 3) = 0 ∧ (-v 3) + (0) + (v 3) = 0; constructor <;> ring
    · change (-v 3) + (v 3) = 0 ∧ (-v 3) + (v 2) + (-v 2 + v 3) = 0; constructor <;> ring
    · change (v 2 + -v 3) + (-v 2 + v 3) = 0 ∧ (v 2 + -v 3) + (-v 1) + (v 1 + -v 2 + v 3) = 0;
      constructor <;> ring
    · change
        (-v 1 + v 2 + -v 3) + (v 1 + -v 2 + v 3) = 0 ∧
          (-v 1 + v 2 + -v 3) + (v 0) + (-v 0 + v 1 + -v 2 + v 3) = 0;
      constructor <;> ring
    · change
        (v 0 + -v 1 + v 2 + -v 3) + (-v 0 + v 1 + -v 2 + v 3) = 0 ∧
          (v 0 + -v 1 + v 2 + -v 3) + (v 3) + (-v 0 + v 1 + -v 2) = 0;
      constructor <;> ring
    · change
        (v 0 + -v 1 + v 2) + (-v 0 + v 1 + -v 2) = 0 ∧
          (v 0 + -v 1 + v 2) + (v 1 + -v 2) + (-v 0) = 0;
      constructor <;> ring
    · change (v 0) + (-v 0) = 0 ∧ (v 0) + (-v 0 + v 1 + -v 2 + v 3) + (-v 1 + v 2 + -v 3) = 0;
      constructor <;> ring
    · change
        (v 1 + -v 2 + v 3) + (-v 1 + v 2 + -v 3) = 0 ∧
          (v 1 + -v 2 + v 3) + (v 2 + -v 3) + (-v 1) = 0;
      constructor <;> ring
    · change (v 1) + (-v 1) = 0 ∧ (v 1) + (-v 1 + v 2) + (-v 2) = 0; constructor <;> ring
    · change (v 2) + (-v 2) = 0 ∧ (v 2) + (-v 2 + v 3) + (-v 3) = 0; constructor <;> ring
    · change (v 3) + (-v 3) = 0 ∧ (v 3) + (-v 3) + (0) = 0; constructor <;> ring
    · change (0) + (0) = 0 ∧ (0) + (-v 4) + (v 4) = 0; constructor <;> ring
    · change (v 4) + (-v 4) = 0 ∧ (v 4) + (0) + (-v 4) = 0; constructor <;> ring
  · intro j; fin_cases j <;> rfl

private theorem small :
    (∀ i : Fin 24,
        (mat i).det = 1 ∧
          idx (mat i 1 0) (mat i 1 1) = i ∧
            (mat i * !![1, -1; 1, 0] = mat (rot i) ∨
              mat i * !![1, -1; 1, 0] = -mat (rot i))) ∧
      (∀ i : Fin 24,
          (glue i).det = 1 ∧
            23 ∣ glue i 1 0 ∧
              (∀ e ∈ edges (glue i 0 0) (glue i 1 0), (det e.1 e.2).natAbs = 1) ∧ w i 4 = 0) ∧
        trans 0 = 0 ∧
          longO.length = 23 ∧
            (0 :: longO).Nodup ∧
              (0 :: longO).toFinset = univ ∧
                longO.map trans = longO.rotate 1 ∧
                  (∀ j : Fin 5, w 0 j = 0 ∧ (longO.map (fun i ↦ w i j)).sum = 0) :=
  by repeat' apply And.intro <;> decide +kernel

private def cache : Fin 24 → Fin 5 → ℤ :=
  ![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 1, -1, 1, 0], ![-1, 1, 0, 0, 0],
    ![0, -1, 1, -1, 0], ![0, -1, 1, 0, 0], ![1, -1, 0, 0, 0], ![0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 1, -1, 0, 0],
    ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0]]

private theorem cached : w = cache := by decide +kernel

private theorem twice : area2 = 2 • form := by
  ext i j; revert i j; unfold area2; rw [cached]
  decide +kernel

private theorem detOne : form.det = 1 := by decide +kernel

private theorem endpoints : ∀ i : Fin 24,
    let a := glue i 0 0
    let b := glue i 1 0
    let z := (path a b).getLastD (0, 0)
    z ≠ (0, 0) ∧ z.1 * b = z.2 * a := by decide +kernel

set_option maxHeartbeats 1200000 in
-- Matching the explicit coordinate maps with the gluing lemmas exceeds the default limit.
/-- **The unimodular cusp-area pairing at level twenty-three**

For $\Gamma_0(23)$ index the Manin symbols $(i:1)$ by $0\le i<23$ and $(1:0)$ by 23.
Use the relative basis with indices $17,19,20,21,23$. In the two translation cycles
of lengths one and twenty-three, take the gluing matrices $M_iTM_{Ti}^{-1}$,
where $T=\begin{pmatrix}1&1\\0&1\end{pmatrix}$. For each, decompose the path from infinity
to its image of infinity into Farey edges. Its fifth coordinate vanishes; let $w_i$ be
the first four. The total is zero on each cycle. Half the sum of $w_iw_j^t-w_jw_i^t$
over $i$ before $j$ in a common cycle is
$\begin{pmatrix}0&-1&1&-1\\1&0&-1&1\\-1&1&0&-1\\1&-1&1&0\end{pmatrix}$.
It has determinant one. This is a finite alternating form, not the degree of a map
to a particular elliptic curve.

Source: J. E. Cremona, [Algorithms for Modular Elliptic Curves](https://johncremona.github.io/book/fulltext/chapter2.pdf#page=43),
second edition, §2.15, Theorem 2.15.5 and §2.15.3, pp. 49–51. The form is derived here. -/
public theorem the_unimodular_cusp_area_pairing_at_level_twenty_three :
    let idx (c d : ℤ) : Fin 24 :=
      if d % 23 = 0 then 23 else Fin.ofNat 24 ((c * (d % 23) ^ 21) % 23).toNat
    let lift (i : Fin 24) : ℤ × ℤ := if i.val = 23 then (1, 0) else (i.val, 1)
    let sig (i : Fin 24) : Fin 24 :=
      let (c, d) := lift i;
      idx d (-c)
    let rot (i : Fin 24) : Fin 24 :=
      let (c, d) := lift i;
      idx (c + d) (-c)
    let valid (f : Fin 24 → ℚ) : Prop :=
      ∀ i : Fin 24, f i + f (sig i) = 0 ∧ f i + f (rot i) + f (rot (rot i)) = 0
    let free : Fin 5 → Fin 24 := ![17, 19, 20, 21, 23]
    let repr (v : Fin 5 → ℚ) : Fin 24 → ℚ :=
      ![-v 4, 0, v 3, -v 0 + v 1 + -v 2 + v 3, -v 0, -v 1 + v 2, -v 1, -v 2 + v 3, -v 2,
        v 1 + -v 2, -v 0 + v 1 + -v 2, -v 3, -v 3, v 2 + -v 3, -v 1 + v 2 + -v 3,
        v 0 + -v 1 + v 2 + -v 3, v 0 + -v 1 + v 2, v 0, v 1 + -v 2 + v 3, v 1, v 2, v 3, 0,
        v 4]
    let coeff (i : Fin 24) (j : Fin 5) : ℤ := (repr (fun k ↦ if k = j then 1 else 0) i).num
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
    let periodCoord (a b : ℤ) (j : Fin 5) : ℤ :=
      ((edges a b).map (fun (v, w) ↦ coeff (idx (det v w * w.2) v.2) j)).sum
    let mat : Fin 24 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![!![1, 0; 0, 1], !![1, 0; 1, 1], !![1, 0; 2, 1], !![1, 0; 3, 1], !![1, 0; 4, 1],
        !![1, 0; 5, 1], !![1, 0; 6, 1], !![1, 0; 7, 1], !![1, -1; 6, -5], !![0, -1; 1, -5],
        !![1, -1; 3, -2], !![0, -1; 1, -2], !![1, -1; 8, -7], !![0, -1; 1, -7],
        !![1, -1; 4, -3], !![0, -1; 1, -3], !![1, -1; 5, -4], !![0, -1; 1, -4],
        !![1, -1; 7, -6], !![0, -1; 1, -6], !![0, -1; 1, -8], !![1, -1; 2, -1],
        !![0, -1; 1, -1], !![1, -1; 1, 0]]
    let trans (i : Fin 24) : Fin 24 :=
      let (c, d) := lift i;
      idx c (c + d)
    let inv2 (m : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
      !![m 1 1, -m 0 1; -m 1 0, m 0 0]
    let glue (i : Fin 24) : Matrix (Fin 2) (Fin 2) ℤ :=
      mat i * !![1, 1; 0, 1] * inv2 (mat (trans i))
    let w (i : Fin 24) (j : Fin 5) : ℤ := periodCoord ((glue i) 0 0) ((glue i) 1 0) j
    let longO : List (Fin 24) :=
      [1, 12, 8, 6, 14, 4, 10, 3, 18, 7, 21, 2, 16, 5, 20, 13, 19, 9, 17, 15, 11, 22, 23]
    let pairs (l : List (Fin 24)) : List (Fin 24 × Fin 24) :=
      (l.zipIdx).flatMap (fun (i, k) ↦ (l.drop (k + 1)).map (fun j ↦ (i, j)))
    let area2 : Matrix (Fin 4) (Fin 4) ℤ := fun r s ↦
      ((pairs longO).map
          (fun (i, j) ↦
            w i (r.castLE (by decide)) * w j (s.castLE (by decide)) -
              w j (r.castLE (by decide)) * w i (s.castLE (by decide)))).sum
    let form : Matrix (Fin 4) (Fin 4) ℤ :=
      !![0, -1, 1, -1; 1, 0, -1, 1; -1, 1, 0, -1; 1, -1, 1, 0]
    ((∀ f, valid f → f = repr (f ∘ free)) ∧
        (∀ v, valid (repr v) ∧ ∀ j, repr v (free j) = v j)) ∧
      (∀ i : Fin 24,
          (mat i).det = 1 ∧
            idx (mat i 1 0) (mat i 1 1) = i ∧
              (mat i * !![1, -1; 1, 0] = mat (rot i) ∨
                mat i * !![1, -1; 1, 0] = -mat (rot i))) ∧
        (∀ i : Fin 24,
            (glue i).det = 1 ∧
              23 ∣ glue i 1 0 ∧
                (∀ e ∈ edges (glue i 0 0) (glue i 1 0), (det e.1 e.2).natAbs = 1) ∧
                  w i 4 = 0) ∧
          trans 0 = 0 ∧
            longO.length = 23 ∧
              (0 :: longO).Nodup ∧
                (0 :: longO).toFinset = univ ∧
                  longO.map trans = longO.rotate 1 ∧
                    (∀ j : Fin 5, w 0 j = 0 ∧ (longO.map (fun i ↦ w i j)).sum = 0) ∧
                      area2 = 2 • form ∧ form.det = 1 ∧
          ∀ i : Fin 24,
            let a := glue i 0 0
            let b := glue i 1 0
            let z := (path a b).getLastD (0, 0)
            z ≠ (0, 0) ∧ z.1 * b = z.2 * a := by
  intro idx lift sig rot valid free repr coeff conv path edges det periodCoord mat trans inv2
    glue w longO pairs area2 form
  obtain ⟨a, b, c, d, e, f, g, h⟩ := small;
  exact ⟨⟨reduce, param⟩, a, b, c, d, e, f, g, h, twice, detOne, endpoints⟩

end MetaMathlibExt
