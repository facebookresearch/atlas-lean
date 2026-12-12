/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-! # Relative minimal polynomials of the vectors in a four-dimensional example -/

namespace MetaMathlibExt
open Matrix Polynomial
private abbrev mat (F : Type*) [Field F] : Matrix (Fin 4) (Fin 4) F :=
  !![0, 4, 1, -2; -1, 4, 0, -1; 0, 0, 1, 0; -1, 3, 0, 0]

private abbrev vec (F : Type*) :=
  Fin 4 → F

private abbrev triple (F : Type*) :=
  F × F × F

private abbrev line {F : Type*} [Field F] (v : vec F) :=
  -v 0 + 2 * v 1 - v 2

private abbrev nil {F : Type*} [Field F] (v : vec F) :=
  v 1 + v 2 - v 3

private def coords (F : Type*) [Field F] : vec F ≃ F × triple F
    where
  toFun v := (line v, v 1 - line v, nil v, v 2)
  invFun := fun ⟨l, b, c, d⟩ ↦ ![2 * (b + l) - d - l, b + l, d, b + l + d - c]
  left_inv := by intro v; ext i; fin_cases i <;> simp [line, nil]
  right_inv := by rintro ⟨l, b, c, d⟩; simp [line, nil]; ring_nf; trivial

private lemma action {F : Type*} [Field F] (v : vec F) :
    coords F ((mat F) *ᵥ v) = (2 * (line v), v 1 - line v + nil v, nil v, v 2) := by
  simp [coords, mat, line, nil, dotProduct, Fin.sum_univ_four];
  ring_nf; trivial

private lemma powerEval {F : Type*} [Field F] (p : F[X]) (v : vec F) :
    coords F (((aeval (mat F)) p) *ᵥ v) =
      (p.eval 2 * line v, p.eval 1 * (v 1 - line v) + p.derivative.eval 1 * nil v,
        p.eval 1 * nil v, p.eval 1 * v 2) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C]; change coords F (Matrix.scalar (Fin 4) c *ᵥ v) = _;
    simp [coords, Matrix.scalar_apply, line, nil]; ring_nf; trivial
  | add p q hp
    hq =>
    have add (x y : vec F) : coords F (x + y) = coords F x + coords F y := by
      dsimp [coords, line, nil]; simp only [Prod.mk.injEq];
      ring_nf; trivial
    rw [map_add, Matrix.add_mulVec, add, hp, hq]; simp [Prod.mk.injEq]; ring_nf; trivial
  | monomial n c ih =>
    let q : F[X] := Polynomial.C c * X ^ n;
    have eq : Polynomial.C c * X ^ (n + 1) = X * q := by dsimp [q]; ring
    change coords F (((aeval (mat F)) q) *ᵥ v) = _ at ih; let w := ((aeval (mat F)) q) *ᵥ v
    rw [eq, map_mul, aeval_X, ← Matrix.mulVec_mulVec, action]; change coords F w = _ at ih;
    change (2 * line w, w 1 - line w + nil w, nil w, w 2) = _
    have H :
      line w = q.eval 2 * line v ∧
        w 1 - line w = q.eval 1 * (v 1 - line v) + q.derivative.eval 1 * nil v ∧
          nil w = q.eval 1 * nil v ∧ w 2 = q.eval 1 * v 2 :=
      by
      change (line w, w 1 - line w, nil w, w 2) = (_, _, _, _) at ih;
      simpa only [Prod.mk.injEq] using ih
    rw [H.2.1, H.1, H.2.2.1, H.2.2.2]; simp [Polynomial.derivative_mul]; ring_nf; trivial

private lemma doubleRoot {F : Type*} [Field F] (p : F[X]) :
    (X - C (1 : F)) ^ 2 ∣ p ↔ p.eval 1 = 0 ∧ p.derivative.eval 1 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩; simp [pow_two, Polynomial.derivative_mul]
  · rintro ⟨H, D⟩; obtain ⟨q, E⟩ := (Polynomial.dvd_iff_isRoot).mpr (show p.IsRoot 1 from H)
    have Q : q.eval 1 = 0 := by rw [E, Polynomial.derivative_mul] at D; simpa using D
    obtain ⟨r, R⟩ := (Polynomial.dvd_iff_isRoot).mpr (show q.IsRoot 1 from Q); use r;
    rw [E, R]; ring

private def exp1 {F : Type*} [Field F] [DecidableEq F] (u : triple F) : ℕ :=
  if u.2.1 ≠ 0 then 2 else if u.1 = 0 ∧ u.2.2 = 0 then 0 else 1

private def exp2 {F : Type*} [Field F] [DecidableEq F] (l : F) : ℕ :=
  if l = 0 then 0 else 1

private lemma criterion {F : Type*} [Field F] [DecidableEq F] (p : F[X]) (v : vec F) :
    ((aeval (mat F)) p) *ᵥ v = 0 ↔
      (X - C 1) ^ exp1 (coords F v).2 * (X - C 2) ^ exp2 (line v) ∣ p := by
  have cop : IsCoprime (X - C (1 : F)) (X - C (2 : F)) :=
    ⟨1, -1, by rw [show (2 : F) = 1 + 1 by ring, map_add]; simp⟩
  have iff' {a b : ℕ} :
    (X - C (1 : F)) ^ a * (X - C 2) ^ b ∣ p ↔ (X - C 1) ^ a ∣ p ∧ (X - C 2) ^ b ∣ p :=
    ⟨fun d ↦ ⟨(dvd_mul_right ..).trans d, (dvd_mul_left ..).trans d⟩, fun ⟨s, t⟩ ↦
      cop.pow.mul_dvd s t⟩
  rw [iff', ← (coords F).injective.eq_iff, powerEval,
    show coords F (0 : vec F) = (0, 0, 0, 0) by simp [coords, line, nil]]
  simp only [Prod.mk.injEq]; let a := p.eval 1; let b := p.derivative.eval 1;
  let c := p.eval 2
  change
    c * line v = 0 ∧ a * (v 1 - line v) + b * nil v = 0 ∧ a * nil v = 0 ∧ a * v 2 = 0 ↔
      (X - C 1) ^ (if nil v ≠ 0 then 2 else if v 1 - line v = 0 ∧ v 2 = 0 then 0 else 1) ∣ p ∧
        (X - C 2) ^ (if line v = 0 then 0 else 1) ∣ p
  have two (x y : F) : (x * y = 0) ↔ x = 0 ∨ y = 0 := mul_eq_zero
  have second : c * line v = 0 ↔ (X - C 2) ^ (if line v = 0 then 0 else 1) ∣ p := by
    by_cases l : line v = 0 <;> simp [l, c, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  rw [← second, and_comm]; apply and_congr_left; intro _
  by_cases n : nil v = 0
  · by_cases h : v 1 - line v = 0 ∧ v 2 = 0
    · simp [n, h]
    · simp only [n, ne_eq, not_true_eq_false, ite_false, h, pow_one, mul_zero, add_zero,
        Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; change _ ↔ a = 0;
      constructor
      · rintro ⟨B, _, D⟩; by_contra N;
        exact h ⟨(mul_eq_zero.mp B).resolve_left N, (mul_eq_zero.mp D).resolve_left N⟩
      · rintro Z; simp [Z]
  · rw [ite_eq_left n, doubleRoot];
    change _ ↔ a = 0 ∧ b = 0; constructor
    · rintro ⟨B, C, _⟩; have A := (mul_eq_zero.mp C).resolve_right n;
      rw [A, zero_mul, zero_add] at B; exact ⟨A, (mul_eq_zero.mp B).resolve_right n⟩
    · rintro ⟨h, g⟩; simp [h, g]

private lemma freq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : Fin 3) (b : Fin 2) :
    {v : vec F | exp1 (coords F v).2 = a.val ∧ exp2 (line v) = b.val}.ncard =
      ![1, (Fintype.card F) ^ 2 - 1, (Fintype.card F) ^ 3 - (Fintype.card F) ^ 2] a *
        ![1, Fintype.card F - 1] b := by
  classical
  let q := Fintype.card F; let Z : Set F := {0}; let U := (Set.univ : Set F); let N := U \ Z
  have u : U.ncard = q := by simp [U, q, Nat.card_eq_fintype_card]
  have z : Z.ncard = 1 := Set.ncard_singleton _;
  have n : N.ncard = q - 1 := by
    dsimp only [N];
    rw [Set.ncard_sdiff (Set.subset_univ _), u, z]
  have L :
    {v : vec F | exp1 (coords F v).2 = a.val ∧ exp2 (line v) = b.val}.ncard =
      ({l : F | exp2 l = b.val} ×ˢ {x : triple F | exp1 x = a.val}).ncard :=
    by
    apply Set.ncard_congr' (Equiv.subtypeEquiv (coords F) ?_); intro x;
    change _ ∧ _ ↔ _ ∧ _; exact and_comm
  have sec : {l : F | exp2 l = b.val}.ncard = ![1, q - 1] b := by
    fin_cases b
    · change {l : F | exp2 l = 0}.ncard = 1;
      rw [show {l : F | exp2 l = 0} = Z by ext x; by_cases h : x = 0 <;> simp [exp2, Z, h], z]
    · change {l : F | exp2 l = 1}.ncard = q - 1;
      rw [show {l : F | exp2 l = 1} = N by
          ext x;
          by_cases h : x = 0 <;> simp [exp2, N, U, Z, h],
        n]
  have e0 : {x : triple F | exp1 x = 0} = Z ×ˢ (Z ×ˢ Z) := by
    ext ⟨l, c, d⟩;
    by_cases hc : c = 0 <;> by_cases hl : l = 0 <;> by_cases hd : d = 0 <;>
      simp [exp1, Z, hc, hl, hd]
  have e1 : {x : triple F | exp1 x = 1} = (U ×ˢ (Z ×ˢ U)) \ (Z ×ˢ (Z ×ˢ Z)) := by
    ext ⟨l, c, d⟩;
    by_cases hc : c = 0 <;> by_cases hl : l = 0 <;> by_cases hd : d = 0 <;>
      simp [exp1, Z, U, hc, hl, hd]
  have e2 : {x : triple F | exp1 x = 2} = U ×ˢ (N ×ˢ U) := by
    ext ⟨l, c, d⟩;
    by_cases h : c = 0 <;> by_cases g : l = 0 ∧ d = 0 <;> simp [exp1, Z, N, U, h, g]
  have first : {x : triple F | exp1 x = a.val}.ncard = ![1, q ^ 2 - 1, q ^ 3 - q ^ 2] a := by
    fin_cases a
    · rw [e0]; simp [Set.ncard_prod, z]
    · rw [e1,
        Set.ncard_sdiff
          (by rintro ⟨l, c, d⟩ ⟨_, C, _⟩; exact ⟨Set.mem_univ _, C, Set.mem_univ _⟩)];
      simp [Set.ncard_prod, z, u, pow_two]
    · rw [e2]; simp only [Set.ncard_prod, u, n]; change q * ((q - 1) * q) = q ^ 3 - q ^ 2;
      rw [Nat.sub_mul, Nat.mul_sub, one_mul]; congr 1 <;> ring
  rw [L, Set.ncard_prod, first, sec, mul_comm]

/-- **Relative minimal polynomials in a four-by-four integral example.**
Let $A=\begin{pmatrix}0&4&1&-2\\-1&4&0&-1\\0&0&1&0\\-1&3&0&0\end{pmatrix}$. Over a finite field with
$q$ elements, the monic polynomial of least degree annihilating a vector $v$ under $A$ is
$(T-1)^a(T-2)^b$. For $a=0,1,2$ the multiplicities $1,q²-1,q³-q²$ are multiplied independently by
$1$ or $q-1$ for $b=0$ or $1$. The counts include the zero vector. The second coordinate vector
loses its factor $T-2$ precisely in characteristic two; the third retains the full polynomial over
every finite field.

Source: K. Conrad, [*The Minimal Polynomial and Some Applications*](https://kconrad.math.uconn.edu/blurbs/linmultialg/minpolyandappns.pdf),
Example 7.3, p. 14, for the matrix and its minimal polynomial. The vector counts and their
behavior under reduction are derived here. -/
public theorem relative_minimal_polynomials_of_the_vectors_in_conrads_four_by_four_example
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    let A : Matrix (Fin 4) (Fin 4) F := !![0, 4, 1, -2; -1, 4, 0, -1; 0, 0, 1, 0; -1, 3, 0, 0]
    let l (v : Fin 4 → F) := -v 0 + 2 * v 1 - v 2;
    let c (v : Fin 4 → F) := v 1 + v 2 - v 3
    let a (v : Fin 4 → F) : ℕ :=
      if c v ≠ 0 then 2 else if v 1 - l v = 0 ∧ v 2 = 0 then 0 else 1
    let b (v : Fin 4 → F) : ℕ := if l v = 0 then 0 else 1
    let q := Fintype.card F
    (∀ v : Fin 4 → F,
        ∀ p : F[X], (aeval A p) *ᵥ v = 0 ↔ (X - C 1) ^ (a v) * (X - C 2) ^ (b v) ∣ p) ∧
      (∀ i : Fin 3,
          ∀ j : Fin 2,
            {v : Fin 4 → F | a v = i.val ∧ b v = j.val}.ncard =
              ![1, q ^ 2 - 1, q ^ 3 - q ^ 2] i * ![1, q - 1] j) ∧
        a ![0, 1, 0, 0] = 2 ∧
          (b ![0, 1, 0, 0] = 0 ↔ (2 : F) = 0) ∧ a ![0, 0, 1, 0] = 2 ∧ b ![0, 0, 1, 0] = 1 :=
  by intro A l c a b q; refine ⟨fun v p ↦ criterion p v, freq, ?_⟩; simp [a, b, l, c]

end MetaMathlibExt
