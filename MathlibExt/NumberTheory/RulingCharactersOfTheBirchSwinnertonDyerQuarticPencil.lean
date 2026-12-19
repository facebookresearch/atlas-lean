/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Ruling characters of the singular members of a quartic pencil
-/

namespace QuarticPencil
open Matrix Finset
private def mat {K : Type*} [Field K] (l m : K) :
    Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) K :=
  Matrix.fromBlocks !![-m, -(l + 3 * m) / 2; -(l + 3 * m) / 2, -2 * m] 0 0
    (Matrix.diagonal ![-5 * l, l + m, -5 * m])

private def val {K : Type*} [Field K] (l m : K) : K :=
  -(25 : K) / 4 * l * m * (l + m) * (l ^ 2 + 6 * l * m + m ^ 2)

private def q0 {K : Type*} [CommRing K] (x y z s : K) :=
  s ^ 2 - x * y - 5 * z ^ 2

private def q1 {K : Type*} [CommRing K] (x y s t : K) :=
  s ^ 2 - 5 * t ^ 2 - (x + y) * (x + 2 * y)

private lemma determinant {K : Type*} [Field K] [NeZero (2 : K)] (l m : K) :
    (mat l m).det = val l m := by
  have h : (2 : K) ≠ 0 := NeZero.ne _
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h
  unfold mat val
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two_of, Matrix.det_diagonal,
    Fin.prod_univ_three]
  simp; field_simp; ring

private lemma roots {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (5 : K)] (r : K) :
    val r 1 = 0 ↔ r = 0 ∨ r = -1 ∨ r ^ 2 + 6 * r + 1 = 0 := by
  have h : (25 : K) ≠ 0 := by
    rw [show (25 : K) = 5 ^ 2 by norm_num]
    exact pow_ne_zero 2 (NeZero.ne _)
  simp [val, h, or_assoc,
    show (4 : K) ≠ 0 by
      rw [show (4 : K) = 2 ^ 2 by norm_num]
      exact pow_ne_zero _ (NeZero.ne _),
    add_eq_zero_iff_eq_neg]

private lemma simple {K : Type*} [Field K] [NeZero (2 : K)] (r : K)
    (h : r ^ 2 + 6 * r + 1 = 0) :
    r ≠ 0 ∧ r ≠ -1 ∧ 2 * r + 6 ≠ 0 ∧ -r = ((r + 1) / 2) ^ 2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne _
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 ^ 2 by norm_num]
    exact pow_ne_zero _ h2
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8 : K) = 2 ^ 3 by norm_num]
    exact pow_ne_zero _ h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; norm_num at h
  · rintro rfl; apply h4; linear_combination -h
  · intro z; apply h8
    have zz : r + 3 = 0 := by
      apply
        (mul_eq_zero.mp (show 2 * (r + 3) = 0 by linear_combination z)).resolve_left h2
    linear_combination (r + 3) * zz - h
  · field_simp; linear_combination -h

private def minor0 {K : Type*} [Field K] (a b c d e : K) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K :=
  Matrix.fromBlocks !![a, b; b, c] 0 0 (Matrix.diagonal ![d, e])

private lemma minorDet {K : Type*} [Field K] (a b c d e : K) :
    (minor0 a b c d e).det = (a * c - b ^ 2) * d * e := by
  unfold minor0
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two_of, Matrix.det_diagonal,
    Fin.prod_univ_two]
  simp; ring

private lemma vals {K : Type*} [Field K] [NeZero (2 : K)] (r : K)
    (h : r ^ 2 + 6 * r + 1 = 0) :
    (minor0 (0 : K) (-(1 / 2)) 0 (-5) 1).det = 5 * (1 / 2) ^ 2 ∧
      (minor0 (-1 : K) (-(3 / 2)) (-2) 1 (-5)).det = 5 * (1 / 2) ^ 2 ∧
        (minor0 (-1 : K) (-1) (-2) 5 (-5)).det = -1 * 5 ^ 2 ∧
          (minor0 (-1 : K) 0 (-5 * r) (r + 1) (-5)).det =
            (r + 1) * (5 * (r + 1) / 2) ^ 2 := by
  have a : (2 : K) ≠ 0 := NeZero.ne _; simp only [minorDet]
  refine ⟨by field_simp; ring, by field_simp; ring, by ring, ?_⟩; field_simp
  linear_combination -25 * (r + 1) * h

private abbrev pts (K : Type*) :=
  (K × K) ⊕ K ⊕ Unit

private def xy {K : Type*} [Zero K] [One K] : pts K → K × K × K
  | .inl (y, z) => (1, y, z)
  | .inr (.inl z) => (0, 1, z)
  | .inr (.inr _) => (0, 0, 1)

private def squareN {K : Type*} [Field K] [Fintype K] [DecidableEq K] (v : K) : ℕ :=
  ((univ : Finset K).filter (fun x => x ^ 2 = v)).card

private def finiteN (p : ℕ) [Fact p.Prime] : ℕ :=
  ∑ u : pts (ZMod p),
    let (x, y, z) := xy u
    let S := x * y + 5 * z ^ 2
    squareN S * squareN ((S - (x + y) * (x + 2 * y)) / 5)

private abbrev plane (K : Type*) :=
  (pts K × K × K) ⊕ Option K

private def coords {K : Type*} [Zero K] [One K] : plane K → K × K × K × K × K
  | .inl (v, s, t) =>
    let (x, y, z) := xy v
    (x, y, z, s, t)
  | .inr (some t) => (0, 0, 0, 1, t)
  | .inr none => (0, 0, 0, 0, 1)

private def Qs {K : Type*} [Field K] (p : plane K) : K × K :=
  let (a, b, c, s, t) := coords p
  (q0 a b c s, q1 a b s t)

private def inc {K : Type*} [Field K] (u : Option K) (v : K × K) : K :=
  match u with
  | none => v.1
  | some r => r * v.1 + v.2

private def delta {K : Type*} [Field K] [DecidableEq K] (chi : K → ℤ) : Option K → ℤ
  | none => chi 5
  | some r =>
    (if r = 0 then chi 5 else 0) + (if r = -1 then chi (-1) else 0) +
      (if r ^ 2 + 6 * r + 1 = 0 then chi (r + 1) else 0)

private lemma basecard {K : Type*} [Field K] [Fintype K] :
    Fintype.card (plane K) =
      Fintype.card K ^ 4 + Fintype.card K ^ 3 + Fintype.card K ^ 2 + Fintype.card K + 1 :=
  by simp [plane, pts, Fintype.card_option]; ring

private lemma incsum {K : Type*} [Field K] [Fintype K] [DecidableEq K] (v : K × K) :
    (∑ u : Option K, if inc u v = 0 then (1 : ℤ) else 0) =
      1 + (if v = 0 then (Fintype.card K : ℤ) else 0) := by
  obtain ⟨a, b⟩ := v; rw [Fintype.sum_option]; by_cases h : a = 0
  · subst a; by_cases z : b = 0 <;> simp [inc, z]
  · have eq (r : K) : r * a + b = 0 ↔ r = -b / a := by
      rw [eq_div_iff h]
      constructor <;> intro z <;> linear_combination z
    simp [inc, h, eq]

private lemma numeric {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hn : (5 : K) ≠ 0) :
    ((univ : Finset (plane K)).filter fun p => Qs p = 0).card =
      ∑ u : pts K,
        let (x, y, z) := xy u
        let S := x * y + 5 * z ^ 2
        squareN S * squareN ((S - (x + y) * (x + 2 * y)) / 5) := by
  classical
  rw [Finset.card_filter]; change (∑ a : plane K, if Qs a = 0 then 1 else 0) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have edge : ∀ p : Option K, Qs (.inr p) ≠ 0 := by
    rintro (_ | v) <;> simp [Qs, coords, q0, q1, hn]
  simp only [edge, ite_false, sum_const_zero, add_zero]; apply sum_congr rfl; intro u _
  rcases eq : xy u with ⟨a, b, c⟩; dsimp only
  let v := a * b + 5 * c ^ 2; let t := (a + b) * (a + 2 * b)
  have eqn (s d : K) : Qs (.inl (u, s, d)) = 0 ↔ s ^ 2 = v ∧ d ^ 2 = (v - t) / 5 := by
    change (q0 (xy u).1 (xy u).2.1 (xy u).2.2 s, q1 (xy u).1 (xy u).2.1 s d) = (0, 0) ↔ _
    rw [Prod.mk.injEq, eq]; dsimp [q0, q1, v, t]; constructor
    · rintro ⟨h, j⟩; refine ⟨by linear_combination h, (eq_div_iff hn).mpr ?_⟩
      linear_combination h - j
    · rintro ⟨h, j⟩; have z := (eq_div_iff hn).mp j
      exact ⟨by linear_combination h, by linear_combination h - z⟩
  rw [Fintype.sum_prod_type]; simp only [eqn, ite_and]
  simp [sum_ite_irrel, squareN, ← sum_filter]; rfl

private lemma formula {K : Type*} [Field K] [Fintype K] [DecidableEq K] (chi : K → ℤ)
    (count :
      ∀ u : Option K,
        (∑ v : plane K, if inc u (Qs v) = 0 then (1 : ℤ) else 0) =
          (Fintype.card K : ℤ) ^ 3 + Fintype.card K ^ 2 + Fintype.card K + 1 +
            Fintype.card K ^ 2 * delta chi u) :
    (((univ : Finset (plane K)).filter fun p => Qs p = 0).card : ℤ) =
      (Fintype.card K : ℤ) ^ 2 + Fintype.card K + 1 +
        Fintype.card K *
          (2 * chi 5 + chi (-1) +
            ∑ r ∈ univ.filter (fun r : K => r ^ 2 + 6 * r + 1 = 0), chi (r + 1)) := by
  classical
  let q : ℤ := Fintype.card K
  let N : ℤ := ((univ : Finset (plane K)).filter fun p => Qs p = 0).card
  have a :
    (∑ v : plane K, ∑ u : Option K, if inc u (Qs v) = 0 then (1 : ℤ) else 0) =
      Fintype.card (plane K) + q * N := by
    simp only [incsum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [← sum_filter, sum_const]; change _ + (_ : ℤ) * q = _ + q * N; rw [mul_comm _ q]
  have b :
    (∑ u : Option K, delta chi u) =
      2 * chi 5 + chi (-1) +
        ∑ r ∈ univ.filter (fun r : K => r ^ 2 + 6 * r + 1 = 0), chi (r + 1) := by
    rw [Fintype.sum_option]
    simp only [delta, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_filter]
    ring
  rw [sum_comm] at a
  simp only [count, sum_add_distrib, ← mul_sum, b, sum_const, card_univ,
    Fintype.card_option, nsmul_eq_mul] at a
  rw [basecard] at a; push_cast at a; have qp : 0 < q := by dsimp [q]; positivity
  change N = q ^ 2 + q + 1 + q * _; apply mul_left_cancel₀ qp.ne'; dsimp [q] at *
  linear_combination -a

private instance instPencil7 : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private instance instPencil11 : Fact (Nat.Prime 11) :=
  ⟨by decide⟩

private instance instPencil13 : Fact (Nat.Prime 13) :=
  ⟨by decide⟩

private instance instPencil17 : Fact (Nat.Prime 17) :=
  ⟨by decide⟩

private instance instPencil31 : Fact (Nat.Prime 31) :=
  ⟨by decide⟩

private lemma samples :
    finiteN 7 = 36 ∧
      finiteN 11 = 144 ∧ finiteN 13 = 170 ∧ finiteN 17 = 256 ∧ finiteN 31 = 1024 :=
  by decide +kernel

private lemma shape {K : Type*} [Field K] [NeZero (2 : K)] (l m x y z s t : K) :
    l * q0 x y z s + m * q1 x y s t =
      -m * x ^ 2 + 2 * (-(l + 3 * m) / 2) * x * y - 2 * m * y ^ 2 - 5 * l * z ^ 2 +
          (l + m) * s ^ 2 -
        5 * m * t ^ 2 :=
  by unfold q0 q1; field_simp [NeZero.ne (2 : K)]; ring

/-- **Ruling characters in the pencil of a degree-four surface.**
The quadrics are $Q_0=s^2-xy-5z^2$ and $Q_1=s^2-5t^2-(x+y)(x+2y)$.
In odd characteristic different from five, their pencil has determinant
$-25\lambda\mu(\lambda+\mu)(\lambda^2+6\lambda\mu+\mu^2)/4$.
The rank-four quotient discriminants, up to squares, are $5,5,-1$ at
$[1:0],[0:1],[-1:1]$, respectively, and $r+1$ at $[r:1]$ for
$r^2+6r+1=0$. The latter roots are simple and $-r=((r+1)/2)^2$ there.
These signs distinguish the two rulings of a split quadric from a
conjugate pair of rulings.

Over $\mathbf F_q$, use the usual quadric counts: a smooth member has
$q^3+q^2+q+1$ points, and a rank-four member differs from this by
$q^2\chi(d)$ for its quotient discriminant $d$. Double counting gives
$\#S=q^2+q+1+q(2\chi(5)+\chi(-1)+\sum_{r^2+6r+1=0}\chi(r+1))$.
The sum uses only rational roots. Direct enumeration at $7,11,13,17,31$
gives $36,144,170,256,1024$ points without assuming the quadric counts.

Source: B. Viray, [Rational points on surfaces](https://sites.math.washington.edu/~bviray/AWS/AWSLectureNotes_Viray.pdf#page=17),
§5.2, pp. 17–18, and §6.4, p. 24. The quartic surface and the pencil
method come from the notes. The discriminants and counts are derived here. -/
public theorem ruling_characters_of_the_birch_swinnerton_dyer_quartic_pencil :
    (∀ (K : Type) [Field K] [NeZero (2 : K)] [NeZero (5 : K)],
        let M (l m : K) : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) K :=
          Matrix.fromBlocks !![-m, -(l + 3 * m) / 2; -(l + 3 * m) / 2, -2 * m] 0 0
            (Matrix.diagonal ![-5 * l, l + m, -5 * m])
        let H (a b c d e : K) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K :=
          Matrix.fromBlocks !![a, b; b, c] 0 0 (Matrix.diagonal ![d, e])
        (∀ l m, (M l m).det = -25 / 4 * l * m * (l + m) * (l ^ 2 + 6 * l * m + m ^ 2)) ∧
          (∀ r, (M r 1).det = 0 ↔ r = 0 ∨ r = -1 ∨ r ^ 2 + 6 * r + 1 = 0) ∧
            (∀ l m x y z s t : K,
                l * (s ^ 2 - x * y - 5 * z ^ 2) +
                    m * (s ^ 2 - 5 * t ^ 2 - (x + y) * (x + 2 * y)) =
                  -m * x ^ 2 + 2 * (-(l + 3 * m) / 2) * x * y - 2 * m * y ^ 2 -
                        5 * l * z ^ 2 +
                      (l + m) * s ^ 2 -
                    5 * m * t ^ 2) ∧
              (H 0 (-(1 / 2)) 0 (-5) 1).det = 5 * (1 / 2) ^ 2 ∧
                (H (-1) (-(3 / 2)) (-2) 1 (-5)).det = 5 * (1 / 2) ^ 2 ∧
                  (H (-1) (-1) (-2) 5 (-5)).det = -1 * 5 ^ 2 ∧
                    ∀ r : K,
                      r ^ 2 + 6 * r + 1 = 0 →
                        r ≠ 0 ∧
                          r ≠ -1 ∧
                            2 * r + 6 ≠ 0 ∧
                              -r = ((r + 1) / 2) ^ 2 ∧
                                (H (-1) 0 (-5 * r) (r + 1) (-5)).det =
                                  (r + 1) * (5 * (r + 1) / 2) ^ 2) ∧
      (let N (K : Type) [Field K] [Fintype K] [DecidableEq K] : ℕ :=
        let sq (a : K) := ((univ : Finset K).filter fun v => v ^ 2 = a).card
        let P := (K × K) ⊕ K ⊕ Unit
        let v : P → K × K × K := fun p =>
          match p with
          | .inl (y, z) => (1, y, z)
          | .inr (.inl z) => (0, 1, z)
          | .inr (.inr _) => (0, 0, 1)
        ∑ u : P,
          let (x, y, z) := v u
          let S := x * y + 5 * z ^ 2
          sq S * sq ((S - (x + y) * (x + 2 * y)) / 5)
      (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (h5 : (5 : K) ≠ 0)
          (chi : K → ℤ),
          let P := ((K × K) ⊕ K ⊕ Unit)
          let A := (P × K × K) ⊕ Option K
          let v : P → K × K × K := fun p =>
            match p with
            | .inl (y, z) => (1, y, z)
            | .inr (.inl z) => (0, 1, z)
            | .inr (.inr _) => (0, 0, 1)
          let Q : A → K × K := fun a =>
            match a with
            | .inl (p, s, t) =>
              let (x, y, z) := v p
              (s ^ 2 - x * y - 5 * z ^ 2, s ^ 2 - 5 * t ^ 2 - (x + y) * (x + 2 * y))
            | .inr (some t) => (1, 1 - 5 * t ^ 2)
            | .inr none => (0, -5)
          let q : ℤ := Fintype.card K
          let d : Option K → ℤ := fun u =>
            match u with
            | none => chi 5
            | some r =>
              (if r = 0 then chi 5 else 0) + (if r = -1 then chi (-1) else 0) +
                (if r ^ 2 + 6 * r + 1 = 0 then chi (r + 1) else 0)
          (∀ u : Option K,
              (∑ v : A,
                  if
                      (match u with
                        | none => (Q v).1
                        | some r => r * (Q v).1 + (Q v).2) =
                        (0 : K) then
                    (1 : ℤ)
                  else 0) =
                q ^ 3 + q ^ 2 + q + 1 + q ^ 2 * d u) →
            (N K : ℤ) =
              q ^ 2 + q + 1 +
                q *
                  (2 * chi 5 + chi (-1) +
                    ∑ r ∈ univ.filter (fun r : K => r ^ 2 + 6 * r + 1 = 0),
                      chi (r + 1))) ∧
        (let instPencilSample7 : Fact (Nat.Prime 7) := ⟨by decide⟩
        let instPencilSample11 : Fact (Nat.Prime 11) := ⟨by decide⟩
        let instPencilSample13 : Fact (Nat.Prime 13) := ⟨by decide⟩
        let instPencilSample17 : Fact (Nat.Prime 17) := ⟨by decide⟩
        let instPencilSample31 : Fact (Nat.Prime 31) := ⟨by decide⟩
        N (ZMod 7) = 36 ∧
          N (ZMod 11) = 144 ∧
            N (ZMod 13) = 170 ∧ N (ZMod 17) = 256 ∧ N (ZMod 31) = 1024)) := by
  constructor
  · intro K _ _ _ M H
    refine
      ⟨determinant, fun r => (congrArg (· = 0) (determinant r 1)).to_iff.trans (roots r),
        shape, ?_, ?_, ?_, ?_⟩
    · change (minor0 _ _ _ _ _).det = _; rw [minorDet]; field_simp; ring
    · change (minor0 _ _ _ _ _).det = _; rw [minorDet]; field_simp; ring
    · change (minor0 _ _ _ _ _).det = _; rw [minorDet]; ring
    · intro r h; obtain ⟨a, b, c, d⟩ := simple r h; exact ⟨a, b, c, d, (vals r h).2.2.2⟩
  · intro n; refine ⟨?_, samples⟩; intro K _ _ _ h5 chi P A v Q q d counts
    have eq : Q = Qs (K := K) := by
      funext v; rcases v with ⟨v, s, t⟩ | (_ | t)
      · rcases v with (⟨y, z⟩ | z | u) <;> rfl
      · dsimp [Q, Qs, coords, q0, q1]; ring_nf
      · dsimp [Q, Qs, coords, q0, q1]; ring_nf
    have hit (u : Option K) :
      (∑ v : plane K, if inc u (Qs v) = 0 then (1 : ℤ) else 0) =
        (Fintype.card K : ℤ) ^ 3 + Fintype.card K ^ 2 + Fintype.card K + 1 +
          Fintype.card K ^ 2 * delta chi u := by
      calc
        _ =
            (∑ v : A,
              if
                  (match u with
                    | none => (Q v).1
                    | some r => r * (Q v).1 + (Q v).2) =
                    (0 : K) then
                (1 : ℤ)
              else 0) := by
          apply sum_congr rfl; intro v _; have z := congrFun eq v
          cases u <;> simp only [z, inc] <;> split_ifs with hv <;>
            simp_all only [ite_eq_left, ite_false]
        _ = _ := by have z := counts u; cases u <;> exact z
    have h := formula (K := K) chi hit; rw [numeric h5] at h; exact h


end QuarticPencil
