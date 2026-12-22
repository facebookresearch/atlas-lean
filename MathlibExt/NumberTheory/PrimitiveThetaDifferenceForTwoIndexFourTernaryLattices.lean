/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# Primitive coefficients of two ternary theta series
-/

namespace TernaryThetaDifference
open Finset
private abbrev V :=
  ℤ × ℤ × ℤ

private def off (b : Bool) (x y : ℤ) : ℤ :=
  if b then 2 * x + 2 * y else 0

private def emb (b : Bool) (v : V) : V :=
  let (x, y, t) := v
  (x, y, off b x y + 4 * t)

private def Q (b : Bool) (v : V) : ℤ :=
  let (x, y, z) := emb b v
  x ^ 2 + y ^ 2 + z ^ 2

private def prim (v : V) : Bool :=
  let (x, y, t) := v
  decide ((x.gcd y).gcd t.natAbs = 1)

private def sect (b s : Bool) (x y z : ℤ) : Bool :=
  let t := (z - off b x y) / 4
  decide (4 ∣ z - off b x y) && (!s || prim (x, y, t))

private def box (n : ℕ) : Finset ℤ :=
  Icc (-(n.sqrt : ℤ)) (n.sqrt : ℤ)

private def cand (n : ℕ) (x y : ℤ) : Finset ℤ :=
  let m : ℤ := n - x ^ 2 - y ^ 2
  let t : ℤ := m.toNat.sqrt
  if t ^ 2 = m then {t, -t} else ∅

private lemma zmem (n : ℕ) (x y z : ℤ) : z ∈ cand n x y ↔ x ^ 2 + y ^ 2 + z ^ 2 = n := by
  let m : ℤ := n - x ^ 2 - y ^ 2; let t : ℤ := m.toNat.sqrt
  by_cases eq : t ^ 2 = m
  · simp only [cand,
      show ((Int.toNat ((n : ℤ) - x ^ 2 - y ^ 2)).sqrt : ℤ) ^ 2 = (n : ℤ) - x ^ 2 - y ^ 2
          from eq,
      ite_true, mem_insert, mem_singleton]; change z = t ∨ z = -t ↔ _; constructor
    · rintro (rfl | rfl) <;> dsimp [m] at eq <;> nlinarith
    · intro h
      have h1 : (z - t) * (z + t) = 0 := by dsimp [m] at eq; linear_combination h - eq
      rcases mul_eq_zero.mp h1 with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · simp only [cand,
      show ¬((Int.toNat ((n : ℤ) - x ^ 2 - y ^ 2)).sqrt : ℤ) ^ 2 = (n : ℤ) - x ^ 2 - y ^ 2
          from eq,
      ite_false, notMem_empty, false_iff]; intro h; apply eq
    have hm : m = z ^ 2 := by dsimp [m]; linear_combination -h
    dsimp [t]
    rw [hm,
      show (z ^ 2).toNat = z.natAbs ^ 2 by
        exact_mod_cast
          (by
            simpa only [Int.natCast_pow, Int.natCast_natAbs, sq_abs] using
              (Int.toNat_of_nonneg (sq_nonneg z)) :
            ((z ^ 2).toNat : ℤ) = (z.natAbs : ℤ) ^ 2),
      sq (z.natAbs), Nat.sqrt_eq]
    simp

private lemma inBox {x : ℤ} {n : ℕ} (h : x ^ 2 ≤ (n : ℤ)) : x ∈ box n := by
  have hn : x.natAbs ^ 2 ≤ n := by
    exact_mod_cast
      (show (x.natAbs : ℤ) ^ 2 ≤ (n : ℤ) by
        simpa only [Int.natCast_natAbs, sq_abs] using h)
  have e := Nat.le_sqrt.mpr (show x.natAbs * x.natAbs ≤ n by simpa [sq] using hn)
  apply mem_Icc.mpr; have e' : (x.natAbs : ℤ) ≤ n.sqrt := by exact_mod_cast e
  rw [Int.natCast_natAbs] at e'; exact abs_le.mp e'

private def shell (b s : Bool) (n : ℕ) : Finset V :=
  (box n).biUnion fun x =>
    (box n).biUnion fun y =>
      ((cand n x y).filter fun z => sect b s x y z).image fun z => (x, y, z)

private lemma entry (b s : Bool) (n : ℕ) (x y z : ℤ) :
    (x, y, z) ∈ shell b s n ↔
      x ^ 2 + y ^ 2 + z ^ 2 = n ∧
        4 ∣ z - off b x y ∧ (s = true → prim (x, y, (z - off b x y) / 4) = true) := by
  simp only [shell, mem_biUnion, mem_image, mem_filter, Prod.mk.injEq]; constructor
  · rintro ⟨_, _, _, _, _, ⟨h, v⟩, rfl, rfl, rfl⟩
    exact ⟨(zmem ..).mp h, by cases s <;> simpa [sect] using v⟩
  · rintro ⟨h, r, t⟩
    refine
      ⟨x, inBox (by nlinarith [sq_nonneg y, sq_nonneg z]), y,
        inBox (by nlinarith [sq_nonneg x, sq_nonneg z]), z, ⟨(zmem ..).mpr h, ?_⟩, rfl,
        rfl, rfl⟩
    cases s <;> simpa [sect] using And.intro r t

private noncomputable def count (b s : Bool) (n : ℕ) : ℕ :=
  Nat.card { v : V // Q b v = n ∧ (s = true → prim v = true) }

private lemma shellEq (b s : Bool) (n : ℕ) : count b s n = (shell b s n).card := by
  let e : { v : V // Q b v = n ∧ (s = true → prim v = true) } ≃ ↥(shell b s n) :=
    {
      toFun := fun ⟨⟨x, y, t⟩, h, j⟩ =>
        ⟨emb b (x, y, t),
          (entry ..).mpr
            ⟨h, ⟨t, by ring⟩, by simpa [emb, Int.mul_ediv_cancel_left] using j⟩⟩,
      invFun := fun ⟨⟨x, y, z⟩, h⟩ => by
        obtain ⟨q, d, s'⟩ := (entry ..).mp h
        exact
          ⟨(x, y, (z - off b x y) / 4), by
            dsimp [Q, emb]; rw [Int.mul_ediv_cancel' d]
            convert q using 1; ring, s'⟩,
      left_inv := by rintro ⟨⟨x, y, t⟩, h⟩; apply Subtype.ext; simp [emb],
      right_inv := by
        rintro ⟨⟨x, y, z⟩, h⟩; apply Subtype.ext; dsimp [emb]
        rw [Int.mul_ediv_cancel' ((entry ..).mp h).2.1]; simp }
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

private def fast (b s : Bool) (n : ℕ) : ℕ :=
  ∑ x ∈ box n,
    ∑ y ∈ box n,
      let d : ℤ := n - x ^ 2 - y ^ 2
      let z : ℤ := d.toNat.sqrt
      if z ^ 2 = d then
        (if sect b s x y z then 1 else 0) + (if z ≠ 0 ∧ sect b s x y (-z) then 1 else 0)
      else 0

private lemma countFast (b s : Bool) (n : ℕ) : count b s n = fast b s n := by
  rw [shellEq]
  let Z (x y : ℤ) : Finset V :=
    ((cand n x y).filter fun z => sect b s x y z).image fun z => (x, y, z)
  let Y (x : ℤ) : Finset V := (box n).biUnion fun y => Z x y
  have hx : ∀ x ∈ box n, ∀ u ∈ box n, x ≠ u → Disjoint (Y x) (Y u) := by
    intro x _ u _ neq; apply disjoint_left.mpr; intro v h j
    obtain ⟨y, _, h⟩ := mem_biUnion.mp h; obtain ⟨z, _, e⟩ := mem_image.mp h
    obtain ⟨y, _, h⟩ := mem_biUnion.mp j; obtain ⟨z, _, f⟩ := mem_image.mp h
    exact neq (congrArg Prod.fst (e.trans f.symm))
  have hy (x : ℤ) : ∀ y ∈ box n, ∀ u ∈ box n, y ≠ u → Disjoint (Z x y) (Z x u) := by
    intro y _ u _ neq; apply disjoint_left.mpr; intro v h j
    obtain ⟨z, _, e⟩ := mem_image.mp h; obtain ⟨z, _, f⟩ := mem_image.mp j
    exact neq (congrArg (fun w : V => w.2.1) (e.trans f.symm))
  change ((box n).biUnion Y).card = _; rw [card_biUnion hx]; apply sum_congr rfl
  intro x _; change ((box n).biUnion (Z x)).card = _; rw [card_biUnion (hy x)]
  apply sum_congr rfl; intro y _; dsimp only [Z]
  rw [card_image_of_injective _ (fun _ _ h => congrArg (fun w : V => w.2.2) h)]
  let d : ℤ := n - x ^ 2 - y ^ 2; let z : ℤ := d.toNat.sqrt
  change
    ((if z ^ 2 = d then ({z, -z} : Finset ℤ) else ∅).filter
          (fun t => sect b s x y t = true)).card =
      (if z ^ 2 = d then
        (if sect b s x y z then 1 else 0) +
          (if z ≠ 0 ∧ sect b s x y (-z) = true then 1 else 0)
      else 0)
  by_cases h : z ^ 2 = d
  · simp only [h, ite_true]; by_cases e : z = 0
    · rw [e]; cases hv : sect b s x y 0 <;> simp [hv, filter_singleton]
    · have ne : z ≠ -z := by omega
      by_cases hp : sect b s x y z = true <;> by_cases hn : sect b s x y (-z) = true <;>
        simp [filter_insert, filter_singleton, ne, e, hp, hn]
  · simp [h]

private def sign (t : ℕ) : ℤ :=
  if t % 4 = 1 then 1 else -1

private def oddDiff (s : Bool) (t : ℕ) : ℚ :=
  4 * (sign t : ℚ) * t * (if s then ∏ p ∈ t.primeFactors, (1 - (sign p : ℚ) / p) else 1)

private def expect (s : Bool) (n : ℕ) : ℚ :=
  let t := n.sqrt
  if t * t = n ∧ t % 2 = 1 then oddDiff s t
  else if s ∧ t * t = n ∧ t % 4 = 2 then -oddDiff true (t / 2) else 0

private def fastDiff (b : Bool) (n : ℕ) : ℚ :=
  (fast false b n : ℚ) - fast true b n

private def values : Fin 8 → ℕ :=
  ![9, 25, 36, 49, 81, 100, 225, 400]

private def pairs : Fin 8 → ℕ × ℕ :=
  ![(0, 16), (16, 0), (16, 0), (0, 32), (48, 0), (0, 16), (0, 64), (8, 8)]

private def batch (a : ℕ) : Prop :=
  ∀ i : Fin 20,
    ∀ s : Bool, fastDiff s (20 * a + i.val + 1) = expect s (20 * a + i.val + 1)

private lemma segment0 : batch 0 := by unfold batch; decide +kernel

private lemma segment1 : batch 1 := by unfold batch; decide +kernel

private lemma segment2 : batch 2 := by unfold batch; decide +kernel

private lemma segment3 : batch 3 := by unfold batch; decide +kernel

private lemma segment4 : batch 4 := by unfold batch; decide +kernel

private lemma segment5 : batch 5 := by unfold batch; decide +kernel

private lemma segment6 : batch 6 := by unfold batch; decide +kernel

private lemma segment7 : batch 7 := by unfold batch; decide +kernel

private lemma segment8 : batch 8 := by unfold batch; decide +kernel

private lemma segment9 : batch 9 := by unfold batch; decide +kernel

private lemma segment10 : batch 10 := by unfold batch; decide +kernel

private lemma segment11 : batch 11 := by unfold batch; decide +kernel

private lemma segment12 : batch 12 := by unfold batch; decide +kernel

private lemma segment13 : batch 13 := by unfold batch; decide +kernel

private lemma segment14 : batch 14 := by unfold batch; decide +kernel

private lemma segment15 : batch 15 := by unfold batch; decide +kernel

private lemma segment16 : batch 16 := by unfold batch; decide +kernel

private lemma segment17 : batch 17 := by unfold batch; decide +kernel

private lemma segment18 : batch 18 := by unfold batch; decide +kernel

private lemma segment19 : batch 19 := by unfold batch; decide +kernel

private lemma allDiff (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 400) (s : Bool) :
    fastDiff s n = expect s n := by
  have every (i : Fin 20) : batch i.val := by
    fin_cases i
    · exact segment0
    · exact segment1
    · exact segment2
    · exact segment3
    · exact segment4
    · exact segment5
    · exact segment6
    · exact segment7
    · exact segment8
    · exact segment9
    · exact segment10
    · exact segment11
    · exact segment12
    · exact segment13
    · exact segment14
    · exact segment15
    · exact segment16
    · exact segment17
    · exact segment18
    · exact segment19
  let u : Fin 20 := ⟨(n - 1) / 20, by omega⟩; let v : Fin 20 := ⟨(n - 1) % 20, by omega⟩
  have eq : 20 * u.val + v.val + 1 = n := by dsimp [u, v]; omega
  have vtrue := every u v s; rw [eq] at vtrue; exact vtrue

private lemma samples :
    ∀ i : Fin 8, (fast false true (values i), fast true true (values i)) = pairs i := by
  decide +kernel

private lemma factor (x y z : ℤ) :
    (if 4 ∣ z then (1 : ℤ) else 0) - (if 4 ∣ z - 2 * x - 2 * y then 1 else 0) =
      if (x + y) % 2 = 1 ∧ 2 ∣ z then (if (z / 2) % 2 = 0 then 1 else -1) else 0 :=
  by split_ifs <;> omega

/-- **A primitive theta difference for two ternary lattices.**
In the lattice $\mathbf Z^3$ with norm $x^2+y^2+z^2$, take
$L_0=\{z\equiv0\pmod4\}$ and $L_1=\{z\equiv2x+2y\pmod4\}$. Their forms
are $x^2+y^2+16t^2$ and $x^2+y^2+(2x+2y+4t)^2$. Count all signed vectors
and, separately, the primitive vectors with $\gcd(x,y,t)=1$ in the
coordinates of their own lattice. Let $D(n)$ be the first count minus
the second lattice's count, and $D^*(n)$ the corresponding primitive difference.

For $1\le n\le400$, $D(n)=4\chi_4(u)u$ at odd squares $n=u^2$, and
vanishes elsewhere. Here $\chi_4(u)$ is $1$ at $u=1\pmod4$ and $-1$ at
$u=3\pmod4$. In the same range,
$D^*(u^2)=4\chi_4(u)u\prod_{p\mid u}(1-\chi_4(p)/p)$ for odd $u$,
$D^*(4u^2)=-D^*(u^2)$, and all other primitive differences vanish.
For $n=9,25,36,49,81,100,225,400$ the primitive counts in $L_0,L_1$ are
$(0,16),(16,0),(16,0),(0,32),(48,0),(0,16),(0,64),(8,8)$.
The congruence conditions cancel when $x+y$ is even; when $x+y$ is odd
and $z=2s$, their signed difference is $(-1)^s$. This explains the
factorization before truncation without asserting the coefficient formulas
outside the finite range.

Source: J. Hanke, [Quadratic Forms and Automorphic Forms](https://swc-math.github.io/aws/2009/09HankeNotes.pdf#page=25),
§§2.1 and 2.5, pp. 25–26 and 32–33. The theta coefficients count lattice
vectors. The two explicit lattices and their finite differences are derived here. -/
public theorem primitive_theta_difference_for_two_index_four_ternary_lattices :
    let Q (b : Bool) (x y t : ℤ) : ℤ :=
      x ^ 2 + y ^ 2 + ((if b then 2 * x + 2 * y else 0) + 4 * t) ^ 2
    let R (b s : Bool) (n : ℕ) : ℕ :=
      Nat.card
        { v : ℤ × ℤ × ℤ //
          Q b v.1 v.2.1 v.2.2 = n ∧ (s = true → (v.1.gcd v.2.1).gcd v.2.2.natAbs = 1) }
    let chi (u : ℕ) : ℤ := if u % 4 = 1 then 1 else -1
    let D (s : Bool) (u : ℕ) : ℚ :=
      4 * (chi u : ℚ) * u *
        (if s then ∏ p ∈ u.primeFactors, (1 - (chi p : ℚ) / p) else 1)
    (∀ x y z : ℤ,
        (if 4 ∣ z then (1 : ℤ) else 0) - (if 4 ∣ z - 2 * x - 2 * y then 1 else 0) =
          if (x + y) % 2 = 1 ∧ 2 ∣ z then (if (z / 2) % 2 = 0 then 1 else -1) else 0) ∧
      (∀ n : ℕ,
          1 ≤ n →
            n ≤ 400 →
              ∀ s : Bool,
                (R false s n : ℚ) - R true s n =
                  (let u := n.sqrt
                  if u * u = n ∧ u % 2 = 1 then D s u
                  else if s ∧ u * u = n ∧ u % 4 = 2 then -D true (u / 2) else 0)) ∧
        (∀ i : Fin 8,
          let n := ![9, 25, 36, 49, 81, 100, 225, 400] i
          (R false true n, R true true n) =
            ![(0, 16), (16, 0), (16, 0), (0, 32), (48, 0), (0, 16), (0, 64), (8, 8)] i) := by
  intro Q R chi D
  have eq (b s : Bool) (n : ℕ) : R b s n = fast b s n := by
    trans count b s n
    · apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro v; obtain ⟨x, y, t⟩ := v
      apply and_congr_right; intro _
      simp only [prim, decide_eq_true_eq]
    · exact countFast ..
  refine ⟨factor, ?_, ?_⟩
  · intro n hn hi s; rw [eq, eq]; exact allDiff n hn hi s
  · intro i n; rw [eq, eq]; exact samples i


end TernaryThetaDifference
