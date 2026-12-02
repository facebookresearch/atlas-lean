/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Ring.Parity
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles

/-!
# Descendants and cycles in the digraph `G(2n, -2n + a)`

The descendants after a positive number of edges are characterized by two ranges of
coefficients of the offset, with the extreme coefficients stated separately.
For odd natural `a`, the cycles are classified by their one-vertex loops and the range
`0 ≤ m`, `2 * m < a` of cyclic vertices. When `a = t * a'` for natural `t` and `a'`,
multiplication by `t` preserves and reflects cycles from offset `a'` to offset `a`.

## References

* Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
  Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Proposition 1
  and Theorem 7, pp. 12–14. https://math.colgate.edu/~integers/aa107/aa107.pdf
* The scaling clause uses `ecsd_cycle_map_mul_iff` from
  `MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles`.
-/

namespace MetaMathlibExt

private theorem isKDescendant_first (R : ℤ → ℤ → Prop) (k : ℕ) (m n : ℤ) :
    IsKDescendant R (k + 1) m n ↔ ∃ x, R m x ∧ IsKDescendant R k x n := by
  induction k generalizing n with
  | zero => simp [IsKDescendant]
  | succ k ih =>
    change (∃ y, IsKDescendant R (k + 1) m y ∧ R y n) ↔
      ∃ x, R m x ∧ ∃ y, IsKDescendant R k x y ∧ R y n
    simp only [ih]
    constructor
    · rintro ⟨y, ⟨x, hmx, hxy⟩, hyn⟩
      exact ⟨x, hmx, y, hxy, hyn⟩
    · rintro ⟨x, hmx, y, hxy, hyn⟩
      exact ⟨y, ⟨x, hmx, hxy⟩, hyn⟩

private theorem descendants_ranges (a m n : ℤ) (k : ℕ) :
    IsKDescendant (ecsdAdj ![2, -2] ![0, a]) (k + 1) m n ↔
      (∃ b : ℕ, b < 2 ^ k ∧ n = 2 ^ (k + 1) * m - b * a) ∨
      (∃ b : ℕ, 1 ≤ b ∧ b ≤ 2 ^ k ∧ n = -(2 ^ (k + 1) * m - b * a)) := by
  induction k generalizing m with
  | zero =>
    rw [isKDescendant_one, ecsdAdj_two]
    simp only [pow_zero, add_zero]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨0, by omega, by simpa using h⟩
      · exact Or.inr ⟨1, by omega, by omega, by simpa [sub_eq_add_neg, add_comm] using h⟩
    · rintro (⟨b, hb, h⟩ | ⟨b, hb, hb', h⟩)
      · have : b = 0 := by omega
        subst b
        exact Or.inl (by simpa using h)
      · have : b = 1 := by omega
        subst b
        exact Or.inr (by simpa [sub_eq_add_neg, add_comm] using h)
  | succ k ih =>
    rw [isKDescendant_first]
    simp only [ecsdAdj_two, add_zero, or_and_right, exists_or, exists_eq_left]
    rw [ih, ih]
    have hpow : (2 : ℤ) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
      rw [pow_succ, mul_comm]
    have hbound : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by
      rw [pow_succ, mul_comm]
    have hcast : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 ^ (k + 1) := by
      simp
    constructor
    · rintro ((⟨b, hb, h⟩ | ⟨b, hb, hb', h⟩) | (⟨b, hb, h⟩ | ⟨b, hb, hb', h⟩))
      · refine Or.inl ⟨b, by omega, ?_⟩
        rw [h, hpow]
        ring
      · refine Or.inr ⟨b, hb, by omega, ?_⟩
        rw [h, hpow]
        ring
      · refine Or.inr ⟨2 ^ (k + 1) - b, by omega, by omega, ?_⟩
        rw [h, hpow, Nat.cast_sub (by omega), hcast]
        ring
      · refine Or.inl ⟨2 ^ (k + 1) - b, by omega, ?_⟩
        rw [h, hpow, Nat.cast_sub (by omega), hcast]
        ring
    · rintro (⟨b, hb, h⟩ | ⟨b, hb, hb', h⟩)
      · by_cases hsmall : b < 2 ^ k
        · refine Or.inl (Or.inl ⟨b, hsmall, ?_⟩)
          rw [h, hpow]
          ring
        · refine Or.inr (Or.inr ⟨2 ^ (k + 1) - b, by omega, by omega, ?_⟩)
          rw [h, hpow, Nat.cast_sub (by omega), hcast]
          ring
      · by_cases hsmall : b ≤ 2 ^ k
        · refine Or.inl (Or.inr ⟨b, hb, hsmall, ?_⟩)
          rw [h, hpow]
          ring
        · refine Or.inr (Or.inl ⟨2 ^ (k + 1) - b, by omega, ?_⟩)
          rw [h, hpow, Nat.cast_sub (by omega), hcast]
          ring

/-- **Descendants in the digraph $G(2n, -2n + a)$.** Let $a$ and $m$ be integers and let
$k \ge 1$. In the digraph $G(2n, -2n + a)$ on $\mathbb{Z}$, with an edge $x \to 2x$ and an edge
$x \to -2x + a$ for every integer $x$, the $k$-descendants of $m$ (the ends of directed walks of
exactly $k$ edges from $m$) are exactly the integers $2^k m$, the integers $2^k m - ba$ and
$-(2^k m - ba)$ for natural numbers $b$ with $1 \le b < 2^{k-1}$, and $-(2^k m - 2^{k-1} a)$.

This holds for every integer $a$, not only for odd $a$, for which $G(2n, -2n + a)$ is an exact
covering system digraph.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Proposition 1
(`integers-2026-A107-prop-1`). -/
public theorem ecsd_two_neg_two_descendants (a m n : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    IsKDescendant (ecsdAdj ![2, -2] ![0, a]) k m n ↔
      n = 2 ^ k * m ∨
        (∃ b : ℕ, 1 ≤ b ∧ b < 2 ^ (k - 1) ∧
          (n = 2 ^ k * m - b * a ∨ n = -(2 ^ k * m - b * a))) ∨
        n = -(2 ^ k * m - 2 ^ (k - 1) * a)
    := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [descendants_ranges]
  have hpos : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
  constructor
  · rintro (⟨b, hb, h⟩ | ⟨b, hb, hb', h⟩)
    · by_cases hz : b = 0
      · subst b
        exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inl ⟨b, by omega, hb, Or.inl h⟩)
    · by_cases heq : b = 2 ^ j
      · subst b
        exact Or.inr (Or.inr (by simpa using h))
      · exact Or.inr (Or.inl ⟨b, hb, by omega, Or.inr h⟩)
  · rintro (h | ⟨b, hb, hb', h | h⟩ | h)
    · exact Or.inl ⟨0, hpos, by simpa using h⟩
    · exact Or.inl ⟨b, hb', h⟩
    · exact Or.inr ⟨b, hb, by omega, h⟩
    · exact Or.inr ⟨2 ^ j, by omega, le_rfl, by simpa using h⟩

-- Each edge strictly increases this measure once a vertex is outside the cyclic interval.
private theorem cyclic_two_neg_two_bounds (a : ℕ) (ha : Odd a) (m : ℤ)
    (h : Relation.TransGen (ecsdAdj ![2, -2] ![0, (a : ℤ)]) m m) :
    0 ≤ m ∧ 2 * m < a := by
  obtain ⟨b, hb⟩ := ha
  have hb' : (a : ℤ) = 2 * (b : ℤ) + 1 := by exact_mod_cast hb
  let dist (x : ℤ) := max (-2 * x) (2 * x - a)
  by_contra hm
  have hpos : 0 < dist m := by
    dsimp only [dist]
    rw [lt_max_iff]
    omega
  have hstep {u v : ℤ} (hu : 0 < dist u)
      (huv : ecsdAdj ![2, -2] ![0, (a : ℤ)] u v) : dist u < dist v := by
    rw [ecsdAdj_two] at huv
    dsimp only [dist] at hu ⊢
    rcases huv with rfl | rfl <;> simp only [lt_max_iff, max_lt_iff] at hu ⊢ <;> omega
  have hwalk {v : ℤ} (hv : Relation.TransGen (ecsdAdj ![2, -2] ![0, (a : ℤ)]) m v) :
      dist m < dist v := by
    induction hv with
    | single h => exact hstep hpos h
    | tail _ h ih => exact ih.trans (hstep (hpos.trans ih) h)
  exact (lt_irrefl _) (hwalk h)

-- The successor that stays in the interval is injective: the two branches have opposite parity.
private theorem cyclic_two_neg_two_of_bounds (a : ℕ) (ha : Odd a) (m : ℤ)
    (hm : 0 ≤ m ∧ 2 * m < a) : Relation.TransGen (ecsdAdj ![2, -2] ![0, (a : ℤ)]) m m := by
  classical
  obtain ⟨b, hb⟩ := ha
  have hb' : (a : ℤ) = 2 * (b : ℤ) + 1 := by exact_mod_cast hb
  let S := {x : ℤ // 0 ≤ x ∧ 2 * x < a}
  let toInterval (x : S) : Set.Icc (0 : ℤ) (a : ℤ) :=
    ⟨x, Set.mem_Icc.mpr ⟨x.property.1, by have := x.property.2; omega⟩⟩
  let _ : Finite S := Finite.of_injective toInterval (fun _ _ h =>
    Subtype.ext (congrArg (fun y : Set.Icc (0 : ℤ) (a : ℤ) => (y : ℤ)) h))
  let _ := Fintype.ofFinite S
  let next (x : S) : S := ⟨if 4 * (x : ℤ) < a then 2 * (x : ℤ) else a - 2 * (x : ℤ), by
    have hx := x.property
    split <;> omega⟩
  have hinj : Function.Injective next := by
    intro x y h
    apply Subtype.ext
    have hxy := congrArg Subtype.val h
    dsimp only [next] at hxy
    split_ifs at hxy <;> omega
  let e : Equiv.Perm S := Equiv.ofBijective next hinj.bijective_of_finite
  have hedge (x : S) : ecsdAdj ![2, -2] ![0, (a : ℤ)] (x : ℤ) (e x : ℤ) := by
    change ecsdAdj ![2, -2] ![0, (a : ℤ)] (x : ℤ) (next x : ℤ)
    rw [ecsdAdj_two]
    dsimp only [next]
    split_ifs <;> omega
  let x : S := ⟨m, hm⟩
  have hwalk (k : ℕ) :
      Relation.TransGen (ecsdAdj ![2, -2] ![0, (a : ℤ)]) (x : ℤ) ((e ^ (k + 1)) x : ℤ) := by
    induction k with
    | zero => simpa only [Nat.zero_add, pow_one] using Relation.TransGen.single (hedge x)
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.tail (hedge ((e ^ (k + 1)) x))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos e).ne'
  have hreturn : e ^ (k + 1) = 1 := by simpa only [hk] using pow_orderOf_eq_one e
  simpa only [hreturn, Equiv.Perm.one_apply] using hwalk k

/-- **Cycles of the digraph $G(2n, -2n + a)$.** For an integer $b$ write $G_b$ for the digraph
$G(2n, -2n + b)$ on $\mathbb{Z}$, with an edge $m \to 2m$ and an edge $m \to -2m + b$ for every
integer $m$. Let $a$ be an odd natural number. Then (i) $G_a$ has a loop at $m$ if and only if
$m = 0$ or $3m = a$; (ii) $G_a$ has a directed walk of positive length from $m$ back to $m$ if
and only if $0 \le m < a/2$; (iii) for all natural numbers $t$ and $a'$ with $a = t a'$, a list
$(c_1, \dots, c_s)$ of integers is a cycle of $G_{a'}$ if and only if $(t c_1, \dots, t c_s)$ is
a cycle of $G_a$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 7
(`integers-2026-A107-thm-7`). -/
public theorem ecsd_two_neg_two_cycles (a : ℕ) (ha : Odd a) :
    (∀ m : ℤ, ecsdAdj ![2, -2] ![0, (a : ℤ)] m m ↔ m = 0 ∨ 3 * m = a) ∧
    (∀ m : ℤ, Relation.TransGen (ecsdAdj ![2, -2] ![0, (a : ℤ)]) m m ↔ 0 ≤ m ∧ 2 * m < a) ∧
    ∀ a' t : ℕ, a = t * a' → ∀ c : List ℤ,
      (IsDigraphCycle (ecsdAdj ![2, -2] ![0, (a' : ℤ)]) c ↔
        IsDigraphCycle (ecsdAdj ![2, -2] ![0, (a : ℤ)]) (c.map ((t : ℤ) * ·)))
    := by
  refine ⟨?_, fun m => ⟨cyclic_two_neg_two_bounds a ha m, cyclic_two_neg_two_of_bounds a ha m⟩, ?_⟩
  · intro m
    rw [ecsdAdj_two]
    omega
  · intro a' t hat c
    have ht : t ≠ 0 := fun h => ha.pos.ne' (by simpa [h] using hat)
    simpa only [hat, Nat.cast_mul] using
      ecsd_cycle_map_mul_iff 2 (-2) a' t (by exact_mod_cast ht) c

end MetaMathlibExt
