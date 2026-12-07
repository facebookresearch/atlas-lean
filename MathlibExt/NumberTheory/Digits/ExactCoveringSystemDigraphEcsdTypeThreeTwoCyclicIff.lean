/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Even
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles

/-!
# Cyclic vertices of `G(-2n + 1, -2n + a)` for `a ≡ 1 mod 3`

The map `x ↦ 3 * x - 1` sends the edges of `G(-2n + 1, -2n + a)` to the edges of the
normalized digraph `G(-2n, -2n + 3 * (a - 1))`, and every walk in the normalized digraph
starting at a point of the image stays in the image and lifts. The cyclic vertices are
hence exactly the preimages of the normalized cyclic interval.

Statements from Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and
Non-Standard Binary Representations of Integers*, INTEGERS 26 (2026), Article A107.
-/

namespace MetaMathlibExt

-- The normalized offset `3 * (a - 1)` as an integer.
private theorem normCast (a : ℕ) (ha1 : 1 ≤ a) :
    ((3 * (a - 1) : ℕ) : ℤ) = 3 * ((a : ℤ) - 1) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub ha1, Nat.cast_one]

-- An edge of `G(-2n + 1, -2n + a)` maps under `x ↦ 3 * x - 1` to a normalized edge.
private theorem mapEdge (a : ℕ) (x y : ℤ)
    (h : ecsdAdj ![-2, -2] ![1, (a : ℤ)] x y) :
    ecsdAdj ![-2, -2] ![0, 3 * ((a : ℤ) - 1)] (3 * x - 1) (3 * y - 1) := by
  rw [ecsdAdj_two] at h ⊢
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

-- A normalized walk starting at `3 * p - 1` stays in the image and lifts to `p`.
private theorem liftWalk (a : ℕ) {p y : ℤ}
    (h : Relation.TransGen (ecsdAdj ![-2, -2] ![0, 3 * ((a : ℤ) - 1)])
      (3 * p - 1) y) :
    ∃ n : ℤ, y = 3 * n - 1 ∧
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, (a : ℤ)]) p n := by
  have liftEdge : ∀ {u v : ℤ} (w : ℤ), u = 3 * w - 1 →
      ecsdAdj ![-2, -2] ![0, 3 * ((a : ℤ) - 1)] u v →
      ∃ q : ℤ, v = 3 * q - 1 ∧ ecsdAdj ![-2, -2] ![1, (a : ℤ)] w q := by
    intro u v w hw he
    rw [ecsdAdj_two] at he
    rw [hw] at he
    rcases he with he | he
    · exact ⟨-2 * w + 1, by omega,
        (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl rfl)⟩
    · exact ⟨-2 * w + a, by omega,
        (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr rfl)⟩
  induction h with
  | single he =>
    obtain ⟨n, hn, he'⟩ := liftEdge p rfl he
    exact ⟨n, hn, .single he'⟩
  | tail _ he ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨n, hn, he'⟩ := liftEdge w hw he
    exact ⟨n, hn, hw'.tail he'⟩

/-- **Cyclic vertices of $G(-2n + 1, -2n + a)$ when $a \equiv 1 \pmod 3$.** Let $a$ be an even
natural number with $a \equiv 1 \pmod 3$ and let $m$ be an integer. The digraph
$G(-2n + 1, -2n + a)$ on $\mathbb{Z}$, with an edge $x \to -2x + 1$ and an edge $x \to -2x + a$
for every integer $x$, has a directed walk of positive length from $m$ back to $m$ if and only
if $-(a - 1)/3 < m < 2a/3$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 11
(`integers-2026-A107-thm-11`). -/
public theorem ecsd_type_three_two_cyclic_iff (a : ℕ) (ha : Even a) (ha3 : a % 3 = 1)
    (m : ℤ) :
    Relation.TransGen (ecsdAdj ![-2, -2] ![1, (a : ℤ)]) m m ↔
      -((a : ℤ) - 1) < 3 * m ∧ 3 * m < 2 * a := by
  have ha1 : 1 ≤ a := by
    have h3 := ha3
    omega
  clear ha3
  obtain ⟨k, hk⟩ := ha
  have hsub : Odd (a - 1) := ⟨k - 1, by omega⟩
  have hodd : Odd (3 * (a - 1)) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).mul hsub
  have hcyclic := (ecsd_neg_two_neg_two_cycles (3 * (a - 1)) hodd).2.1 (3 * m - 1)
  rw [normCast a ha1] at hcyclic
  constructor
  · intro hm
    have hw : Relation.TransGen (ecsdAdj ![-2, -2] ![0, 3 * ((a : ℤ) - 1)])
        (3 * m - 1) (3 * m - 1) :=
      Relation.TransGen.lift (fun x => 3 * x - 1) (mapEdge a) _ _ hm
    have hb := hcyclic.mp hw
    omega
  · intro hm
    have hw := hcyclic.mpr (by omega)
    obtain ⟨n, hn, hmn⟩ := liftWalk a hw
    have hnm : n = m := by omega
    exact hnm ▸ hmn

end MetaMathlibExt
