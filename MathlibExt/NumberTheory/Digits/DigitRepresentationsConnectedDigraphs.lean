/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Tactic.Ring

/-! # Finite digit expansions in exact covering system digraphs -/

namespace MetaMathlibExt

private theorem digits_step (D : ℤ) (k : ℕ) (b : ℕ → ℤ) :
    ∑ j ∈ Finset.range (k + 1), b j * D ^ j =
      D * (∑ j ∈ Finset.range k, b (j + 1) * D ^ j) + b 0 := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private def HasDigits {d : ℕ} (D : ℤ) (a : Fin d → ℤ) (z : ℤ) : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, ∃ i, b j = a i) ∧
    z = ∑ j ∈ Finset.range (k + 1), b j * D ^ j

private theorem digits_walk {d : ℕ} {D : ℤ} {a : Fin d → ℤ} {z : ℤ}
    (h : HasDigits D a z) : Relation.TransGen (ecsdAdj (fun _ ↦ D) a) 0 z := by
  obtain ⟨k, b, hb, rfl⟩ := h
  induction k generalizing b with
  | zero =>
    obtain ⟨i, hi⟩ := hb 0 (by omega)
    exact .single ⟨i, by simp [hi]⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ := hb 0 (by omega)
    refine (ih (fun j ↦ b (j + 1)) (fun j hj ↦ hb (j + 1) (by omega))).tail ⟨i, ?_⟩
    rw [digits_step, hi]

private theorem walk_digits {d : ℕ} {D : ℤ} {a : Fin d → ℤ} {z : ℤ}
    (h : Relation.TransGen (ecsdAdj (fun _ ↦ D) a) 0 z) : HasDigits D a z := by
  induction h with
  | single h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨0, fun _ ↦ a i, fun _ _ ↦ ⟨i, rfl⟩, by simp⟩
  | tail _ h ih =>
    obtain ⟨i, rfl⟩ := h
    obtain ⟨k, b, hb, rfl⟩ := ih
    let b' : ℕ → ℤ := fun n ↦ Nat.casesOn n (a i) b
    refine ⟨k + 1, b', ?_, ?_⟩
    · rintro (_ | j) hj
      · exact ⟨i, rfl⟩
      · exact hb j (by omega)
    · rw [digits_step D (k + 1) b']
      rfl

private theorem unique_parent {d : ℕ} {D : ℤ} {a : Fin d → ℤ} (hD : D ≠ 0)
    (hS : ∀ n : ℤ, ∃! i, D ∣ n - a i) {x y z : ℤ}
    (hx : ecsdAdj (fun _ ↦ D) a x z) (hy : ecsdAdj (fun _ ↦ D) a y z) : x = y := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain rfl : i = j := (hS z).unique ⟨x, by rw [hi]; ring⟩ ⟨y, by rw [hj]; ring⟩
  exact mul_left_cancel₀ hD (add_right_cancel (hi.symm.trans hj))

private theorem reachable_of_connected {R : ℤ → ℤ → Prop}
    (hp : ∀ {x y z}, R x z → R y z → x = y)
    (hc : Relation.TransGen R 0 0) (z : ℤ) (hz : Relation.EqvGen R 0 z) :
    Relation.TransGen R 0 z := by
  let P := Relation.TransGen R 0
  have step {x y : ℤ} (h : R x y) : P x ↔ P y := by
    refine ⟨fun hx ↦ hx.tail h, fun hy ↦ ?_⟩
    obtain ⟨v, hv, hvy⟩ := Relation.TransGen.tail'_iff.mp hy
    obtain rfl : v = x := hp hvy h
    exact hc.trans_left hv
  have prop {u v : ℤ} (p : Relation.EqvGen R u v) : P u ↔ P v := by
    induction p with
    | rel _ _ h => exact step h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  exact (prop hz).mp hc

private theorem connected_of_walk {R : ℤ → ℤ → Prop} {x y : ℤ}
    (h : Relation.TransGen R x y) : Relation.EqvGen R x y := by
  induction h with
  | single h => exact .rel _ _ h
  | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)

/-- **Digit representations and connected digraphs.** Let $d \ge 2$ be a natural number, let
$D$ be an integer with $|D| = d$, and let $a_1, \dots, a_d$ be integers such that for every
integer $n$ there is exactly one $i$ with $D \mid n - a_i$. Let
$G = G(Dn + a_1, \dots, Dn + a_d)$. Then every integer $z$ can be written as
$z = \sum_{j=0}^{k} b_j D^j$ with $k \in \mathbb{N}$ and digits
$b_0, \dots, b_k \in \{a_1, \dots, a_d\}$ if and only if the underlying undirected graph of $G$
is connected and $0$ lies on a directed cycle of $G$.

The paper also states that the representation is unique; that clause is omitted here.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 14
(`integers-2026-A107-thm-14`). -/
public theorem ecsd_digit_representation_iff (d : ℕ) (hd : 2 ≤ d) (D : ℤ) (hD : |D| = d)
    (a : Fin d → ℤ) (hS : ∀ n : ℤ, ∃! i, D ∣ n - a i) :
    (∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, ∃ i, b j = a i) ∧
        z = ∑ j ∈ Finset.range (k + 1), b j * D ^ j) ↔
      (∀ m n : ℤ, Relation.EqvGen (ecsdAdj (fun _ => D) a) m n) ∧
        Relation.TransGen (ecsdAdj (fun _ => D) a) 0 0 := by
  constructor
  · intro h
    have paths z := digits_walk (h z)
    refine ⟨fun m n ↦ .trans _ _ _ (.symm _ _ (connected_of_walk (paths m)))
      (connected_of_walk (paths n)), paths 0⟩
  · rintro ⟨h, hc⟩ z
    have hn : D ≠ 0 := by
      intro hzero
      rw [hzero, abs_zero] at hD
      omega
    exact walk_digits (reachable_of_connected (R := ecsdAdj (fun _ ↦ D) a)
      (fun hx hy ↦ unique_parent hn hS hx hy) hc z (h 0 z))

end MetaMathlibExt
