/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Words
import Mathlib.Algebra.Group.Commute.Defs

/-!
# The relation families follow from the base relations

We show that six elements of a group satisfying the thirty-four base relations
`ThompsonV.Gens.BaseRels` satisfy all the relation families `ThompsonV.Gens.Families`.

Conjugation by `x₀` sends `x n`, `t n`, `u n` to `x (n + 1)`, `t (n + 1)`, `u (n + 1)` for
`n ≥ 1`, so it shifts every relation whose indices are all positive by one. Each family therefore
follows from its members with small indices, which are base relations or come from short
inductions. The element `b = x₀⁻¹ x₁` plays a special role: conjugation by `x₁` agrees with
conjugation by `x₀` on the elements commuting with `b`.

## Main statements

* `ThompsonV.Gens.BaseRels.families`: the base relations imply the relation families.
-/

@[expose] public section

namespace ThompsonV.Gens

variable {G : Type*} [Group G] (g : Gens G)

/-- Conjugation by `x₀`, which shifts the families `x`, `t`, `u` from index `1` on. -/
private def shift : G →* G where
  toFun y := g.x0 * y * g.x0⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]

private theorem shift_x (n : ℕ) : g.shift (g.x (n + 1)) = g.x (n + 2) := rfl

private theorem shift_t (n : ℕ) : g.shift (g.t (n + 1)) = g.t (n + 2) := rfl

private theorem shift_u (n : ℕ) : g.shift (g.u (n + 1)) = g.u (n + 2) := rfl

/-- Conjugate a relation by `x₀`, which shifts all its indices by one. -/
local macro "conj_shift " g:term:max h:term:max : tactic =>
  `(tactic| simpa only [map_mul, map_inv, map_pow, map_one, shift_x, shift_t, shift_u] using
    congrArg (shift $g) $h)

/-- An element commuting with `p` and `q` commutes with `p * q * p⁻¹`. -/
private theorem commute_conj {a p q : G} (hp : Commute a p) (hq : Commute a q) :
    Commute a (p * q * p⁻¹) := by
  have hp' : Commute a p⁻¹ := by
    change a * p⁻¹ = p⁻¹ * a
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, hp.eq, inv_mul_cancel_left]
  exact (hp.mul_right hq).mul_right hp'

/-- Conjugation by `x₁` agrees with conjugation by `x₀` on elements commuting with `x₀⁻¹ x₁`. -/
private theorem x_one_conj {y : G} (hy : Commute (g.x0⁻¹ * g.x1) y) :
    g.x 1 * y * (g.x 1)⁻¹ = g.shift y := by
  change g.x1 * y * g.x1⁻¹ = g.x0 * y * g.x0⁻¹
  calc g.x1 * y * g.x1⁻¹ = g.x0 * (g.x0⁻¹ * g.x1 * y) * g.x1⁻¹ := by simp [mul_assoc]
    _ = g.x0 * (y * (g.x0⁻¹ * g.x1)) * g.x1⁻¹ := by rw [hy.eq]
    _ = g.x0 * y * g.x0⁻¹ := by simp [mul_assoc]

/-- A property of indices that holds at `0` and `1` and passes from `k + 1` to `k + 2` holds at
every index. -/
private theorem of_shift {R : ℕ → Prop} (h0 : R 0) (h1 : R 1)
    (hs : ∀ k, R (k + 1) → R (k + 2)) : ∀ m, R m
  | 0 => h0
  | 1 => h1
  | k + 2 => hs k (of_shift h0 h1 hs (k + 1))

/-- Let `f` be a family shifted by conjugation by `x₀` from index `1` on. If `x₀⁻¹ x₁` commutes
with `x 2`, `f 2` and `f 3`, then it commutes with `f n` for every `n ≥ 2`. -/
private theorem commute_b (f : ℕ → G) (hf : ∀ n, g.shift (f (n + 1)) = f (n + 2))
    (hx : Commute (g.x0⁻¹ * g.x1) (g.x 2)) (h2 : Commute (g.x0⁻¹ * g.x1) (f 2))
    (h3 : Commute (g.x0⁻¹ * g.x1) (f 3)) (k : ℕ) : Commute (g.x0⁻¹ * g.x1) (f (k + 2)) := by
  suffices H : Commute (g.x0⁻¹ * g.x1) (f (k + 2)) ∧ Commute (g.x0⁻¹ * g.x1) (f (k + 3)) from H.1
  induction k with
  | zero => exact ⟨h2, h3⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e : g.x 2 * f (k + 3) * (g.x 2)⁻¹ = f (k + 4) := by
      simpa only [map_mul, map_inv, shift_x, hf] using congrArg g.shift (g.x_one_conj ih.1)
    change Commute _ (f (k + 4))
    rw [← e]
    exact commute_conj hx ih.2

/-- Let `f` be a family shifted by conjugation by `x₀` from index `1` on. If `x₀⁻¹ x₁` commutes
with `f n` for every `n ≥ 2`, then `x j * f m * (x j)⁻¹ = f (m + 1)` for `j < m`. -/
private theorem conj_family (f : ℕ → G) (hf : ∀ n, g.shift (f (n + 1)) = f (n + 2))
    (hb : ∀ k, Commute (g.x0⁻¹ * g.x1) (f (k + 2))) :
    ∀ j m, j < m → g.x j * f m * (g.x j)⁻¹ = f (m + 1)
  | 0, m + 1, _ => hf m
  | 1, m + 2, _ => (g.x_one_conj (hb m)).trans (hf (m + 1))
  | j + 2, m + 2, h => by
    simpa only [map_mul, map_inv, shift_x, hf] using
      congrArg g.shift (conj_family f hf hb (j + 1) (m + 1) (by omega))
  | 0, 0, h | 1, 0, h | 1, 1, h | j + 2, 0, h | j + 2, 1, h => by omega

/-- If conjugation by `x c` sends `f m` to `f (m + 1)` for `m > c` and `x c` commutes with `y`,
then `f (c + k)` commutes with `y` for all `k` as soon as `f c` and `f (c + 1)` do. -/
private theorem commute_of_conj (f : ℕ → G) {y : G} (c : ℕ)
    (hconj : ∀ m, c < m → g.x c * f m * (g.x c)⁻¹ = f (m + 1))
    (hc : Commute (g.x c) y) (h0 : Commute (f c) y) (h1 : Commute (f (c + 1)) y) :
    ∀ k, Commute (f (c + k)) y
  | 0 => h0
  | 1 => h1
  | k + 2 => by
    rw [show c + (k + 2) = c + (k + 1) + 1 by omega, ← hconj _ (by omega)]
    exact (commute_conj hc.symm (commute_of_conj f c hconj hc h0 h1 (k + 1)).symm).symm

/-- Let `f` be a family shifted by conjugation by `x₀` from index `1` on, with
`x j * f m * (x j)⁻¹ = f (m + 1)` for `j < m`. If `x 2`, `f 2` and `f 3` commute with `t 0`,
and `x 3`, `f 3` and `f 4` commute with `t 1`, then `f j` commutes with `t m` for `m + 2 ≤ j`. -/
private theorem commute_t_family (f : ℕ → G) (hf : ∀ n, g.shift (f (n + 1)) = f (n + 2))
    (hconj : ∀ j m, j < m → g.x j * f m * (g.x j)⁻¹ = f (m + 1))
    (h20 : Commute (f 2) (g.t 0)) (h30 : Commute (f 3) (g.t 0))
    (h31 : Commute (f 3) (g.t 1)) (h41 : Commute (f 4) (g.t 1))
    (hx20 : Commute (g.x 2) (g.t 0)) (hx31 : Commute (g.x 3) (g.t 1)) :
    ∀ m j, m + 2 ≤ j → Commute (f j) (g.t m)
  | 0, j, h => by
    obtain ⟨k, rfl⟩ : ∃ k, j = 2 + k := ⟨j - 2, by omega⟩
    exact g.commute_of_conj f 2 (hconj 2) hx20 h20 h30 k
  | 1, j, h => by
    obtain ⟨k, rfl⟩ : ∃ k, j = 3 + k := ⟨j - 3, by omega⟩
    exact g.commute_of_conj f 3 (hconj 3) hx31 h31 h41 k
  | m + 2, j, h => by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have h' := congrArg g.shift
      (commute_t_family f hf hconj h20 h30 h31 h41 hx20 hx31 (m + 1) (k + 1) (by omega)).eq
    simp only [map_mul, shift_t, hf] at h'
    exact h'

/-- The thirty-four base relations imply all the relation families. -/
theorem BaseRels.families {g : Gens G} (h : g.BaseRels) : g.Families := by
  simp only [BaseRels, basePairs, List.forall_mem_cons] at h
  obtain ⟨hbx2, hbx3, ht0, ht1, hu0, hu1, htt0, htt1, htu0, htu1, hbt2, hbt3, hbu2, hbu3,
    hx2t0, hx3t0, hx3t1, hx4t1, ht0t2, ht0t3, ht1t3, ht1t4, ht0u2, ht0u3, ht1u3, ht1u4,
    hN40, hN41, hN50, hN51, hN60, hN61, hN70, hN71, -⟩ := h
  have hF := g.conj_family g.x g.shift_x (g.commute_b g.x g.shift_x hbx2 hbx2 hbx3)
  have hN1 := g.conj_family g.t g.shift_t (g.commute_b g.t g.shift_t hbx2 hbt2 hbt3)
  have hN2 := g.conj_family g.u g.shift_u (g.commute_b g.u g.shift_u hbx2 hbu2 hbu3)
  exact
    { F := hF
      C1 := of_shift ht0 ht1 fun k ih => by conj_shift g ih
      C2 := of_shift hu0 hu1 fun k ih => by conj_shift g ih
      C3 := of_shift htt0 htt1 fun k ih => by conj_shift g ih
      C4 := of_shift htu0 htu1 fun k ih => by conj_shift g ih
      C5 := fun a b hab => (g.commute_t_family g.t g.shift_t hN1 (Commute.symm ht0t2)
        (Commute.symm ht0t3) (Commute.symm ht1t3) (Commute.symm ht1t4) hx2t0 hx3t1 a b hab).symm
      C6 := fun a b hab => (g.commute_t_family g.u g.shift_u hN2 (Commute.symm ht0u2)
        (Commute.symm ht0u3) (Commute.symm ht1u3) (Commute.symm ht1u4) hx2t0 hx3t1 a b hab).symm
      N1 := hN1
      N2 := hN2
      N3 := g.commute_t_family g.x g.shift_x hF hx2t0 hx3t0 hx3t1 hx4t1 hx2t0 hx3t1
      N4 := of_shift hN40 hN41 fun k ih => by conj_shift g ih
      N5 := of_shift hN50 hN51 fun k ih => by conj_shift g ih
      N6 := of_shift hN60 hN61 fun k ih => by conj_shift g ih
      N7 := of_shift hN70 hN71 fun k ih => by conj_shift g ih }

end ThompsonV.Gens
