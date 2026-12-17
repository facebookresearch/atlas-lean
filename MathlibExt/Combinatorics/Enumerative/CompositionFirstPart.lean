/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Sums over compositions by their first part

A sum of `f c.blocks` over the compositions `c` of `n + 1` splits according to the first part
`a + 1` of `c`: the remaining parts form a composition of `n - a`
(`Composition.sum_univ_succ`). Over the compositions of `0`, the sum is the value at the empty
composition (`Composition.sum_univ_zero`). Generating-function arguments for compositions use
this recursion to read off the first part.
-/

@[expose] public section

open Finset

namespace Composition

variable {M : Type*} [AddCommMonoid M]

/-- A sum over the compositions of `0` is the value at the empty composition. -/
theorem sum_univ_zero (f : List ℕ → M) : ∑ c : Composition 0, f c.blocks = f [] := by
  simp [(Composition.blocks_eq_nil _).mpr rfl, composition_card]

/-- Remove the first part `a + 1` of a composition. -/
private def tailComp {m k : ℕ} (a : ℕ) (c : Composition m) (ha : c.blocks.headI = a + 1)
    (h : a + 1 + k = m) : Composition k where
  blocks := c.blocks.tail
  blocks_pos hi := c.blocks_pos (List.mem_of_mem_tail hi)
  blocks_sum := by
    have hs := c.blocks_sum
    cases hc : c.blocks with
    | nil => rw [hc] at ha; simp at ha
    | cons b t =>
      rw [hc] at ha hs
      simp only [List.headI_cons] at ha
      simp only [List.sum_cons] at hs
      simp only [List.tail_cons]
      omega

/-- Prepend the part `a + 1` to a composition. -/
private def consComp {m k : ℕ} (a : ℕ) (c : Composition m) (h : a + 1 + m = k) :
    Composition k where
  blocks := (a + 1) :: c.blocks
  blocks_pos hi := by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Nat.succ_pos a
    · exact c.blocks_pos hi
  blocks_sum := by
    rw [List.sum_cons, c.blocks_sum, h]

/-- A composition of `n + 1` has a first part. -/
private theorem exists_blocks_eq_cons {n : ℕ} (c : Composition (n + 1)) :
    ∃ a t, c.blocks = (a + 1) :: t ∧ a + 1 + t.sum = n + 1 := by
  have hs := c.blocks_sum
  rcases hc : c.blocks with _ | ⟨b, t⟩
  · rw [hc] at hs; simp at hs
  · have hb : 0 < b := c.blocks_pos (by rw [hc]; exact List.mem_cons_self)
    refine ⟨b - 1, t, by rw [Nat.sub_add_cancel hb], ?_⟩
    rw [hc, List.sum_cons] at hs
    omega

/-- A sum over the compositions of `n + 1`, split according to the first part `a + 1`: the
rest is a composition of `n - a`. -/
theorem sum_univ_succ (n : ℕ) (f : List ℕ → M) :
    ∑ c : Composition (n + 1), f c.blocks =
      ∑ p ∈ antidiagonal n, ∑ c : Composition p.2, f ((p.1 + 1) :: c.blocks) := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun c : Composition (n + 1) => (c.blocks.headI - 1, n + 1 - c.blocks.headI))
    (t := antidiagonal n) (fun c _ => by
      obtain ⟨a, t, hc, hs⟩ := exists_blocks_eq_cons c
      simp only [mem_antidiagonal, hc, List.headI_cons]
      omega)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = n := mem_antidiagonal.mp hp
  refine Finset.sum_bij'
    (fun c hc => tailComp p.1 c (by
        obtain ⟨a, t, hct, hs⟩ := exists_blocks_eq_cons c
        simp only [mem_filter, mem_univ, true_and, hct, List.headI_cons, Prod.ext_iff] at hc ⊢
        omega) (by omega))
    (fun c _ => consComp p.1 c (by omega)) ?_ ?_ ?_ ?_ ?_
  · intro c _
    exact mem_univ _
  · intro c _
    simp only [mem_filter, mem_univ, true_and, consComp, List.headI_cons, Prod.ext_iff]
    omega
  · intro c hc
    obtain ⟨a, t, hct, hs⟩ := exists_blocks_eq_cons c
    simp only [mem_filter, mem_univ, true_and, hct, List.headI_cons, Prod.ext_iff] at hc
    ext1
    simp only [consComp, tailComp, hct, List.tail_cons]
    congr 1
    omega
  · intro c _
    ext1
    simp [consComp, tailComp]
  · intro c hc
    obtain ⟨a, t, hct, hs⟩ := exists_blocks_eq_cons c
    simp only [mem_filter, mem_univ, true_and, hct, List.headI_cons, Prod.ext_iff] at hc
    simp only [tailComp, hct, List.tail_cons]
    congr 2
    omega

/-- **Generating function of weighted compositions.** For a weight `w : ℕ → R` in a commutative
semiring, the power series `C` whose `n`-th coefficient is `∑ c ⊨ n, ∏ b ∈ c, w b` satisfies
`C = 1 + X * (W * C)`, where `W` is the power series whose `j`-th coefficient is `w (j + 1)`. -/
theorem mk_sum_blocks_map_prod {R : Type*} [CommSemiring R] (w : ℕ → R) :
    PowerSeries.mk (fun n => ∑ c : Composition n, (c.blocks.map w).prod) =
      1 + PowerSeries.X * (PowerSeries.mk (fun j => w (j + 1)) *
        PowerSeries.mk (fun n => ∑ c : Composition n, (c.blocks.map w).prod)) := by
  ext n
  cases n with
  | zero => simp [(Composition.blocks_eq_nil _).mpr rfl, composition_card]
  | succ n =>
    have h := sum_univ_succ n (fun l : List ℕ => (l.map w).prod)
    rw [PowerSeries.coeff_mk, h, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n),
      zero_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [PowerSeries.coeff_mk, List.map_cons, List.prod_cons, Finset.mul_sum]

end Composition
