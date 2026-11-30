/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.SeidelBackwardAnalysis
import CSLibExt.Algorithms.Lean.Random.RandomlyPermute.Probability
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the fixed-seed optimum-change bound

Maximize `x` with seed `x ≤ -1` and random caps `x ≤ -2` and `x ≤ -3`. Both orders change
at the first insertion; only `[0, 1]` changes at the second. Using negative caps also checks
that there is no additional constraint `x ≥ 0`. Replacing the second random cap by `x ≥ 0`
makes both final prefixes infeasible. The event probabilities are computed without the bound.
-/

open Finset Set
open scoped ENNReal
open Cslib.Algorithms.Lean.TimeM
open MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry (LinearProgram)

namespace Cslib.Algorithms.Lean.Geometry

private def caps : LinearProgram 1 3 where
  A := fun _ _ => 1
  b := fun j => -(j.val : ℝ) - 1
  c := fun _ => 1

private def clash : LinearProgram 1 3 where
  A := fun j _ => if j = 2 then -1 else 1
  b := fun j => if j = 2 then 0 else caps.b j
  c := fun _ => 1

private def seed : Finset (Fin 3) := univ.filter (fun j => j.val < 1)

private def region (lp : LinearProgram 1 3) (s : Finset (Fin 3)) : Set (Fin 1 → ℝ) :=
  ⋂ j ∈ (s : Set (Fin 3)), {x | lp.A j ⬝ᵥ x ≤ lp.b j}

private def Opt (lp : LinearProgram 1 3) (s : Finset (Fin 3)) (x : Fin 1 → ℝ) : Prop :=
  x ∈ region lp s ∧ IsMaxOn (dotProduct lp.c) (region lp s) x

private def rows (order : List (Fin 2)) (k : ℕ) : Finset (Fin 3) :=
  seed ∪ (order.take k).toFinset.map (Fin.natAddEmb 1)

private def changed (lp : LinearProgram 1 3) (i : ℕ) : Set (List (Fin 2)) :=
  {order | ∃ x y, Opt lp (rows order (i - 1)) x ∧ Opt lp (rows order i) y ∧ x ≠ y}

private noncomputable def prob (lp : LinearProgram 1 3) (i : ℕ) : ℝ :=
  ((uniformPermutation (List.finRange 2)).toOuterMeasure (changed lp i)).toReal

private theorem caps_region {s : Finset (Fin 3)} {x : Fin 1 → ℝ} :
    x ∈ region caps s ↔ ∀ j ∈ s, x 0 ≤ caps.b j := by
  simp [region, caps, dotProduct]

private theorem cap_opt {s : Finset (Fin 3)} {j : Fin 3} (hj : j ∈ s)
    (hmin : ∀ k ∈ s, caps.b j ≤ caps.b k) (x : Fin 1 → ℝ) :
    Opt caps s x ↔ x 0 = caps.b j := by
  have hobj (y : Fin 1 → ℝ) : caps.c ⬝ᵥ y = y 0 := by simp [caps, dotProduct]
  unfold Opt
  rw [isMaxOn_iff, caps_region]
  simp only [hobj]
  constructor
  · rintro ⟨hx, hmax⟩
    exact le_antisymm (hx j hj) (hmax (fun _ => caps.b j) (caps_region.mpr hmin))
  · intro hx
    exact ⟨fun k hk => hx ▸ hmin k hk, fun y hy => hx ▸ (caps_region.mp hy) j hj⟩

private theorem opt_seed (x : Fin 1 → ℝ) : Opt caps {0} x ↔ x 0 = -1 := by
  convert cap_opt (j := 0) (s := {0}) (by decide) (by simp) x using 1
  norm_num [caps]

private theorem opt_first (x : Fin 1 → ℝ) : Opt caps {0, 1} x ↔ x 0 = -2 := by
  convert cap_opt (j := 1) (s := {0, 1}) (by decide) ?_ x using 1
  · norm_num [caps]
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · norm_num [caps]
    · rw [Finset.mem_singleton] at hk
      simp [hk]

private theorem opt_second (x : Fin 1 → ℝ) : Opt caps {0, 2} x ↔ x 0 = -3 := by
  convert cap_opt (j := 2) (s := {0, 2}) (by decide) ?_ x using 1
  · norm_num [caps]
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · norm_num [caps]
    · rw [Finset.mem_singleton] at hk
      simp [hk]

private theorem opt_all (x : Fin 1 → ℝ) : Opt caps {0, 1, 2} x ↔ x 0 = -3 := by
  convert cap_opt (j := 2) (s := {0, 1, 2}) (by decide) ?_ x using 1
  · norm_num [caps]
  · intro k _
    fin_cases k <;> norm_num [caps]

private theorem changes_first_forward : [0, 1] ∈ changed caps 1 := by
  change ∃ x y, Opt caps (rows [0, 1] 0) x ∧ Opt caps (rows [0, 1] 1) y ∧ x ≠ y
  rw [show rows [0, 1] 0 = {0} by decide, show rows [0, 1] 1 = {0, 1} by decide]
  exact ⟨fun _ => -1, fun _ => -2, (opt_seed _).2 rfl, (opt_first _).2 rfl,
    fun h => by have := congrFun h 0; norm_num at this⟩

private theorem changes_first_reverse : [1, 0] ∈ changed caps 1 := by
  change ∃ x y, Opt caps (rows [1, 0] 0) x ∧ Opt caps (rows [1, 0] 1) y ∧ x ≠ y
  rw [show rows [1, 0] 0 = {0} by decide, show rows [1, 0] 1 = {0, 2} by decide]
  exact ⟨fun _ => -1, fun _ => -3, (opt_seed _).2 rfl, (opt_second _).2 rfl,
    fun h => by have := congrFun h 0; norm_num at this⟩

private theorem changes_second_forward : [0, 1] ∈ changed caps 2 := by
  change ∃ x y, Opt caps (rows [0, 1] 1) x ∧ Opt caps (rows [0, 1] 2) y ∧ x ≠ y
  rw [show rows [0, 1] 1 = {0, 1} by decide, show rows [0, 1] 2 = {0, 1, 2} by decide]
  exact ⟨fun _ => -2, fun _ => -3, (opt_first _).2 rfl, (opt_all _).2 rfl,
    fun h => by have := congrFun h 0; norm_num at this⟩

private theorem no_change_second_reverse : [1, 0] ∉ changed caps 2 := by
  change ¬∃ x y, Opt caps (rows [1, 0] 1) x ∧ Opt caps (rows [1, 0] 2) y ∧ x ≠ y
  rw [show rows [1, 0] 1 = {0, 2} by decide, show rows [1, 0] 2 = {0, 1, 2} by decide]
  rintro ⟨x, y, hx, hy, hne⟩
  exact hne (funext fun k => by
    rw [Fin.eq_zero k, (opt_second x).1 hx, (opt_all y).1 hy])

private theorem clash_excluded {l : List (Fin 2)} (hl : rows l 2 = {0, 1, 2}) :
    l ∉ changed clash 2 := by
  rintro ⟨_, y, _, hy, _⟩
  have hy' : y ∈ region clash {0, 1, 2} := hl ▸ hy.1
  have h := Set.mem_iInter₂.mp hy'
  have h0 := h 0 (by decide)
  have h2 := h 2 (by decide)
  simp [clash, caps, dotProduct] at h0 h2
  linarith

-- Compute the mass by a two-permutation enumeration, using the public shuffle law.
private theorem mass_two_orders (E : Set (List (Fin 2))) [DecidablePred (· ∈ E)] :
    ((uniformPermutation (List.finRange 2)).toOuterMeasure E).toReal =
      ((if [0, 1] ∈ E then (1 : ℝ) else 0) + (if [1, 0] ∈ E then 1 else 0)) / 2 := by
  let xs : Vector (Fin 2) 2 := Vector.ofFn id
  have hxs : xs.toList = List.finRange 2 := by decide
  have hperm : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [← hxs, ← randomlyPermuteDistribution_map_toList, randomlyPermuteDistribution_eq_map_uniform,
    PMF.map_comp, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype, hperm,
    Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  simp only [Set.indicator, Set.mem_preimage, Function.comp_apply, xs, Vector.getElem_ofFn,
    id_eq, Vector.toList_ofFn, Probability.PMF.uniformOfFintype_apply, Fintype.card_perm,
    Fintype.card_fin]
  have hfwd : List.ofFn (fun k : Fin 2 => (1 : Equiv.Perm (Fin 2)) k) = [0, 1] := by decide
  have hrev : List.ofFn (fun k : Fin 2 => Equiv.swap (0 : Fin 2) 1 k) = [1, 0] := by decide
  rw [hfwd, hrev]
  split_ifs <;> norm_num [Nat.factorial, ENNReal.toReal_add, ENNReal.toReal_inv]

example : prob caps 1 = 1 := by
  classical
  rw [prob, mass_two_orders, ite_eq_left changes_first_forward, ite_eq_left changes_first_reverse]
  norm_num

example : prob caps 2 = 1 / 2 := by
  classical
  rw [prob, mass_two_orders, ite_eq_left changes_second_forward, ite_eq_right no_change_second_reverse]
  norm_num

example : prob clash 2 = 0 := by
  classical
  rw [prob, mass_two_orders, ite_eq_right (clash_excluded (l := [0, 1]) (by decide)),
    ite_eq_right (clash_excluded (l := [1, 0]) (by decide))]
  norm_num

-- A client at the sharp bound, supplying the hypotheses for every seeded subsystem.
example : prob caps 2 ≤ 1 / 2 := by
  classical
  rw [show (1 / 2 : ℝ) = (↑(1 : ℕ) : ℝ) / ↑(2 : ℕ) by norm_num]
  have hnormal (j : Fin 3) : caps.A j ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [caps] at h0
  refine prob_optimum_changes_le (d := 1) (n := 2) (i := 2) caps (by decide) (by decide) hnormal ?_
  change ∀ s, seed ⊆ s → BddAbove (dotProduct caps.c '' region caps s) ∧
    ((region caps s).Nonempty → ∃! x, Opt caps s x) ∧
    ∀ x, Opt caps s x → (s.filter fun j => caps.A j ⬝ᵥ x = caps.b j).card = 1
  intro s hs
  have h0 : (0 : Fin 3) ∈ s := hs (by decide)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s caps.b ⟨0, h0⟩
  have hopt (x : Fin 1 → ℝ) := cap_opt hj hmin x
  have hb : Function.Injective caps.b := by
    intro a b e
    apply Fin.ext
    have : (a.val : ℝ) = b.val := by dsimp [caps] at e; linarith
    exact_mod_cast this
  refine ⟨⟨caps.b j, ?_⟩, fun _ => ⟨fun _ => caps.b j, (hopt _).2 rfl, ?_⟩,
    fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa [caps, dotProduct, Fin.sum_univ_one] using (caps_region.mp hx) j hj
  · exact fun x hx => funext fun k => by rw [Fin.eq_zero k, (hopt x).1 hx]
  · have hfilt : (s.filter fun k => caps.A k ⬝ᵥ x = caps.b k) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_singleton]
      have heq : caps.A k ⬝ᵥ x = caps.b k ↔ k = j := by
        have hr : caps.A k ⬝ᵥ x = x 0 := by simp [caps, dotProduct]
        rw [hr, (hopt x).1 hx, hb.eq_iff, eq_comm]
      simp only [heq, and_iff_right_iff_imp]
      rintro rfl
      exact hj
    simp [hfilt]

#print axioms prob_optimum_changes_le

end Cslib.Algorithms.Lean.Geometry
