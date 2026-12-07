/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- One arc `0 → 1` of capacity `1` from the source `0` to the sink `1`, requirement `R`, no
homologous pairs. -/
private abbrev arcR (R : ℕ) : IntegralFlowHomologousArcsInstance := (2, [(0, 1, 1)], 0, 1, R, [])

/-- Arcs `0 → 2` and `0 → 1` of capacity `1`, source `0`, sink `2`, requirement `1`, and the
given homologous pairs. Vertex `1` has no outgoing arc. -/
private abbrev fork (H : List ((ℕ × ℕ) × (ℕ × ℕ))) : IntegralFlowHomologousArcsInstance :=
  (3, [(0, 2, 1), (0, 1, 1)], 0, 2, 1, H)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : IntegralFlowHomologousArcsInstance) :
    integralFlowHomologousArcsDec (bitEncode i) = true ↔
      WellFormed i ∧ IntegralFlowHomologousArcsFeasible i := by
  simp [integralFlowHomologousArcsDec, bitDecode_bitEncode]

/-- `capacity` reads an arc's capacity and defaults to `0` off the arcs. -/
example : capacity (arcR 1) 0 1 = 1 ∧ capacity (arcR 1) 1 0 = 0 := ⟨rfl, rfl⟩

/-- One unit on the arc `0 → 1` meets the requirement `1`. -/
private theorem arc1_feasible : IntegralFlowHomologousArcsFeasible (arcR 1) := by
  let f : Fin 2 → Fin 2 → ℕ := fun u v => if u = 0 ∧ v = 1 then 1 else 0
  have hcap : ∀ u v : Fin 2, f u v ≤ capacity (arcR 1) u v := by decide
  refine ⟨by decide, by decide, f, ⟨fun _ _ => Nat.cast_nonneg _,
    fun u v => Nat.cast_le.mpr (hcap u v), ?_⟩, by simp, ?_⟩
  · rintro ⟨v, hv⟩ h0 h1
    simp only [ne_eq, Fin.mk.injEq] at h0 h1
    change v < 2 at hv
    omega
  · simp [f]

/-- The decision problem accepts the one-arc instance with requirement `1`. -/
example : integralFlowHomologousArcsDec (bitEncode (arcR 1)) = true := by
  have hw : WellFormed (arcR 1) := by unfold WellFormed arcs; decide
  simp [integralFlowHomologousArcsDec, bitDecode_bitEncode, hw, arc1_feasible]

/-- Without homologous pairs, one unit on `0 → 2` meets the requirement. -/
private theorem fork_feasible : IntegralFlowHomologousArcsFeasible (fork []) := by
  let f : Fin 3 → Fin 3 → ℕ := fun u v => if u = 0 ∧ v = 2 then 1 else 0
  have hcap : ∀ u v : Fin 3, f u v ≤ capacity (fork []) u v := by decide
  refine ⟨by decide, by decide, f, ⟨fun _ _ => Nat.cast_nonneg _,
    fun u v => Nat.cast_le.mpr (hcap u v), ?_⟩, by simp, ?_⟩
  · rintro ⟨v, hv⟩ h0 h2
    simp only [ne_eq, Fin.mk.injEq] at h0 h2
    change v < 3 at hv
    obtain rfl : v = 1 := by omega
    simp [f]
  · simp [f]

/-- The decision problem accepts the fork without homologous pairs. -/
example : integralFlowHomologousArcsDec (bitEncode (fork [])) = true := by
  have hw : WellFormed (fork []) := by unfold WellFormed arcs; decide
  simp [integralFlowHomologousArcsDec, bitDecode_bitEncode, hw, fork_feasible]

/-- Tying `0 → 2` to the dead-end arc `0 → 1` forces both flows to `0`. -/
private theorem fork_homologous_infeasible :
    ¬ IntegralFlowHomologousArcsFeasible (fork [((0, 2), (0, 1))]) := by
  rintro ⟨hs, ht, f, ⟨-, hcap, hcons⟩, hhom, hR⟩
  have c : ∀ u v : Fin 3, f u v ≤ capacity (fork [((0, 2), (0, 1))]) u v :=
    fun u v => Nat.cast_le.mp (hcap u v)
  have c10 := c 1 0
  have c11 := c 1 1
  have c12 := c 1 2
  have c20 := c 2 0
  have c21 := c 2 1
  have c22 := c 2 2
  change f 1 0 ≤ 0 at c10
  change f 1 1 ≤ 0 at c11
  change f 1 2 ≤ 0 at c12
  change f 2 0 ≤ 0 at c20
  change f 2 1 ≤ 0 at c21
  change f 2 2 ≤ 0 at c22
  have h1 := hcons 1 (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
  simp only [Fin.sum_univ_three] at h1 hR
  have h1' : f 0 1 + f 1 1 + f 2 1 = f 1 0 + f 1 1 + f 1 2 := by exact_mod_cast h1
  have heq : f 0 2 = f 0 1 := hhom _ (List.mem_singleton_self _) 0 2 0 1 rfl rfl
  have hR' : (1 : ℝ) ≤ (f 0 2 + f 1 2 + f 2 2 : ℕ) - (f 2 0 + f 2 1 + f 2 2 : ℕ) := by
    push_cast
    simp only [Nat.cast_one] at hR
    exact hR
  have : f 0 2 + f 1 2 + f 2 2 = 0 := by omega
  rw [this] at hR'
  simp at hR'
  linarith [(Nat.cast_nonneg (f 2 0 + f 2 1 + f 2 2) : (0 : ℝ) ≤ _)]

/-- The decision problem rejects the well-formed fork with the homologous pair. -/
example : WellFormed (fork [((0, 2), (0, 1))]) ∧
    integralFlowHomologousArcsDec (bitEncode (fork [((0, 2), (0, 1))])) = false := by
  refine ⟨by unfold WellFormed arcs; decide, ?_⟩
  simp [integralFlowHomologousArcsDec, bitDecode_bitEncode, fork_homologous_infeasible]

/-- With requirement `0` the zero flow satisfies feasibility on its own. -/
private theorem arc0_feasible : IntegralFlowHomologousArcsFeasible (arcR 0) :=
  ⟨by decide, by decide, fun _ _ => 0, ⟨fun _ _ => by simp, fun _ _ => by simp,
    fun _ _ _ => by simp⟩, by simp, by simp⟩

/-- Well-formedness requires a positive requirement, so the decision problem rejects `0`. -/
example : ¬ WellFormed (arcR 0) ∧ integralFlowHomologousArcsDec (bitEncode (arcR 0)) = false := by
  have hw : ¬ WellFormed (arcR 0) := by unfold WellFormed arcs; decide
  exact ⟨hw, by simp [integralFlowHomologousArcsDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an arc of capacity `0`. -/
example : ¬ WellFormed ((2, [(0, 1, 0)], 0, 1, 1, []) : IntegralFlowHomologousArcsInstance) := by
  unfold WellFormed arcs; decide

/-- Malformed: a homologous pair naming a pair that is not an arc. -/
example : ¬ WellFormed (fork [((0, 2), (1, 2))]) := by
  unfold WellFormed arcs; decide

/-- Malformed: the same arc listed twice with different capacities. -/
example : ¬ WellFormed
    ((2, [(0, 1, 1), (0, 1, 2)], 0, 1, 1, []) : IntegralFlowHomologousArcsInstance) := by
  unfold WellFormed arcs; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : integralFlowHomologousArcsDec [true] = false := by
  have h : bitDecode (α := IntegralFlowHomologousArcsInstance) [true] = none := rfl
  simp [integralFlowHomologousArcsDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs
