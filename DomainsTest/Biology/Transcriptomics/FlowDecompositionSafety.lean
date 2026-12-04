/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Transcriptomics.FlowDecompositionSafety
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for excess flow and safe paths in flow decompositions

The running example is the flow graph on `Fin 6` with sources `0, 1`, a shared arc `(2, 3)`
and sinks `4, 5`:

`0 → 2` and `1 → 2` carry flow `1`, `2 → 3` carries flow `2`, and `3 → 4` and `3 → 5` carry
flow `1`.

Two decompositions route the two units of flow through the shared arc in opposite ways, so the
path `[0, 2, 3, 4]` (excess flow `0`) is not safe while `[0, 2, 3]` (excess flow `1`) is
`1`-safe and `[2, 3]` is `2`-safe.
-/

@[expose] public section

namespace DomainsTest.Biology.Transcriptomics.FlowDecompositionSafety

open Domains.Biology.Transcriptomics.FlowDecompositionSafety Finset

/-- The example flow on `Fin 6`. -/
def ex : Fin 6 → Fin 6 → ℝ := fun u v =>
  if u = 0 ∧ v = 2 then 1 else if u = 1 ∧ v = 2 then 1 else if u = 2 ∧ v = 3 then 2 else
  if u = 3 ∧ v = 4 then 1 else if u = 3 ∧ v = 5 then 1 else 0

lemma ex_lt {u v : Fin 6} (h : IsEdge ex u v) : u < v := by
  unfold IsEdge ex at h
  fin_cases u <;> fin_cases v <;> simp at h ⊢

lemma acyclic_ex (v : Fin 6) : ¬ Relation.TransGen (IsEdge ex) v v := by
  have key : ∀ a b, Relation.TransGen (IsEdge ex) a b → a < b := by
    intro a b h
    induction h with
    | single h => exact ex_lt h
    | tail _ h ih => exact ih.trans (ex_lt h)
  exact fun h => lt_irrefl v (key v v h)

lemma inflow_ex (v : Fin 6) :
    inflow ex v = if v = 2 then 2 else if v = 3 then 2 else if v = 4 then 1 else
      if v = 5 then 1 else 0 := by
  fin_cases v <;> norm_num [inflow, Fin.sum_univ_six, ex]

lemma outflow_ex (u : Fin 6) :
    outflow ex u = if u = 0 then 1 else if u = 1 then 1 else if u = 2 then 2 else
      if u = 3 then 2 else 0 := by
  fin_cases u <;> norm_num [outflow, Fin.sum_univ_six, ex]

/-- The example is a flow graph. -/
theorem isFlowGraph_ex : IsFlowGraph ex := by
  refine ⟨fun u v => ?_, acyclic_ex, fun v hin hout => ?_⟩
  · unfold ex
    split_ifs <;> norm_num
  · rw [inflow_ex] at hin ⊢
    rw [outflow_ex] at hout ⊢
    fin_cases v <;> simp at hin hout ⊢

/-! ### Edge lists, inflow, outflow and arcs -/

example : edges [(0 : Fin 6), 2, 3, 4] = [(0, 2), (2, 3), (3, 4)] := rfl

example : edges [(2 : Fin 6)] = [] := rfl

example : edges ([] : List (Fin 6)) = [] := rfl

example : inflow ex 2 = 2 := by rw [inflow_ex]; simp

example : inflow ex 0 = 0 := by rw [inflow_ex]; simp

example : outflow ex 3 = 2 := by rw [outflow_ex]; simp

example : outflow ex 4 = 0 := by rw [outflow_ex]; simp

example : IsEdge ex 2 3 := by unfold IsEdge ex; norm_num

example : ¬ IsEdge ex 3 2 := by unfold IsEdge ex; norm_num

/-! ### Flow graphs: a cycle and a conservation failure are rejected -/

/-- A two-vertex cycle. -/
def cyc : Fin 2 → Fin 2 → ℝ := fun u v => if u ≠ v then 1 else 0

example : ¬ IsFlowGraph cyc := by
  intro h
  apply h.acyclic 0
  exact .tail (.single (by unfold IsEdge cyc; norm_num : IsEdge cyc 0 1))
    (by unfold IsEdge cyc; norm_num : IsEdge cyc 1 0)

/-- A path `0 → 1 → 2` whose middle vertex receives `1` and emits `2`. -/
def leaky : Fin 3 → Fin 3 → ℝ := fun u v =>
  if u = 0 ∧ v = 1 then 1 else if u = 1 ∧ v = 2 then 2 else 0

example : ¬ IsFlowGraph leaky := by
  intro h
  have hin : inflow leaky 1 = 1 := by simp [inflow, leaky]
  have hout : outflow leaky 1 = 2 := by simp [outflow, leaky]
  have := h.conservation 1 (by rw [hin]; norm_num) (by rw [hout]; norm_num)
  rw [hin, hout] at this
  norm_num at this

/-! ### Paths and source-to-sink paths -/

example : IsGraphPath ex [0, 2, 3, 4] := by
  simp [IsGraphPath, IsEdge, ex]

example : ¬ IsGraphPath ex [0, 3] := by
  simp [IsGraphPath, IsEdge, ex]

lemma isSourceSinkPath_ex {p : List (Fin 6)}
    (hp : p = [0, 2, 3, 4] ∨ p = [1, 2, 3, 5] ∨ p = [0, 2, 3, 5] ∨ p = [1, 2, 3, 4]) :
    IsSourceSinkPath ex p := by
  rcases hp with rfl | rfl | rfl | rfl <;>
    refine ⟨by simp, by simp [IsGraphPath, IsEdge, ex], ?_, ?_⟩ <;>
    simp [inflow_ex, outflow_ex]

example : IsSourceSinkPath ex [0, 2, 3, 4] := isSourceSinkPath_ex (Or.inl rfl)

example : ¬ IsSourceSinkPath ex [2, 3, 4] := by
  rintro ⟨-, -, hs, -⟩
  have := hs 2 rfl
  rw [inflow_ex] at this
  simp at this

example : ¬ IsSourceSinkPath ex [0] := by
  rintro ⟨h, -⟩
  simp at h

/-! ### Two flow decompositions -/

lemma edge_sum_pair (p q : List (Fin 6)) (hpq : p ≠ q) (u v : Fin 6) :
    (∑ r ∈ ({p, q} : Finset (List (Fin 6))) with (u, v) ∈ edges r, (fun _ => (1 : ℝ)) r) =
      (if (u, v) ∈ edges p then 1 else 0) + (if (u, v) ∈ edges q then 1 else 0) := by
  rw [sum_filter, sum_pair hpq]

/-- The decomposition `{[0, 2, 3, 4], [1, 2, 3, 5]}` with unit weights. -/
def D₁ : FlowDecomposition ex where
  paths := {[0, 2, 3, 4], [1, 2, 3, 5]}
  weight := fun _ => 1
  weight_pos := by simp
  isSourceSinkPath := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact isSourceSinkPath_ex (Or.inl rfl)
    · exact isSourceSinkPath_ex (Or.inr (Or.inl rfl))
  flow_eq := by
    intro u v
    rw [edge_sum_pair _ _ (by decide)]
    fin_cases u <;> fin_cases v <;> norm_num [edges, ex]

/-- The decomposition `{[0, 2, 3, 5], [1, 2, 3, 4]}` with unit weights. -/
def D₂ : FlowDecomposition ex where
  paths := {[0, 2, 3, 5], [1, 2, 3, 4]}
  weight := fun _ => 1
  weight_pos := by simp
  isSourceSinkPath := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact isSourceSinkPath_ex (Or.inr (Or.inr (Or.inl rfl)))
    · exact isSourceSinkPath_ex (Or.inr (Or.inr (Or.inr rfl)))
  flow_eq := by
    intro u v
    rw [edge_sum_pair _ _ (by decide)]
    fin_cases u <;> fin_cases v <;> norm_num [edges, ex]

lemma throughWeight_pair {f : Fin 6 → Fin 6 → ℝ} (D : FlowDecomposition f)
    (p q : List (Fin 6)) (hD : D.paths = {p, q}) (hpq : p ≠ q) (hw : ∀ r, D.weight r = 1)
    (P : List (Fin 6)) :
    throughWeight D P = (if P <:+: p then 1 else 0) + (if P <:+: q then 1 else 0) := by
  rw [throughWeight, hD, sum_filter, sum_pair hpq, hw, hw]

example : throughWeight D₁ [0, 2, 3, 4] = 1 := by
  rw [throughWeight_pair D₁ _ _ rfl (by decide) (fun _ => rfl)]
  have h1 : ([0, 2, 3, 4] : List (Fin 6)) <:+: [0, 2, 3, 4] := by decide
  have h2 : ¬ ([0, 2, 3, 4] : List (Fin 6)) <:+: [1, 2, 3, 5] := by decide
  norm_num [h1, h2]

example : throughWeight D₂ [0, 2, 3, 4] = 0 := by
  rw [throughWeight_pair D₂ _ _ rfl (by decide) (fun _ => rfl)]
  have h1 : ¬ ([0, 2, 3, 4] : List (Fin 6)) <:+: [0, 2, 3, 5] := by decide
  have h2 : ¬ ([0, 2, 3, 4] : List (Fin 6)) <:+: [1, 2, 3, 4] := by decide
  norm_num [h1, h2]

example : throughWeight D₁ [2, 3] = 2 := by
  rw [throughWeight_pair D₁ _ _ rfl (by decide) (fun _ => rfl)]
  have h1 : ([2, 3] : List (Fin 6)) <:+: [0, 2, 3, 4] := by decide
  have h2 : ([2, 3] : List (Fin 6)) <:+: [1, 2, 3, 5] := by decide
  norm_num [h1, h2]

example : throughWeight D₂ [0, 2, 3] = 1 := by
  rw [throughWeight_pair D₂ _ _ rfl (by decide) (fun _ => rfl)]
  have h1 : ([0, 2, 3] : List (Fin 6)) <:+: [0, 2, 3, 5] := by decide
  have h2 : ¬ ([0, 2, 3] : List (Fin 6)) <:+: [1, 2, 3, 4] := by decide
  norm_num [h1, h2]

example : Nonempty (FlowDecomposition ex) := exists_flowDecomposition isFlowGraph_ex

/-- A single path cannot decompose the example flow: the arc `(1, 2)` would carry no weight. -/
example : ¬ ∃ D : FlowDecomposition ex, D.paths = {[0, 2, 3, 4]} := by
  rintro ⟨D, hD⟩
  have h := D.flow_eq 1 2
  rw [hD, sum_filter, sum_singleton] at h
  norm_num [edges, ex] at h

/-! ### Excess flow -/

lemma excessFlow_0234 : excessFlow ex [0, 2, 3, 4] = 0 := by
  rw [excessFlow_eq_sum_sub_outflow ex (by simp)]
  norm_num [edges, outflow_ex, ex]

lemma excessFlow_023 : excessFlow ex [0, 2, 3] = 1 := by
  rw [excessFlow_eq_sum_sub_outflow ex (by simp)]
  norm_num [edges, outflow_ex, ex]

lemma excessFlow_23 : excessFlow ex [2, 3] = 2 := by
  simp [excessFlow, edges, ex]

example : excessFlow ex [2] = 0 := rfl

/-- The diverging definition, unfolded on `[0, 2, 3, 4]`. -/
example : excessFlow ex [0, 2, 3, 4] =
    ex 0 2 - ((∑ v ∈ univ.erase 3, ex 2 v) + ∑ v ∈ univ.erase 4, ex 3 v) := by
  simp [excessFlow, edges]

example : excessFlow ex [0, 2, 3, 4] =
    ((edges [(0 : Fin 6), 2, 3, 4]).map fun e => ex e.1 e.2).sum -
      ([(2 : Fin 6), 3].map (inflow ex)).sum :=
  excessFlow_eq_sum_sub_inflow isFlowGraph_ex (by simp [IsGraphPath, IsEdge, ex]) (by simp)

example : excessFlow ex [0, 2, 3, 4] = ex 3 4 -
    ((edges [(0 : Fin 6), 2, 3]).map fun e => ∑ v ∈ univ.erase e.1, ex v e.2).sum :=
  excessFlow_converging (Q := [0, 2]) isFlowGraph_ex (by simp [IsGraphPath, IsEdge, ex])

/-- Prepending the arc `(0, 2)` to `[2, 3]` lowers the excess flow by
`inflow ex 2 - ex 0 2 = 1`. -/
example : excessFlow ex [0, 2, 3] = excessFlow ex [2, 3] - (inflow ex 2 - ex 0 2) :=
  excessFlow_cons isFlowGraph_ex (by simp [IsGraphPath, IsEdge, ex]) (by simp)

example : excessFlow ex [0, 2, 3] = excessFlow ex [2, 3] - 1 := by
  rw [excessFlow_023, excessFlow_23]
  norm_num

/-- Appending the arc `(3, 4)` to `[0, 2, 3]` lowers the excess flow by
`outflow ex 3 - ex 3 4 = 1`. -/
example : excessFlow ex [0, 2, 3, 4] = excessFlow ex [0, 2, 3] - (outflow ex 3 - ex 3 4) :=
  excessFlow_append ex (P := [0, 2]) (by simp) 3 4

example : excessFlow ex [0, 2, 3, 4] = excessFlow ex [0, 2, 3] - 1 := by
  rw [excessFlow_0234, excessFlow_023]
  norm_num

/-! ### Safety -/

example : excessFlow ex [0, 2, 3, 4] ≤ throughWeight D₂ [0, 2, 3, 4] :=
  excessFlow_le_throughWeight isFlowGraph_ex (by simp [IsGraphPath, IsEdge, ex]) (by simp) D₂

example : ∃ D : FlowDecomposition ex,
    throughWeight D [0, 2, 3, 4] ≤ max (excessFlow ex [0, 2, 3, 4]) 0 :=
  exists_throughWeight_le isFlowGraph_ex (by simp [IsGraphPath, IsEdge, ex]) (by simp)

/-- `[0, 2, 3, 4]` is not `w`-safe for any `w > 0`: the decomposition `D₂` carries no weight on
it. -/
example (w : ℝ) (hw : 0 < w) : ¬ IsWSafe ex w [0, 2, 3, 4] := by
  intro h
  have := h D₂
  rw [throughWeight_pair D₂ _ _ rfl (by decide) (fun _ => rfl)] at this
  have h1 : ¬ ([0, 2, 3, 4] : List (Fin 6)) <:+: [0, 2, 3, 5] := by decide
  have h2 : ¬ ([0, 2, 3, 4] : List (Fin 6)) <:+: [1, 2, 3, 4] := by decide
  simp only [h1, h2, ite_false, add_zero] at this
  linarith

example : ¬ IsSafe ex [0, 2, 3, 4] := by
  rw [isSafe_iff isFlowGraph_ex (by simp [IsGraphPath, IsEdge, ex]) (by simp), excessFlow_0234]
  exact lt_irrefl 0

example : IsWSafe ex 1 [0, 2, 3] := by
  rw [isWSafe_iff isFlowGraph_ex (by simp [IsGraphPath, IsEdge, ex]) (by simp) one_pos,
    excessFlow_023]

example : ¬ IsWSafe ex 2 [0, 2, 3] := by
  rw [isWSafe_iff isFlowGraph_ex (by simp [IsGraphPath, IsEdge, ex]) (by simp) two_pos,
    excessFlow_023]
  norm_num

example : IsSafe ex [0, 2, 3] := by
  rw [isSafe_iff isFlowGraph_ex (by simp [IsGraphPath, IsEdge, ex]) (by simp), excessFlow_023]
  exact one_pos

example : IsWSafe ex 2 [2, 3] := by
  rw [isWSafe_iff isFlowGraph_ex (by simp [IsGraphPath, IsEdge, ex]) (by simp) two_pos,
    excessFlow_23]

/-- A direct check that `[0, 2, 3]` carries weight `1` in `D₁`, matching its excess flow. -/
example : throughWeight D₁ [0, 2, 3] = excessFlow ex [0, 2, 3] := by
  rw [throughWeight_pair D₁ _ _ rfl (by decide) (fun _ => rfl), excessFlow_023]
  have h1 : ([0, 2, 3] : List (Fin 6)) <:+: [0, 2, 3, 4] := by decide
  have h2 : ¬ ([0, 2, 3] : List (Fin 6)) <:+: [1, 2, 3, 5] := by decide
  norm_num [h1, h2]

end DomainsTest.Biology.Transcriptomics.FlowDecompositionSafety
