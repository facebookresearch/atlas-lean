/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph.Paths
public import Mathlib.Order.Bounds.Defs

/-!
# Minimum-demerit paragraph line breaking

Return original end offsets and the least total signed line charge. Since the feasible
break graph has its original offset order as a topological order, negative charges cause
no difficulty. This solver delegates relaxation and predecessor extraction to the existing
integer DAG implementation rather than introducing a second shortest-path routine.

Historical reference: D. E. Knuth and M. F. Plass, *Breaking paragraphs into lines*, Software:
Practice and Experience 11 (no. 11), November 1981, pp. 1119–1184, DOI 10.1002/spe.4380111102
(not read; unverified). The model and proofs here are independent; no assertion about that work's
formulas or implementation is needed.
-/

public section
namespace Cslib.Algorithms.Lean.Paragraph
open BellmanFord DAGShortestPaths
variable {α : Type*}

/-- **Exact signed optimum and the original word-end positions.** Return `none` exactly
when no layout fits the hard constraints. For empty input the empty path has cost zero;
for nonempty input the final offset is present even when its slack is free.

Source: algorithm proved here by applying `DAGShortestPaths.run` to the legal lines. -/
@[expose] def solve (r : Style) (xs : List (Word α)) : Option (ℤ × List ℕ) :=
  let d := (run (edges r xs) 0 (List.finRange _) (order_valid r xs)).ret
  (d.pathTo? (Fin.last xs.length)).map
    (fun path => (pathWeight path,path.map (fun e => e.target.val)))

/-- **Acceptance, attainment, and optimality over all original-word layouts.** Any
admissible split of the original paragraph is a competitor, including tied partitions.
Every returned end list names an attaining layout and its price is least over all such
layouts, not a greedy best-fit choice at each individual line.

Source: `DAGShortestPaths.run_pathTo?_spec` and the cost-preserving layout reduction here. -/
theorem solve_spec (r : Style) (xs : List (Word α)) :
    ((solve r xs).isSome ↔ ∃ ends v, Layout r xs ends v) ∧
    ∀ v ends, solve r xs = some (v,ends) → Layout r xs ends v ∧
      IsLeast {t | ∃ cuts, Layout r xs cuts t} v := by
  let E := edges r xs; let last := Fin.last xs.length
  let result := (run E 0 (List.finRange _) (order_valid r xs)).ret
  have emit {v ends} (ret : solve r xs = some (v,ends)) : Layout r xs ends v ∧
      ∀ t cuts, Layout r xs cuts t → v ≤ t := by
    obtain ⟨path,h,eq⟩ := Option.map_eq_some_iff.mp ret; cases eq
    obtain ⟨legal,_,_,best⟩ := run_pathTo?_spec E 0 (List.finRange _) (order_valid r xs) last path h
    refine ⟨(layout_iff_path ..).mpr ⟨path,legal,rfl,rfl⟩,?_⟩; intro t cuts ok
    obtain ⟨q,legal,val,_⟩ := (layout_iff_path ..).mp ok; exact (best q legal).trans_eq val
  constructor
  · constructor
    · intro yes; obtain ⟨⟨v,es⟩,ret⟩ := Option.isSome_iff_exists.mp yes; exact ⟨es,v,(emit ret).1⟩
    · rintro ⟨es,v,ok⟩; obtain ⟨p,h,_,_⟩ := (layout_iff_path ..).mp ok
      cases hp : result.pathTo? last with
      | none =>
        have hd := (run_pathTo?_eq_none_iff E 0 (List.finRange _) (order_valid r xs) last).mp hp
        have no := (run_distance_eq_none_iff E 0 (List.finRange _) (order_valid r xs) last).mp hd
        exact (no (reachable_iff_exists_isWeightedPath.mpr ⟨p,h⟩)).elim
      | some p => unfold solve; change ((result.pathTo? last).map _).isSome; rw [hp]; rfl
  · intro v es ret; obtain ⟨ok,best⟩ := emit ret; exact ⟨ok,⟨es,ok⟩,fun _ ⟨cs,h⟩ => best _ cs h⟩

/-- **Replay the selected offsets on the original input.** Splitting at the reported
ends preserves *every* original word occurrence, in order, with no empty lines. All
reported ends strictly increase from zero, and independently re-scoring the rendered
lines gives the returned total including the correct terminal rule.

Source: replay correctness proved here with `List.splitAtEnds_factorEnds`. -/
theorem render_spec {r : Style} {xs : List (Word α)} {v ends} (ret : solve r xs = some (v, ends)) :
    let lines := xs.splitAtEnds 0 ends
    lines.flatten = xs ∧ (∀ l ∈ lines, l ≠ []) ∧ List.factorEnds 0 lines = ends ∧
      (0::ends).Pairwise (· < ·) ∧ assess r lines = some v := by
  obtain ⟨ls,flat,idx,price⟩ := ((solve_spec r xs).2 _ _ ret).1
  obtain rfl := flat; obtain rfl := idx; rw [List.splitAtEnds_factorEnds]
  have ne := nonempty_lines price; exact ⟨rfl,ne,rfl,List.factorEnds_strict ls 0 ne,price⟩

/-- **Sharp decision threshold.** A returned layout has demerit at most the budget if
and only if some literal layout has demerit at most that budget. Budgets may themselves
be negative, and unreachable is distinct from any finite demerit.

Source: threshold consequence of the attained minimum proved here. -/
theorem budget_iff (r : Style) (xs : List (Word α)) (budget : ℤ) :
    (∃ v cuts, solve r xs = some (v,cuts) ∧ v ≤ budget) ↔
      ∃ w cuts, Layout r xs cuts w ∧ w ≤ budget := by
  obtain ⟨accept,sound⟩ := solve_spec r xs; constructor
  · rintro ⟨v,cuts,ret,le⟩; exact ⟨v,cuts,(sound _ _ ret).1,le⟩
  · rintro ⟨w,cuts,ok,le⟩
    obtain ⟨⟨v,c⟩,ret⟩ := Option.isSome_iff_exists.mp (accept.mpr ⟨cuts,w,ok⟩)
    exact ⟨v,c,ret,((sound _ _ ret).2.2 ⟨cuts,ok⟩).trans le⟩

/-- **Relaxation counts for the actual solver's forward pass.** Visit every boundary
exactly once and relax each emitted legal line once; preparation, finding the path, and
integer arithmetic are not charged in these existing counters.

Source: direct specialization of `DAGShortestPaths.run_vertexVisits` and `run_edgeRelaxations`. -/
theorem relaxation_counts (r : Style) (xs : List (Word α)) :
    let pass := run (edges r xs) 0 (List.finRange _) (order_valid r xs)
    pass.time.vertexVisits = xs.length + 1 ∧ pass.time.edgeRelaxations = (edges r xs).length :=
  ⟨run_vertexVisits ..,run_edgeRelaxations ..⟩

end Cslib.Algorithms.Lean.Paragraph
