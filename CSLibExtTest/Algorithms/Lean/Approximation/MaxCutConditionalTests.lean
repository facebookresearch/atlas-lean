/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxCutConditional
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation

/-!
# Weighted MAX-CUT and the method of conditional expectations: tests

The cut weight, the closed-form score `cutScore` and the algorithm `conditionalCut` are
computable over `ℚ`, so the fixtures are checked by `decide +kernel`.

* One weighted edge of weight `5`: the average cut weight is `5 / 2`, the optimum is `5`, and the
  algorithm certifies `5`.
* The empty graph: every score is zero.
* Unit weights recover `cutCount` and the identity `sum_cutCount`.
* The triangle `⊤ : SimpleGraph (Fin 3)` with unit weights: the expected cut weight is `3 / 2`,
  the optimum is `2`, each edge is cut by half of the assignments, no assignment cuts all three
  edges (so the edge indicators are not jointly independent: `0 ≠ 1 / 8`), and two of the eight
  assignments cut nothing. The scores of the run along `0, 1, 2` are `3 / 2` with nothing fixed,
  still `3 / 2` after `0 ↦ false`, `1` for `00` and `2` for `01`, and both `010` and `011` cut
  `2`; ties go to `false`, so the run returns `010` with trace `[3/2, 3/2, 2, 2]`.
* Each step is greedy (`condStep_cutScore`): on the triangle and on a weighted triangle where the
  weights, not the counts, of the fixed neighbors decide, with ties going to `false`.
* The path `0 - 2 - 3 - 1` along the order `0, 1, 2, 3`: the run cuts `2` edges while the optimum
  cuts `3`, so derandomization meets its guarantee without optimizing.
* `CutCertificate.check` reads only the assignment: a forged, decreasing trace passes it.
-/

namespace Cslib.Algorithms.Lean.MaxCut

/-! ### One weighted edge -/

/-- The single edge of `⊤ : SimpleGraph (Fin 2)`, of weight `5`. -/
abbrev edgeW : Sym2 (Fin 2) → ℚ := fun _ => 5

example : totalWeight (⊤ : SimpleGraph (Fin 2)) edgeW = 5 := by decide +kernel

example : cutWeight (⊤ : SimpleGraph (Fin 2)) edgeW ![true, false] = 5 := by decide +kernel

example : cutWeight (⊤ : SimpleGraph (Fin 2)) edgeW ![true, true] = 0 := by decide +kernel

/-- The average over the four assignments, directly and through `avg_cutWeight`. -/
example : (∑ x : Fin 2 → Bool, cutWeight (⊤ : SimpleGraph (Fin 2)) edgeW x) / 2 ^ 2 = 5 / 2 := by
  decide +kernel

example : (∑ x : Fin 2 → Bool, cutWeight (⊤ : SimpleGraph (Fin 2)) edgeW x) / 2 ^ 2 = 5 / 2 := by
  rw [show (2 : ℚ) ^ 2 = 2 ^ Fintype.card (Fin 2) by simp, avg_cutWeight]
  decide +kernel

example : maxCutWeight (⊤ : SimpleGraph (Fin 2)) edgeW = 5 := by decide +kernel

example : (conditionalCut (⊤ : SimpleGraph (Fin 2)) edgeW [0, 1]).trace = [5 / 2, 5 / 2, 5] := by
  decide +kernel

example : (conditionalCut (⊤ : SimpleGraph (Fin 2)) edgeW [0, 1]).assignment = ![false, true] := by
  decide +kernel

/-- With an empty vertex order, the score is still the initial mean. Unvisited vertices default
to `false`, so the returned assignment cuts nothing and fails the certificate check. -/
example : let c := conditionalCut (⊤ : SimpleGraph (Fin 2)) edgeW []
    c.trace = [5 / 2] ∧ cutWeight ⊤ edgeW c.assignment = 0 ∧ c.check ⊤ edgeW = false := by
  decide +kernel

/-- On a repeated free endpoint the formula returns one half, although no assignment can
separate a vertex from itself. Its probability interpretation requires distinct endpoints. -/
example : pairScore (R := ℚ) (fun _ : Fin 1 => none) 0 0 = 1 / 2 ∧
    (Finset.univ.filter fun x : Fin 1 → Bool => x 0 ≠ x 0).card = 0 := by
  decide +kernel

/-- A negative weight: the run still reaches half the total weight, here by cutting nothing. -/
example : (conditionalCut (⊤ : SimpleGraph (Fin 2)) (fun _ => (-1 : ℚ)) [0, 1]).trace =
    [-1 / 2, -1 / 2, 0] := by
  decide +kernel

/-! ### The empty graph -/

example : totalWeight (⊥ : SimpleGraph (Fin 3)) (fun _ => (1 : ℚ)) = 0 := by decide +kernel

example : maxCutWeight (⊥ : SimpleGraph (Fin 3)) (fun _ => (1 : ℚ)) = 0 := by decide +kernel

example : (conditionalCut (⊥ : SimpleGraph (Fin 3)) (fun _ => (1 : ℚ)) [0, 1, 2]).trace =
    [0, 0, 0, 0] := by
  decide +kernel

/-- An order that repeats a vertex: the second visit does nothing. -/
example : (conditionalCut (⊤ : SimpleGraph (Fin 2)) edgeW [0, 0, 1]).trace =
    [5 / 2, 5 / 2, 5 / 2, 5] := by
  decide +kernel

/-! ### Unit weights -/

/-- With unit weights, `sum_cutWeight` specializes to `sum_cutCount`. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x : V → Bool, (cutCount G x : ℚ)) = 2 ^ Fintype.card V * G.edgeFinset.card / 2 := by
  simp only [← cutWeight_one (R := ℚ), sum_cutWeight, totalWeight, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-! ### The triangle -/

/-- The triangle, with unit weights. -/
abbrev triW : Sym2 (Fin 3) → ℚ := fun _ => 1

example : totalWeight (⊤ : SimpleGraph (Fin 3)) triW = 3 := by decide +kernel

/-- The expected cut weight of a uniform assignment is `3 / 2`. -/
example : (∑ x : Fin 3 → Bool, cutWeight (⊤ : SimpleGraph (Fin 3)) triW x) / 2 ^ 3 = 3 / 2 := by
  decide +kernel

/-- The optimum is `2`. -/
example : maxCutWeight (⊤ : SimpleGraph (Fin 3)) triW = 2 := by decide +kernel

example : ∀ x : Fin 3 → Bool, cutWeight (⊤ : SimpleGraph (Fin 3)) triW x ≤ 2 := by decide +kernel

/-- Each edge is cut by four of the eight assignments: marginal `1 / 2`. -/
example : (Finset.univ.filter fun x : Fin 3 → Bool => x 0 ≠ x 1).card = 4 := by decide

example : (Finset.univ.filter fun x : Fin 3 → Bool => x 1 ≠ x 2).card = 4 := by decide

example : (Finset.univ.filter fun x : Fin 3 → Bool => x 0 ≠ x 2).card = 4 := by decide

/-- No assignment cuts all three edges, so the probability is `0`, not `(1 / 2) ^ 3 = 1 / 8`:
the edge indicators are not jointly independent. -/
example : (Finset.univ.filter fun x : Fin 3 → Bool => x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 0 ≠ x 2).card =
    0 := by
  decide

/-- Two of the eight assignments cut nothing, so the mean is not a per-run guarantee. -/
example : (Finset.univ.filter fun x : Fin 3 → Bool =>
    cutWeight (⊤ : SimpleGraph (Fin 3)) triW x = 0).card = 2 := by
  decide +kernel

example : cutWeight (⊤ : SimpleGraph (Fin 3)) triW (fun _ => false) = 0 :=
  cutWeight_const _ _ false

/-! #### The scores along the run -/

example : cutScore (⊤ : SimpleGraph (Fin 3)) triW (fun _ => none) = 3 / 2 := by decide +kernel

example : cutScore (⊤ : SimpleGraph (Fin 3)) triW ![some false, none, none] = 3 / 2 := by
  decide +kernel

example : cutScore (⊤ : SimpleGraph (Fin 3)) triW ![some false, some false, none] = 1 := by
  decide +kernel

example : cutScore (⊤ : SimpleGraph (Fin 3)) triW ![some false, some true, none] = 2 := by
  decide +kernel

example : cutWeight (⊤ : SimpleGraph (Fin 3)) triW ![false, true, false] = 2 := by decide +kernel

example : cutWeight (⊤ : SimpleGraph (Fin 3)) triW ![false, true, true] = 2 := by decide +kernel

/-- The closed form agrees with the average over the completions. -/
example : condAvg (cutWeight (⊤ : SimpleGraph (Fin 3)) triW) ![some false, some false, none] =
    1 := by
  rw [← cutScore_eq_condAvg]
  decide +kernel

example : condAvg (cutWeight (⊤ : SimpleGraph (Fin 3)) triW) ![some false, some false, none] =
    1 := by
  decide +kernel

/-! #### The run and its certificate -/

example : (conditionalCut (⊤ : SimpleGraph (Fin 3)) triW [0, 1, 2]).trace =
    [3 / 2, 3 / 2, 2, 2] := by
  decide +kernel

example : (conditionalCut (⊤ : SimpleGraph (Fin 3)) triW [0, 1, 2]).assignment =
    ![false, true, false] := by
  decide +kernel

example : (conditionalCut (⊤ : SimpleGraph (Fin 3)) triW [0, 1, 2]).check ⊤ triW = true := by
  decide +kernel

/-- The general theorem on the triangle: the run reaches the optimum `2`. -/
example : maxCutWeight (⊤ : SimpleGraph (Fin 3)) triW ≤
    2 * cutWeight ⊤ triW (conditionalCut (⊤ : SimpleGraph (Fin 3)) triW [0, 1, 2]).assignment :=
  maxCutWeight_le_two_mul_conditionalCut (fun _ _ => zero_le_one) (by decide)

/-- A certificate that cuts nothing fails the check. -/
example : (CutCertificate.mk (fun _ => false) [] : CutCertificate (Fin 3) ℚ).check ⊤ triW =
    false := by
  decide +kernel

/-! ### Each step is greedy -/

/-- In the run on the triangle, after `0 ↦ false`, vertex `1` has one neighbor fixed to `false`
and none fixed to `true`, so the step puts it on `true`. -/
example : fixedNeighborWeight (⊤ : SimpleGraph (Fin 3)) triW ![some false, none, none] 1 false =
    1 := by
  decide +kernel

example : fixedNeighborWeight (⊤ : SimpleGraph (Fin 3)) triW ![some false, none, none] 1 true =
    0 := by
  decide +kernel

example : condStep (cutScore (⊤ : SimpleGraph (Fin 3)) triW) ![some false, none, none] 1 =
    ![some false, some true, none] := by
  rw [condStep_cutScore _ _ (by decide)]
  decide +kernel

/-- A tie (one fixed neighbor on each side) goes to `false`. -/
example : condStep (cutScore (⊤ : SimpleGraph (Fin 3)) triW) ![some false, some true, none] 2 =
    ![some false, some true, some false] := by
  rw [condStep_cutScore_one _ (by decide)]
  decide +kernel

/-- So does the tie with no fixed neighbor at all. -/
example : condStep (cutScore (⊤ : SimpleGraph (Fin 3)) triW) (fun _ => none) 0 =
    ![some false, none, none] := by
  rw [condStep_cutScore_one _ (by decide)]
  decide +kernel

/-- Weights, not counts, decide: with `w s(0, 2) = 5` and the other weights `1`, vertex `2` has
one neighbor on each side, but the one on `false` weighs `5`, so `2` goes to `true`; unit
weights would put it on `false`. -/
abbrev heavyW : Sym2 (Fin 3) → ℚ := fun e => if e = s(0, 2) then 5 else 1

example : condStep (cutScore (⊤ : SimpleGraph (Fin 3)) heavyW) ![some false, some true, none] 2 =
    ![some false, some true, some true] := by
  rw [condStep_cutScore _ _ (by decide)]
  decide +kernel

example : fixedNeighborWeight (⊤ : SimpleGraph (Fin 3)) heavyW ![some false, some true, none] 2
    false = 5 := by
  decide +kernel

/-- The score difference is the neighbor-weight difference. -/
example : cutScore (⊤ : SimpleGraph (Fin 3)) heavyW ![some false, some true, some true] -
    cutScore (⊤ : SimpleGraph (Fin 3)) heavyW ![some false, some true, some false] = 4 := by
  decide +kernel

/-! ### Derandomization is not optimization: the path `0 - 2 - 3 - 1` -/

/-- The path with edges `s(0, 2)`, `s(2, 3)`, `s(3, 1)`. -/
def pathAdj (a b : Fin 4) : Bool :=
  (a.val, b.val) ∈ [(0, 2), (2, 0), (2, 3), (3, 2), (3, 1), (1, 3)]

/-- The path as a simple graph. -/
def pathG : SimpleGraph (Fin 4) where
  Adj a b := pathAdj a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel pathG.Adj := fun a b => inferInstanceAs (Decidable (pathAdj a b = true))

/-- Along the order `0, 1, 2, 3` the run ties at `0`, `1` and `3` and returns `0010`, which cuts
`2` of the `3` edges. -/
example : (conditionalCut pathG (fun _ => (1 : ℚ)) [0, 1, 2, 3]).trace =
    [3 / 2, 3 / 2, 3 / 2, 2, 2] := by
  decide +kernel

example : (conditionalCut pathG (fun _ => (1 : ℚ)) [0, 1, 2, 3]).assignment =
    ![false, false, true, false] := by
  decide +kernel

/-- The path is bipartite, so the optimum cuts all three edges: the run is strictly suboptimal,
though it meets its guarantee `2 ≥ 3 / 2`. -/
example : maxCutWeight pathG (fun _ => (1 : ℚ)) = 3 := by decide +kernel

example : cutWeight pathG (fun _ => (1 : ℚ))
      (conditionalCut pathG (fun _ => (1 : ℚ)) [0, 1, 2, 3]).assignment <
    maxCutWeight pathG (fun _ => (1 : ℚ)) := by
  decide +kernel

/-! ### The check reads only the assignment -/

/-- A forged trace with a good assignment passes the check: the check certifies the assignment,
not the trace. -/
example : (CutCertificate.mk ![false, true, false] [100, 0, -7] : CutCertificate (Fin 3) ℚ).check
    ⊤ triW = true := by
  decide +kernel

/-- That trace is not the trace of a run: it decreases, and it differs from the trace of
`conditionalCut`. -/
example : ¬ ([100, 0, -7] : List ℚ).IsChain (· ≤ ·) := by decide +kernel

example : (conditionalCut (⊤ : SimpleGraph (Fin 3)) triW [0, 1, 2]).trace ≠ [100, 0, -7] := by
  decide +kernel

end Cslib.Algorithms.Lean.MaxCut
