/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.SizedGraphTransferMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Tests for weighted sized-graph transfer matrices -/

namespace MetaMathlibExt.Tests.SizedGraphTransferMatrix

open Quiver

private def Arrows : Bool → Bool → Type
  | false, false => Unit
  | false, true => Fin 3
  | true, _ => Empty

local instance : Quiver Bool := ⟨Arrows⟩

local instance (i j : Bool) : Fintype (i ⟶ j) := by
  cases i <;> cases j <;> change Fintype (Arrows _ _) <;> simp only [Arrows] <;> infer_instance

private def edgeSize : ∀ {i j : Bool}, (i ⟶ j) → ℕ
  | false, false, _ => 2
  | false, true, e => if (show Fin 3 from e).val = 2 then 4 else 1
  | true, false, _ => 1
  | true, true, _ => 1

private def edgeWeight : ∀ {i j : Bool}, (i ⟶ j) → ℝ
  | false, false, _ => 7
  | false, true, e => (e : Fin 3).val + 2
  | true, false, _ => 1
  | true, true, _ => 1

private def G : SizedGraph Bool where
  size := edgeSize
  weight := edgeWeight
  size_pos := by
    intro i j e
    cases i <;> cases j
    all_goals norm_num [edgeSize]
    split <;> norm_num
  weight_pos := by
    intro i j e
    cases i <;> cases j
    all_goals simp [edgeWeight]
    positivity

private abbrev loop : false ⟶ false := ()
private abbrev last : false ⟶ true := (2 : Fin 3)
private def twoEdgeWalk : Path false true := (Path.nil.cons loop).cons last

example : twoEdgeWalk.length = 2 ∧ G.walkSize twoEdgeWalk = 6 ∧ G.walkWeight twoEdgeWalk = 28 := by
  norm_num [twoEdgeWalk, SizedGraph.walkSize, SizedGraph.walkWeight, G, edgeSize, edgeWeight]

example : G.walkSize (Path.nil : Path false false) = 0 ∧
    G.walkWeight (Path.nil : Path false false) = 1 := by
  simp [SizedGraph.walkSize, SizedGraph.walkWeight]

example : (G.transferMatrix false true).coeff 1 = 5 := by
  change (∑ e : Fin 3, Polynomial.monomial (edgeSize (i := false) (j := true) e)
    (edgeWeight (i := false) (j := true) e)).coeff 1 = 5
  norm_num [Fin.sum_univ_succ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    edgeSize, edgeWeight]

example : (G.transferMatrix false true).coeff 4 = 4 := by
  change (∑ e : Fin 3, Polynomial.monomial (edgeSize (i := false) (j := true) e)
    (edgeWeight (i := false) (j := true) e)).coeff 4 = 4
  norm_num [Fin.sum_univ_succ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    edgeSize, edgeWeight]

example : G.transferMatrix true false = 0 := by
  change (∑ e : Empty, Polynomial.monomial (edgeSize (i := true) (j := false) e)
    (edgeWeight (i := true) (j := false) e)) = 0
  simp

example : IsProperTransferMatrix G.transferMatrix := G.isProperTransferMatrix

end MetaMathlibExt.Tests.SizedGraphTransferMatrix
