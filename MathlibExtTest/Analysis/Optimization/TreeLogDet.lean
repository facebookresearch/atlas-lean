/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Optimization.TreeLogDet
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Finite tests of the tree log-determinant objective -/

open Finset Matrix SimpleGraph
open MathlibExt.Analysis.Optimization.TreeLogDet
open MathlibExt.Probability.Statistics.GaussianGraphicalModel (gaussLogLik)

noncomputable section

private theorem onlyLeafSum {V : Type*} [DecidableEq V] (v : V)
    (f : ({v} : Finset V) → ℝ) : ∑ l, f l = f ⟨v, mem_singleton_self v⟩ := by
  apply sum_eq_single
  · intro b _ hb
    exact (hb (Subtype.ext (mem_singleton.mp b.property))).elim
  · exact fun h => (h (mem_univ _)).elim

private abbrev rootL : Finset (Fin 1) := {0}

private def noInterior {ι : Type*} : InteriorField rootL ι := fun u =>
  (u.property (mem_singleton.mpr (Subsingleton.elim _ _))).elim

private theorem rootEnergy {V ι : Type*} [Fintype V] [Subsingleton V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : V → Matrix ι ι ℝ) : edgeEnergy G F = 0 := by
  unfold edgeEnergy
  apply sum_eq_zero
  intro e
  induction e using Sym2.ind with
  | _ a b =>
    intro he
    have hab : G.Adj a b := (mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)
    exact ((G.ne_of_adj hab) (Subsingleton.elim a b)).elim

/-- The single root is itself the sole leaf and contributes no edge, for any coupling. -/
private theorem root_eq_score {ι : Type*} [Fintype ι] [DecidableEq ι] (D : LeafData ι)
    (κ : {r : ℝ // 0 < r}) (M : {A : Matrix ι ι ℝ // A.PosDef}) :
    objective (L := rootL) ⊥ (fun _ => D) κ (fun _ => M) noInterior = D.score M := by
  rw [objective, onlyLeafSum (0 : Fin 1), rootEnergy (V := Fin 1) (ι := ι), mul_zero, sub_zero]

private abbrev twoByTwo : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]

private theorem twoByTwo_pd : twoByTwo.PosDef := by
  let u := (![1, -1] : Fin 2 → ℝ)
  have hu : (vecMulVec u u).PosSemidef := by simpa using posSemidef_vecMulVec_self_star u
  have h : twoByTwo = vecMulVec u u + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [twoByTwo, u, vecMulVec, Matrix.one_apply]
  rw [h]
  exact PosDef.posSemidef_add hu PosDef.one

private def twoData : LeafData (Fin 2) := ⟨1, PosSemidef.one, 4, by decide, 3, by norm_num⟩

/-- Determinant 3, trace 4 and off-diagonal sum 2. The factor 4/2 weights only the first two
terms; the sparsity penalty is 3 times 2, not 3 times 1 or 3 times 6. -/
example : objective (L := rootL) ⊥ (fun _ => twoData) ⟨5, by norm_num⟩
    (fun _ => ⟨twoByTwo, twoByTwo_pd⟩) noInterior = 2 * (Real.log 3 - 4) - 6 := by
  rw [root_eq_score]
  norm_num [LeafData.score, twoData, gaussLogLik, twoByTwo, Matrix.det_fin_two_of, Matrix.trace,
    offDiagL1, Fin.sum_univ_two]

private abbrev SMat := Matrix (Fin 1) (Fin 1) ℝ

private def scalarPD (x : ℝ) (hx : 0 < x) : {M : SMat // M.PosDef} :=
  ⟨diagonal (fun _ => x), posDef_diagonal_iff.2 fun _ => hx⟩

private def zeroData : LeafData (Fin 1) := ⟨0, PosSemidef.zero, 2, by decide, 7, by norm_num⟩

private theorem scalarScore (t : ℝ) (ht : 0 < t) : zeroData.score (scalarPD t ht) = Real.log t := by
  norm_num [LeafData.score, scalarPD, zeroData, gaussLogLik, offDiagL1, Matrix.det_diagonal,
    Fin.prod_univ_one, Fin.sum_univ_one]

/-- The zero scalar matrix cannot be submitted as a feasible leaf. -/
example (A : LeafField rootL (Fin 1)) : (A ⟨0, by decide⟩).val ≠ 0 := by
  intro h
  have hpos := (A ⟨0, by decide⟩).property.det_pos
  simp [h] at hpos

/-- For zero scalar covariance even a positive off-diagonal penalty cannot bound the objective. -/
example (b : ℝ) : ∃ A : LeafField rootL (Fin 1),
    b < objective ⊥ (fun _ => zeroData) ⟨3, by norm_num⟩ A noInterior := by
  refine ⟨fun _ => scalarPD (Real.exp (b + 1)) (Real.exp_pos _), ?_⟩
  rw [root_eq_score, scalarScore, Real.log_exp]
  linarith

private abbrev tip : Finset (Fin 2) := {1}

private theorem twoEdges : (pathGraph 2).edgeFinset = {s(0, 1)} := by
  apply Finset.ext
  intro e
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet, mem_singleton, Sym2.eq_iff]
    fin_cases a <;> fin_cases b <;> decide

/-- On `0 — 1`, with root `0` and leaf value `[1]`, moving the interior to `[x]` costs exactly
`3 (x - 1)²`, not twice that. Zero and negative `x` are admissible interior values. -/
example (x : ℝ) : objective (L := tip) (pathGraph 2) (fun _ => zeroData) ⟨3, by norm_num⟩
    (fun _ => scalarPD 1 zero_lt_one) (fun _ => ⟨diagonal (fun _ => x), isSymm_diagonal _⟩) =
      -3 * (x - 1) ^ 2 := by
  rw [objective, onlyLeafSum (1 : Fin 2), scalarScore, edgeEnergy_single_edge _ twoEdges]
  simp [sqDist, assemble, scalarPD, tip, neg_mul]

private abbrev tips : Finset (Fin 3) := {0, 2}

/-- The middle root is the actual common neighbor of the two leaves; the fixed-interior formula
has one independent term for each, even when their coefficients differ. -/
example (D : tips → LeafData (Fin 2)) (κ : {r : ℝ // 0 < r}) (X : InteriorField tips (Fin 2)) :
    ∃ c : ℝ, ∀ A : LeafField tips (Fin 2), objective (pathGraph 3) D κ A X = c +
      ∑ l, ((D l).score (A l) - κ.val * sqDist (A l).val (X ⟨1, by decide⟩).val) := by
  apply fixedInterior_eq_sum (pathGraph 3) D κ X (fun _ => ⟨1, by decide⟩)
  decide

/-- On `0 — 1 — 2` with fixed leaves `0` and `2`, a maximizing interior has at most the energy of
any real interior value, even a non-symmetric one. -/
example (D : tips → LeafData (Fin 2)) (κ : {r : ℝ // 0 < r}) (A : LeafField tips (Fin 2))
    (X : InteriorField tips (Fin 2))
    (h : ∀ Y, objective (pathGraph 3) D κ A Y ≤ objective (pathGraph 3) D κ A X) :
    edgeEnergy (pathGraph 3) (assemble tips (fun l => (A l).val) (fun u => (X u).val)) ≤
      edgeEnergy (pathGraph 3) (assemble tips (fun l => (A l).val) fun _ => !![0, 1; 0, 0]) :=
  (fixedLeaves_iff_minimizes (pathGraph 3) (isTree_pathGraph_add_one 2) ⟨0, by decide⟩ D κ A X).1
    h _

private def twoMult : LeafData (Fin 2) := ⟨1, PosSemidef.one, 2, by decide, 3, by norm_num⟩

/-- At multiplicity two, a leaf reward maximizer is the graphical lasso estimate with weight `0`
on the diagonal and the leaf's penalty `3` off it. -/
example (A : {M : Matrix (Fin 2) (Fin 2) ℝ // M.PosDef}) :
    (∀ B, twoMult.score B ≤ twoMult.score A) ↔
      MathlibExt.Probability.Statistics.GraphicalLasso.IsGraphicalLassoEstimate
        (of fun i j => if i = j then 0 else 3) 1 A.val :=
  twoMult.max_score_iff rfl A

end
