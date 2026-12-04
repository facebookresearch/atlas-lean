/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.TreeHMMSpectral
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! Tests for the population identities of product-projection spectral learning for tree HMMs.

* **Tensors.** `P(A, B, C)` of the constant tensor `1` on one index with `A = B = C = (2)` is
  `8`; `∑ₕ Xₕ ⊗ Xₕ ⊗ Xₕ` for `X = (1 2)` is `1 + 8 = 9`; the cubic form of the constant
  tensor `1` is `v³`, so it is `8` at `v = 2` and `-1` at `v = -1`.
* **Symmetrization.** With identity projections the first and second symmetrization matrices
  are `P₂₃` and `P₂₁` when `P₁₃` and `P₃₁` are the identity, and `0` when they are `0`; the
  symmetrized second moment of `!![0, 1; 0, 0]` is its symmetric part.
* **The model `M₁`.** One node, two states and two observations, emission matrix the
  identity, initial law `(1/3, 2/3)`, state `0` moving to either state with probability `1/2`
  and state `1` moving to state `0`. Then `P(x = (0, 0, 1)) = 1/3 · 1/2 · 1/2 = 1/12`, the path
  state law at time `2` is `(5/6, 1/6)`, and the joint law of the states at times `2` and `1`
  puts `1/6` on `(1, 0)` and `0` on `(1, 1)`.
* **Paths.** In the two-node tree `M₂` (root `0`, parent of `1` equal to `0`) the path of `1`
  contains `0` but the path of `0` does not contain `1`, and no tree HMM on one node has the
  node as its own parent.
* **Algorithms.** `(1, 0)ᵀ` spans the top left singular vector of `diag(2, 1)` but `(0, 1)ᵀ`
  does not; `(1/2)` whitens `(4)` but `(1)` does not; the sign routine is a robust decomposer
  on one coordinate but the zero routine is not; with the zero weight the only output of
  Algorithm 1 is `0`.
-/

@[expose] public section

open Matrix Finset Domains.Biology.Omics.TreeHMMSpectral

namespace DomainsTest.Biology.Omics.TreeHMMSpectral

/-! ### Tensors -/

example : tensorApply (fun (_ _ _ : Fin 1) => (1 : ℝ)) !![2] !![2] !![2] 0 0 0 = 8 := by
  simp [tensorApply]
  norm_num

example : tensorApply (fun (_ _ _ : Fin 1) => (1 : ℝ)) !![2] !![2] !![-1] 0 0 0 ≠ 4 := by
  simp [tensorApply]
  norm_num

example : tripleProduct !![(1 : ℝ), 2] !![(1 : ℝ), 2] !![(1 : ℝ), 2] 0 0 0 = 9 := by
  simp [tripleProduct, Fin.sum_univ_two]
  norm_num

example : tripleProduct !![(1 : ℝ), 2] !![(1 : ℝ), 2] !![(1 : ℝ), 2] 0 0 0 ≠ 3 := by
  simp [tripleProduct, Fin.sum_univ_two]
  norm_num

example : tensorEval (fun (_ _ _ : Fin 1) => (1 : ℝ)) ![2] = 8 := by
  simp [tensorEval]
  norm_num

example : tensorEval (fun (_ _ _ : Fin 1) => (1 : ℝ)) ![-1] ≠ 1 := by
  simp [tensorEval]
  norm_num

/-! ### Symmetrization -/

example : symmetrizer1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    !![1, 2; 3, 4] 1 = !![1, 2; 3, 4] := by
  simp [symmetrizer1]

example : symmetrizer1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    !![1, 2; 3, 4] 0 = 0 := by
  simp [symmetrizer1]

example : symmetrizer3 (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    !![1, 2; 3, 4] 1 = !![1, 2; 3, 4] := by
  simp [symmetrizer3]

example : symmetrizer3 (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    !![1, 2; 3, 4] 0 = 0 := by
  simp [symmetrizer3]

example : symmetrizedPair (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
    !![0, 1; 0, 0] = !![0, 1 / 2; 1 / 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetrizedPair, Function.swap, Matrix.vecHead, Matrix.vecTail]

example : symmetrizedPair (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
    !![0, 1; 0, 0] ≠ !![0, 1; 0, 0] := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [symmetrizedPair, Function.swap, Matrix.vecHead, Matrix.vecTail] at this

example : symmetrizedTriple (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1
    (fun _ _ _ => 5) 0 0 0 = 5 := by
  simp [symmetrizedTriple, tensorApply]

example : symmetrizedTriple (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    !![2] 1 (fun _ _ _ => 5) 0 0 0 ≠ 5 := by
  simp [symmetrizedTriple, tensorApply]

/-! ### Products over a path -/

example : pathRestrict ({0} : Finset (Fin 2)) ![(5 : ℕ), 7] ⟨0, by simp⟩ = 5 := rfl

example : pathRestrict ({0} : Finset (Fin 2)) ![(5 : ℕ), 7] ⟨0, by simp⟩ ≠ 7 := by
  simp [pathRestrict]

example : pathKron (univ : Finset (Fin 2)) (fun _ => !![(2 : ℝ)]) (fun _ => 0) (fun _ => 0) =
    4 := by
  simp [pathKron]
  norm_num

example : pathKron (univ : Finset (Fin 2)) (fun v => if v = 0 then !![(0 : ℝ)] else !![2])
    (fun _ => 0) (fun _ => 0) = 0 := by
  simp only [pathKron, of_apply]
  exact Finset.prod_eq_zero (i := ⟨0, by simp⟩) (Finset.mem_univ _) (by simp)

/-! ### Moments -/

/-- The observation triple `(0, 1, 0)` on one node. -/
def x₀ : ObsTriple Unit 2 := (fun _ => 0, fun _ => 1, fun _ => 0)

/-- The point mass at `x₀`. -/
noncomputable def p₀ : ObsTriple Unit 2 → ℝ := fun x => if x = x₀ then 1 else 0

private theorem pathRestrict_const (c : Fin 2) :
    pathRestrict (univ : Finset Unit) (fun _ => c) = fun _ => c := rfl

private theorem moment_p₀ (f : ObsTriple Unit 2 → ℝ) : moment p₀ f = f x₀ := by
  simp [moment, p₀]

example : moment p₀ (fun x => if x.2.1 () = 1 then 3 else 0) = 3 := by
  rw [moment_p₀]
  simp [x₀]

example : moment p₀ (fun x => if x.2.1 () = 0 then 3 else 0) = 0 := by
  rw [moment_p₀]
  simp [x₀]

example : empiricalLaw (fun _ => x₀) 4 x₀ = 1 := by
  simp [empiricalLaw]

example : empiricalLaw (fun _ => x₀) 4 (fun _ => 1, fun _ => 1, fun _ => 1) = 0 := by
  simp [empiricalLaw, x₀, Prod.ext_iff, funext_iff]

example : nodeMoment12 p₀ () 0 1 = 1 := by
  rw [nodeMoment12, of_apply, moment_p₀]
  simp [x₀]

example : nodeMoment12 p₀ () 1 1 = 0 := by
  rw [nodeMoment12, of_apply, moment_p₀]
  simp [x₀]

example : pathMoment12 p₀ univ (fun _ => 0) (fun _ => 1) = 1 := by
  rw [pathMoment12, of_apply, moment_p₀]
  simp [x₀, pathRestrict_const]

example : pathMoment12 p₀ univ (fun _ => 0) (fun _ => 0) = 0 := by
  rw [pathMoment12, of_apply, moment_p₀]
  simp [x₀, pathRestrict_const, funext_iff]

example : pathMoment13 p₀ univ (fun _ => 0) (fun _ => 0) = 1 := by
  rw [pathMoment13, of_apply, moment_p₀]
  simp [x₀, pathRestrict_const]

example : pathMoment13 p₀ univ (fun _ => 0) (fun _ => 1) = 0 := by
  rw [pathMoment13, of_apply, moment_p₀]
  simp [x₀, pathRestrict_const, funext_iff]

example : moment23 p₀ () univ 1 (fun _ => 0) = 1 := by
  rw [moment23, of_apply, moment_p₀]
  simp [x₀, pathRestrict_const]

example : moment23 p₀ () univ 0 (fun _ => 0) = 0 := by
  rw [moment23, of_apply, moment_p₀]
  simp [x₀, pathRestrict_const]

example : moment21 p₀ () univ 1 (fun _ => 0) = 1 := by
  rw [moment21, of_apply, moment_p₀]
  simp [x₀, pathRestrict_const]

example : moment21 p₀ () univ 1 (fun _ => 1) = 0 := by
  rw [moment21, of_apply, moment_p₀]
  simp [x₀, pathRestrict_const, funext_iff]

example : moment12 p₀ univ () (fun _ => 0) 1 = 1 := by
  rw [moment12, of_apply, moment_p₀]
  simp [x₀, pathRestrict_const]

example : moment12 p₀ univ () (fun _ => 0) 0 = 0 := by
  rw [moment12, of_apply, moment_p₀]
  simp [x₀, pathRestrict_const]

example : moment123 p₀ univ () (fun _ => 0) 1 (fun _ => 0) = 1 := by
  rw [moment123, moment_p₀]
  simp [x₀, pathRestrict_const]

example : moment123 p₀ univ () (fun _ => 0) 1 (fun _ => 1) = 0 := by
  rw [moment123, moment_p₀]
  simp [x₀, pathRestrict_const, funext_iff]

/-! ### Tree HMMs -/

/-- One node, one state, one observation. -/
noncomputable def M₀ : TreeHMM Unit 1 1 where
  root := ()
  parent := fun _ => none
  parent_eq_none_iff := fun _ => by simp
  depth := fun _ => 0
  depth_lt := fun _ _ h => by simp at h
  O := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)
  T := fun _ _ _ _ => 1
  W := fun _ _ _ => 1
  O_nonneg := fun _ x z => by rw [Matrix.one_apply]; split_ifs <;> norm_num
  sum_O := fun _ z => by rw [Fin.sum_univ_one, Subsingleton.elim 0 z, Matrix.one_apply_eq]
  T_nonneg := fun _ _ _ _ => zero_le_one
  sum_T := fun _ _ _ => by simp
  W_nonneg := fun _ _ _ => zero_le_one
  sum_W := fun _ _ => by simp

/-- One node, two states observed exactly, initial law `(1/3, 2/3)`; state `0` moves to either
state with probability `1/2` and state `1` moves to state `0`. -/
noncomputable def M₁ : TreeHMM Unit 2 2 where
  root := ()
  parent := fun _ => none
  parent_eq_none_iff := fun _ => by simp
  depth := fun _ => 0
  depth_lt := fun _ _ h => by simp at h
  O := fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
  T := fun _ i _ j => if i = 0 then 1 / 2 else if j = 0 then 1 else 0
  W := fun _ _ j => if j = 0 then 1 / 3 else 2 / 3
  O_nonneg := fun _ x z => by rw [Matrix.one_apply]; split_ifs <;> norm_num
  sum_O := fun _ z => by simp [Matrix.one_apply]
  T_nonneg := fun _ i _ j => by split_ifs <;> norm_num
  sum_T := by
    intro _ i _
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  W_nonneg := fun _ _ j => by split_ifs <;> norm_num
  sum_W := fun _ _ => by norm_num [Fin.sum_univ_two]

/-- Two nodes, the root `0` and its child `1`, one state and one observation. -/
noncomputable def M₂ : TreeHMM (Fin 2) 1 1 where
  root := 0
  parent := fun v => if v = 1 then some 0 else none
  parent_eq_none_iff := fun v => by fin_cases v <;> simp
  depth := fun v => v.val
  depth_lt := by
    intro v w h
    fin_cases v <;> fin_cases w <;> simp_all
  O := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)
  T := fun _ _ _ _ => 1
  W := fun _ _ _ => 1
  O_nonneg := fun _ x z => by rw [Matrix.one_apply]; split_ifs <;> norm_num
  sum_O := fun _ z => by rw [Fin.sum_univ_one, Subsingleton.elim 0 z, Matrix.one_apply_eq]
  T_nonneg := fun _ _ _ _ => zero_le_one
  sum_T := fun _ _ _ => by simp
  W_nonneg := fun _ _ _ => zero_le_one
  sum_W := fun _ _ => by simp

private theorem M₁_W (v : Unit) (o : Option (Fin 2)) (j : Fin 2) :
    M₁.W v o j = if j = 0 then 1 / 3 else 2 / 3 := rfl

private theorem M₁_T (v : Unit) (i : Fin 2) (o : Option (Fin 2)) (j : Fin 2) :
    M₁.T v i o j = if i = 0 then 1 / 2 else if j = 0 then 1 else 0 := rfl

private theorem M₁_O (v : Unit) : M₁.O v = 1 := rfl

private theorem M₁_parent (v : Unit) : M₁.parent v = none := rfl

private theorem M₂_parent : M₂.parent 1 = some 0 := rfl

private theorem M₂_parent_zero : M₂.parent 0 = none := rfl

example : ¬ ∃ M : TreeHMM Unit 1 1, M.parent () = some () := by
  rintro ⟨M, h⟩
  have := M.depth_lt () () h
  omega

/-- Functions from a one-point type into `Fin 2` are their value at the point. -/
def evalEquiv {ι : Type*} [Subsingleton ι] (i₀ : ι) : (ι → Fin 2) ≃ Fin 2 where
  toFun h := h i₀
  invFun a _ := a
  left_inv h := funext fun i => congrArg h (Subsingleton.elim i₀ i)
  right_inv _ := rfl

private theorem sum_fun_two {ι : Type*} [Subsingleton ι] [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (f : (ι → Fin 2) → ℝ) : ∑ h, f h = f (fun _ => 0) + f (fun _ => 1) := by
  rw [← (evalEquiv i₀).symm.sum_comp, Fin.sum_univ_two]
  rfl

example : M₁.initWeight (fun _ => 1) = 2 / 3 := by
  simp [TreeHMM.initWeight, M₁_W, M₁_parent]

example : M₁.initWeight (fun _ => 0) ≠ 2 / 3 := by
  simp [TreeHMM.initWeight, M₁_W, M₁_parent]
  norm_num

example : M₁.transWeight (fun _ => 0) (fun _ => 1) = 1 / 2 := by
  simp [TreeHMM.transWeight, M₁_T, M₁_parent]

example : M₁.transWeight (fun _ => 1) (fun _ => 1) = 0 := by
  simp [TreeHMM.transWeight, M₁_T, M₁_parent]

example : M₁.emitWeight (fun _ => 0) (fun _ => 0) = 1 := by
  simp [TreeHMM.emitWeight, M₁_O]

example : M₁.emitWeight (fun _ => 0) (fun _ => 1) = 0 := by
  simp [TreeHMM.emitWeight, M₁_O]

example : M₁.obsLaw (fun _ => 0, fun _ => 0, fun _ => 1) = 1 / 12 := by
  simp only [TreeHMM.obsLaw, sum_fun_two ()]
  simp [TreeHMM.initWeight, TreeHMM.transWeight, TreeHMM.emitWeight, M₁_W, M₁_T, M₁_O, M₁_parent]
  norm_num

example : M₁.obsLaw (fun _ => 1, fun _ => 1, fun _ => 0) = 0 := by
  simp only [TreeHMM.obsLaw, sum_fun_two ()]
  simp [TreeHMM.initWeight, TreeHMM.transWeight, TreeHMM.emitWeight, M₁_W, M₁_T, M₁_O, M₁_parent]

example : M₂.ancestorIter 1 1 = some 0 := by
  simp [TreeHMM.ancestorIter, M₂]

example : M₂.ancestorIter 2 1 = none := by
  simp [TreeHMM.ancestorIter, M₂]

example : (0 : Fin 2) ∈ M₂.path 1 := by
  simp only [TreeHMM.path, mem_filter, mem_univ, true_and]
  exact ⟨1, by simp [TreeHMM.ancestorIter, M₂]⟩

example : (1 : Fin 2) ∉ M₂.path 0 := by
  simp only [TreeHMM.path, mem_filter, mem_univ, true_and, not_exists]
  intro k
  cases k with
  | zero => simp [TreeHMM.ancestorIter]
  | succ k =>
    rw [TreeHMM.ancestorIter, Function.iterate_succ_apply]
    have hn : (some (0 : Fin 2)).bind M₂.parent = none := by simp [M₂]
    rw [hn]
    induction k with
    | zero => simp
    | succ k ih => rwa [Function.iterate_succ_apply]

example : M₂.pathParentState (M₂.path 1) (fun _ => 0) ⟨1, M₂.mem_path_self 1⟩ = some 0 := by
  have h0 : (0 : Fin 2) ∈ M₂.path 1 := by
    simp only [TreeHMM.path, mem_filter, mem_univ, true_and]
    exact ⟨1, by simp [TreeHMM.ancestorIter, M₂]⟩
  change (M₂.parent 1).bind (fun w => if hw : w ∈ M₂.path 1 then
    some ((fun _ => (0 : Fin 1)) (⟨w, hw⟩ : M₂.path 1)) else none) = some 0
  rw [M₂_parent]
  simp [h0]

example : M₂.pathParentState (M₂.path 0) (fun _ => 0) ⟨0, M₂.mem_path_self 0⟩ = none := by
  change (M₂.parent 0).bind (fun w => if hw : w ∈ M₂.path 0 then
    some ((fun _ => (0 : Fin 1)) (⟨w, hw⟩ : M₂.path 0)) else none) = none
  rw [M₂_parent_zero]
  rfl

private theorem prod_path_M₁ (f : M₁.path () → ℝ) :
    ∏ v, f v = f ⟨(), M₁.mem_path_self ()⟩ :=
  Fintype.prod_subsingleton _ _

example : M₁.pathInit (M₁.path ()) (fun _ => 1) = 2 / 3 := by
  simp only [TreeHMM.pathInit, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_W, M₁_parent]

example : M₁.pathInit (M₁.path ()) (fun _ => 0) = 1 / 3 := by
  simp only [TreeHMM.pathInit, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_W, M₁_parent]

example : M₁.pathTrans (M₁.path ()) (fun _ => 0) (fun _ => 1) = 1 / 2 := by
  simp only [TreeHMM.pathTrans, of_apply, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_T, M₁_parent]

example : M₁.pathTrans (M₁.path ()) (fun _ => 1) (fun _ => 1) = 0 := by
  simp only [TreeHMM.pathTrans, of_apply, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_T, M₁_parent]

example : M₁.pathEmit (M₁.path ()) (fun _ => 1) (fun _ => 1) = 1 := by
  rw [TreeHMM.pathEmit, pathKron, of_apply, prod_path_M₁]
  simp [ M₁_O]

example : M₁.pathEmit (M₁.path ()) (fun _ => 1) (fun _ => 0) = 0 := by
  rw [TreeHMM.pathEmit, pathKron, of_apply, prod_path_M₁]
  simp [ M₁_O]

private theorem pathEmit_M₁ : M₁.pathEmit (M₁.path ()) = 1 := by
  rw [TreeHMM.pathEmit, show M₁.O = fun _ => 1 from rfl, pathKron_one]

example : M₁.forwardMatrix () (fun _ => 0) (fun _ => 1) = 1 / 6 := by
  rw [TreeHMM.forwardMatrix, pathEmit_M₁, Matrix.one_mul, diagonal_mul]
  simp only [TreeHMM.pathTrans, TreeHMM.pathInit, of_apply, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_W, M₁_T, M₁_parent]
  norm_num

example : M₁.forwardMatrix () (fun _ => 1) (fun _ => 1) = 0 := by
  rw [TreeHMM.forwardMatrix, pathEmit_M₁, Matrix.one_mul, diagonal_mul]
  simp only [TreeHMM.pathTrans, TreeHMM.pathInit, of_apply, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_W, M₁_T, M₁_parent]

example : M₁.backwardMatrix () (fun _ => 0) (fun _ => 1) = 1 := by
  rw [TreeHMM.backwardMatrix, pathEmit_M₁, Matrix.one_mul, transpose_apply]
  simp only [TreeHMM.pathTrans, of_apply, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_T, M₁_parent]

example : M₁.backwardMatrix () (fun _ => 1) (fun _ => 1) = 0 := by
  rw [TreeHMM.backwardMatrix, pathEmit_M₁, Matrix.one_mul, transpose_apply]
  simp only [TreeHMM.pathTrans, of_apply, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_T, M₁_parent]

private theorem pathStateLaw_M₁ (h : M₁.path () → Fin 2) : M₁.pathStateLaw () h =
    1 / 3 * M₁.pathTrans (M₁.path ()) (fun _ => 0) h +
      2 / 3 * M₁.pathTrans (M₁.path ()) (fun _ => 1) h := by
  rw [TreeHMM.pathStateLaw, sum_fun_two ⟨(), M₁.mem_path_self ()⟩]
  simp only [TreeHMM.pathInit, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_W, M₁_parent]

example : M₁.pathStateLaw () (fun _ => 0) = 5 / 6 := by
  rw [pathStateLaw_M₁]
  simp only [TreeHMM.pathTrans, of_apply, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_T, M₁_parent]
  norm_num

example : M₁.pathStateLaw () (fun _ => 1) = 1 / 6 := by
  rw [pathStateLaw_M₁]
  simp only [TreeHMM.pathTrans, of_apply, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_T, M₁_parent]
  norm_num

private theorem nodeStateLaw_M₁ (i : Fin 2) :
    M₁.nodeStateLaw () i = M₁.pathStateLaw () (fun _ => i) := by
  rw [TreeHMM.nodeStateLaw, Finset.sum_filter, sum_fun_two ⟨(), M₁.mem_path_self ()⟩]
  fin_cases i <;> simp

example : M₁.nodeStateLaw () 0 = 5 / 6 := by
  rw [nodeStateLaw_M₁, pathStateLaw_M₁]
  simp only [TreeHMM.pathTrans, of_apply, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_T, M₁_parent]
  norm_num

example : M₁.nodeStateLaw () 1 ≠ 5 / 6 := by
  rw [nodeStateLaw_M₁, pathStateLaw_M₁]
  simp only [TreeHMM.pathTrans, of_apply, prod_path_M₁]
  simp [TreeHMM.pathParentState, M₁_T, M₁_parent]
  norm_num

example : M₁.nodeEmitPath () 1 (fun _ => 1) = 1 := by
  simp [TreeHMM.nodeEmitPath, M₁_O]

example : M₁.nodeEmitPath () 1 (fun _ => 0) = 0 := by
  simp [TreeHMM.nodeEmitPath, M₁_O]

example : M₁.initLaw () 0 = 1 / 3 := by
  simp [TreeHMM.initLaw, sum_fun_two (), TreeHMM.initWeight, M₁_W, M₁_parent]

example : M₁.initLaw () 1 ≠ 1 / 3 := by
  simp [TreeHMM.initLaw, sum_fun_two (), TreeHMM.initWeight, M₁_W, M₁_parent]
  norm_num

example : M₁.rootPairLaw () 1 0 = 1 / 6 := by
  simp [TreeHMM.rootPairLaw, sum_fun_two (), TreeHMM.initWeight, TreeHMM.transWeight, M₁_W, M₁_T,
      M₁_parent]
  norm_num

example : M₁.rootPairLaw () 1 1 = 0 := by
  simp [TreeHMM.rootPairLaw, sum_fun_two (), TreeHMM.initWeight, TreeHMM.transWeight, M₁_W, M₁_T,
      M₁_parent]

example : M₁.initPairLaw () () 0 0 = 1 / 3 := by
  simp [TreeHMM.initPairLaw, sum_fun_two (), TreeHMM.initWeight, M₁_W, M₁_parent]

example : M₁.initPairLaw () () 0 1 = 0 := by
  simp [TreeHMM.initPairLaw, sum_fun_two (), TreeHMM.initWeight, M₁_W, M₁_parent]

example : M₁.transTripleLaw () () 1 1 0 = 1 / 6 := by
  simp [TreeHMM.transTripleLaw, sum_fun_two (), TreeHMM.initWeight, TreeHMM.transWeight, M₁_W,
      M₁_T, M₁_parent]
  norm_num

example : M₁.transTripleLaw () () 1 0 0 = 0 := by
  simp [TreeHMM.transTripleLaw, sum_fun_two (), TreeHMM.initWeight, TreeHMM.transWeight, M₁_W,
      M₁_T, M₁_parent]

/-! ### Algorithms and norms -/

example : IsVecNormLE ![(3 : ℝ), 4] 5 := by
  refine ⟨by norm_num, ?_⟩
  simp [dotProduct, Fin.sum_univ_two]
  norm_num

example : ¬ IsVecNormLE ![(3 : ℝ), 4] 4 := by
  rintro ⟨-, h⟩
  simp [dotProduct, Fin.sum_univ_two] at h
  norm_num at h

example : IsOpNormLE (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 :=
  ⟨zero_le_one, fun x => by simp⟩

example : ¬ IsOpNormLE !![(2 : ℝ), 0; 0, 2] 1 := by
  rintro ⟨-, h⟩
  have := h ![1, 0]
  simp [dotProduct, mulVec, Fin.sum_univ_two] at this
  norm_num at this

example : IsTensorOpNormLE (fun (_ _ _ : Fin 1) => (1 : ℝ)) 1 := by
  refine ⟨zero_le_one, fun x y z => ?_⟩
  simp [dotProduct, Real.sqrt_mul_self_eq_abs, abs_mul]

example : ¬ IsTensorOpNormLE (fun (_ _ _ : Fin 1) => (2 : ℝ)) 1 := by
  rintro ⟨-, h⟩
  have := h ![1] ![1] ![1]
  simp [dotProduct] at this

example : IsSingularLowerBound (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 1 :=
  ⟨1, by simp, fun x => by simp⟩

example : ¬ IsSingularLowerBound (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  rintro ⟨E, -, h⟩
  have := h ![1]
  simp [dotProduct] at this
  norm_num at this

example : IsTopLeftSingular !![(2 : ℝ), 0; 0, 1] !![(1 : ℝ); 0] := by
  refine ⟨?_, fun _ => 4, ?_, fun i x hx => ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap, Matrix.vecHead, Matrix.vecTail]
    norm_num
  · have h0 : x 0 = 0 := by
      have := congrFun hx 0
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
    simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, h0, Function.swap]
    nlinarith [sq_nonneg (x 1)]

example : ¬ IsTopLeftSingular !![(2 : ℝ), 0; 0, 1] !![(0 : ℝ); 1] := by
  rintro ⟨-, s, hs, hc⟩
  have h1 : s 0 = 1 := by
    have := congrFun (congrFun hs 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap, Matrix.vecHead,
      Matrix.vecTail] at this
    linarith
  have := hc 0 ![1, 0] (by
    funext i
    fin_cases i
    simp [mulVec, dotProduct, Fin.sum_univ_two])
  simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, h1, Function.swap] at this
  norm_num at this

example : IsWhitening !![(4 : ℝ)] !![1 / 2] := by
  refine ⟨1, ![4], by simp, ?_, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp
  · ext i j
    fin_cases i
    fin_cases j
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [h4]

example : ¬ IsWhitening !![(4 : ℝ)] !![1] := by
  rintro ⟨E, d, hE, hM, hW⟩
  have hE0 : E 0 0 * E 0 0 = 1 := by
    have := congrFun (congrFun hE 0) 0
    simpa [Matrix.mul_apply] using this
  have hd : d 0 = 4 := by
    have := congrFun (congrFun hM 0) 0
    simp [Matrix.mul_apply] at this
    nlinarith [this, hE0]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have := congrFun (congrFun hW 0) 0
  simp [Matrix.mul_apply, hd, h4] at this
  nlinarith [this, hE0]

example : decompose (fun _ _ => ![1]) (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ _ => 1) 0 0 = 1 := by
  simp [decompose, tensorEval, tensorApply]

example : decompose (fun _ _ => ![0]) (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ _ => 1) 0 0 = 0 := by
  simp [decompose, tensorEval, tensorApply]

/-- The sign routine on one coordinate. -/
noncomputable def signRoutine : (Fin 1 → Fin 1 → Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ :=
  fun G _ _ => if 0 ≤ G 0 0 0 then 1 else -1

example : IsRobustDecomposer signRoutine (1 / 2) 0 := by
  intro Vm lam G E hV hlam hE hG
  refine ⟨1, fun i => ?_⟩
  fin_cases i
  have hv : Vm 0 0 * Vm 0 0 = 1 := by
    have := congrFun (congrFun hV 0) 0
    simpa [Matrix.mul_apply] using this
  have hE0 : E ≤ lam 0 / 2 := by
    have := hE 0
    simp at this
    linarith
  have hb : |G 0 0 0 - Vm 0 0 * lam 0 * Vm 0 0 * Vm 0 0| ≤ E := by
    have := hG.2 ![1] ![1] ![1]
    simpa [dotProduct, tripleProduct] using this
  have hl := hlam 0
  refine ⟨by simp, ?_⟩
  rcases mul_self_eq_one_iff.mp hv with h | h
  · have hG0 : 0 ≤ G 0 0 0 := by
      rw [h] at hb
      have := (abs_le.mp hb).1
      nlinarith
    simp [signRoutine, hG0, h, dotProduct]
  · have hG0 : ¬ 0 ≤ G 0 0 0 := by
      rw [h] at hb
      have := (abs_le.mp hb).2
      intro h0
      nlinarith
    simp [signRoutine, hG0, h, dotProduct]

example : ¬ IsRobustDecomposer (μ := Fin 1) (fun _ _ _ => 0) (1 / 2) 1 := by
  intro h
  obtain ⟨σ, hσ⟩ := h 1 (fun _ => 1) (tripleProduct (1 * diagonal fun _ => 1) 1 1) 0
    (by simp) (fun _ => one_pos) (fun _ => by norm_num)
    ⟨le_rfl, fun x y z => by simp⟩
  have := (hσ 0).2
  simp [dotProduct] at this
  norm_num at this

example : leftPinv (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  simp [leftPinv]

example : leftPinv (0 : Matrix (Fin 2) (Fin 2) ℝ) * 0 ≠ 1 := by
  simp

example : leftPinv !![(1 : ℝ); 0] = !![1, 0] := by
  have h : (!![(1 : ℝ); 0])ᵀ * !![(1 : ℝ); 0] = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [leftPinv, h, inv_one, Matrix.one_mul]
  ext i j
  fin_cases i
  fin_cases j <;> simp

example : rootInitEstimate p₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) () 0 = 1 := by
  simp [rootInitEstimate, leftPinv, moment_p₀, x₀]

example : rootInitEstimate p₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) () 1 = 0 := by
  simp [rootInitEstimate, leftPinv, moment_p₀, x₀]

example : rootPairEstimate p₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) () 1 0 = 1 := by
  simp [rootPairEstimate, leftPinv, nodeMoment12, moment_p₀, x₀, Function.swap]

example : rootPairEstimate p₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) () 0 1 = 0 := by
  simp [rootPairEstimate, leftPinv, nodeMoment12, moment_p₀, x₀, Function.swap]

example : initEstimate p₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 () () 0 0 = 1 := by
  simp [initEstimate, leftPinv, moment_p₀, x₀]

example : initEstimate p₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 () () 0 1 = 0 := by
  simp [initEstimate, leftPinv, moment_p₀, x₀]

example : transEstimate p₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 () () 1 1 0 = 1 := by
  simp [transEstimate, leftPinv, tensorApply, moment_p₀, x₀, Matrix.one_apply]

example : transEstimate p₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 () () 0 0 0 = 0 := by
  simp [transEstimate, leftPinv, tensorApply, moment_p₀, x₀, Matrix.one_apply]

private theorem moment_zero (f : ObsTriple Unit 1 → ℝ) : moment (fun _ => 0) f = 0 := by
  simp [moment]

private theorem nodeMoment12_zero (v : Unit) :
    nodeMoment12 (fun _ : ObsTriple Unit 1 => (0 : ℝ)) v = 0 := by
  ext
  simp [nodeMoment12, moment_zero]

private theorem moment12_zero (H : Finset Unit) (u : Unit) :
    moment12 (fun _ : ObsTriple Unit 1 => (0 : ℝ)) H u = 0 := by
  ext
  simp [moment12, moment_zero]

private theorem moment123_zero (H : Finset Unit) (u : Unit) :
    moment123 (fun _ : ObsTriple Unit 1 => (0 : ℝ)) H u = 0 := by
  funext a b c
  simp [moment123, moment_zero]

example : M₀.IsAlgorithmOneOutput (fun _ _ => ![1]) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => 1, fun v => ⟨by simp, fun _ => 0, ?_, fun i x hx => ?_⟩, fun u => ⟨0, ?_, ?_⟩⟩
  · simp [nodeMoment12_zero]
  · have : x = 0 := by simpa using hx
    simp [this]
  · refine ⟨1, 0, by simp, ?_, by simp⟩
    simp [symmetrizedPair, moment12_zero]
  · ext a i
    simp [decompose, tensorEval, tensorApply]

example : ¬ M₀.IsAlgorithmOneOutput (fun _ _ => ![1]) (fun _ => 0) (fun _ => 1) := by
  rintro ⟨U, -, hU⟩
  obtain ⟨W, -, hO⟩ := hU ()
  have := congrFun (congrFun hO 0) 0
  simp [decompose, tensorEval, tensorApply, symmetrizedTriple, moment123_zero,
    Matrix.mul_apply] at this

end DomainsTest.Biology.Omics.TreeHMMSpectral
