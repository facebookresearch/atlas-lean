/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.FelsensteinPruning
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup

/-!
# Column likelihoods on a phylogenetic tree with branch lengths

A phylogenetic model of the substitution process (Felsenstein 1981) consists of a rooted tree with
branch lengths, a rate matrix `Q` and a root distribution `π`: along a branch of length `t` the
state changes according to the transition matrix `exp (t • Q)` of the continuous-time Markov
chain with generator `Q` (`ProbabilityTheory.ctmcTransition`). The likelihood of an alignment
column, the states observed at the leaves, is Felsenstein's site likelihood on the resulting
pruning tree.

`BranchLengthTree` is a rooted binary tree with real branch lengths, `BranchLengthTree.toTree Q`
its pruning tree (`FelsensteinPruning.Tree`) under the rate matrix `Q`, and
`BranchLengthTree.columnLik T Q π c` the likelihood of the leaf states `c`, which pruning computes
(`FelsensteinPruning.likelihood_eq_sum_prune`). The same tree serves several models, such as the
single- and di-nucleotide models of a phylogenetic SCFG
(`Cslib.Bioinformatics.RNA.PhyloSCFG`). A multifurcation can be resolved into binary nodes joined
by branches of length `0`, which carry the identity matrix
(`ProbabilityTheory.ctmcTransition_zero`), and scaling the branch lengths of a model scales its
rate matrix (`ProbabilityTheory.ctmcTransition_smul`).

## Main results

* `BranchLengthTree.columnLik_pos`: column likelihoods are positive for a rate matrix with
  positive off-diagonal rates, positive branch lengths and a positive root distribution.

## References

* J. Felsenstein, *Evolutionary trees from DNA sequences: a maximum likelihood approach*,
  J. Mol. Evol. 17 (1981), 368–376.
* J. Felsenstein, *Inferring Phylogenies*, Sinauer, 2004, chapters 13 and 16.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Phylogenetics

open Finset ProbabilityTheory FelsensteinPruning

/-- A rooted binary phylogenetic tree with leaf labels `Lf` and branch lengths: `node a l b r`
has the subtree `l` on a branch of length `a` and the subtree `r` on a branch of length `b`. The
lengths are arbitrary reals; `BranchLengthTree.LengthsPos` says that they are all positive. -/
inductive BranchLengthTree (Lf : Type*) where
  /-- A leaf with label `l`. -/
  | leaf : Lf → BranchLengthTree Lf
  /-- An internal node with its two subtrees and the lengths of the branches to them. -/
  | node : ℝ → BranchLengthTree Lf → ℝ → BranchLengthTree Lf → BranchLengthTree Lf

namespace BranchLengthTree

variable {Lf S : Type*} [Fintype S] [DecidableEq S]

/-- The pruning tree (`FelsensteinPruning.Tree`) of the continuous-time Markov model with rate
matrix `Q` on `T`: a branch of length `t` carries the transition matrix
`ctmcTransition Q t = exp (t • Q)`. -/
noncomputable def toTree (Q : Matrix S S ℝ) :
    BranchLengthTree Lf → FelsensteinPruning.Tree Lf S ℝ
  | leaf l => .leaf l
  | node a l b r => .node (ctmcTransition Q a) (toTree Q l) (ctmcTransition Q b) (toTree Q r)

/-- Every branch of the tree has positive length. -/
def LengthsPos : BranchLengthTree Lf → Prop
  | leaf _ => True
  | node a l b r => 0 < a ∧ LengthsPos l ∧ 0 < b ∧ LengthsPos r

/-- **The likelihood of an alignment column** `P(c | T, Q)`: for the states `c l ∈ S` at the
leaves `l` of the tree `T` with branch lengths, Felsenstein's site likelihood
(`FelsensteinPruning.likelihood`) of the indicator leaf data `Pi.single (c l) 1` on the pruning
tree `T.toTree Q` of the continuous-time Markov model with rate matrix `Q`, with root
distribution `π`. It is `PhyloCSF.siteLik (T.toTree Q) π c` (`columnLik_eq_siteLik` in the tests).
For a rate matrix `Q`, nonnegative branch lengths and a probability vector `π`, it is the
probability that every leaf `l` is in state `c l`. -/
noncomputable def columnLik (T : BranchLengthTree Lf) (Q : Matrix S S ℝ) (π : S → ℝ)
    (c : Lf → S) : ℝ :=
  likelihood (fun l => Pi.single (c l) 1) (T.toTree Q) π

/-- **Column likelihoods are positive** for a rate matrix `Q` with positive off-diagonal rates, a
tree whose branches all have positive length and a positive root distribution `π`. -/
theorem columnLik_pos {T : BranchLengthTree Lf} {Q : Matrix S S ℝ} {π : S → ℝ}
    (hQ : IsRateMatrix Q) (hoff : ∀ i j, i ≠ j → 0 < Q i j) (hT : T.LengthsPos)
    (hπ : ∀ s, 0 < π s) (c : Lf → S) : 0 < columnLik T Q π c := by
  have key : ∀ T : BranchLengthTree Lf, T.LengthsPos →
      (∀ s, 0 ≤ prune (fun l => Pi.single (c l) (1 : ℝ)) (T.toTree Q) s) ∧
        ∃ s, 0 < prune (fun l => Pi.single (c l) (1 : ℝ)) (T.toTree Q) s := by
    intro T
    induction T with
    | leaf l =>
      intro _
      refine ⟨fun s => ?_, c l, ?_⟩
      · simp only [toTree, prune, Pi.single_apply]
        split_ifs <;> norm_num
      · simp [toTree, prune]
    | node a l b r ihl ihr =>
      rintro ⟨ha, hl, hb, hr⟩
      obtain ⟨hl0, sl, hsl⟩ := ihl hl
      obtain ⟨hr0, sr, hsr⟩ := ihr hr
      have hpos :
          ∀ s, 0 < prune (fun l => Pi.single (c l) (1 : ℝ)) ((node a l b r).toTree Q) s := by
        intro s
        simp only [toTree, prune]
        refine mul_pos ?_ ?_
        · exact sum_pos' (fun u _ => mul_nonneg (hQ.ctmcTransition_pos hoff ha s u).le (hl0 u))
            ⟨sl, mem_univ _, mul_pos (hQ.ctmcTransition_pos hoff ha s sl) hsl⟩
        · exact sum_pos' (fun u _ => mul_nonneg (hQ.ctmcTransition_pos hoff hb s u).le (hr0 u))
            ⟨sr, mem_univ _, mul_pos (hQ.ctmcTransition_pos hoff hb s sr) hsr⟩
      exact ⟨fun s => (hpos s).le, sl, hpos sl⟩
  obtain ⟨h0, s, hs⟩ := key T hT
  rw [columnLik, likelihood_eq_sum_prune]
  exact sum_pos' (fun u _ => mul_nonneg (hπ u).le (h0 u)) ⟨s, mem_univ _, mul_pos (hπ s) hs⟩

end BranchLengthTree

end Cslib.Bioinformatics.Phylogenetics
