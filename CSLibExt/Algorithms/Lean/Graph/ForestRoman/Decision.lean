/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ForestRoman
public import CSLibExt.Complexity.NPComplete.RomanDominationDefs

/-!
# The original Roman domination decision threshold on forests

Use the actual simple graph of the edge-list instance. No root, tree decomposition,
spanning tree or change of vertex labels is part of the input. A cyclic graph may have
a Roman labeling; rejection there means *not a forest*, not infeasibility for the
general decision problem.
-/

public section
namespace Cslib.Algorithms.Lean.ForestRoman.Decision
open MetaMathlibExt.Complexity.NPComplete.RomanDomination
open Finset

private instance graphDec (i : RomanDominationInstance) : DecidableRel (Graph i).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u.val,v.val) ∈ i.2.1 ∨ (v.val,u.val) ∈ i.2.1)))

/-- **Compute the Roman domination number of an edge-list forest.** The label function
is indexed by `Fin n` of the original instance. The sum is independent of the supplied
decision bound. A cycle gives `none`, including when the general instance has a labeling
within its bound. Syntactic `WellFormed` remains a separate input convention.

Source: ordinary Roman domination, due to E. J. Cockayne, P. A. Dreyer Jr., S. M. Hedetniemi and
S. T. Hedetniemi, *Roman domination in graphs*, Discrete Mathematics 278 (2004), 11–22 (not
read; unverified); its all-vertices form is in J. D. Alvarado, S. Dantas and D. Rautenbach,
*Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015), [§1,
p. 1](https://arxiv.org/pdf/1507.04902v1#page=1), instantiated at the edge-list decision model. -/
def encoded (i : RomanDominationInstance) := minimumRoman (Graph i)

private theorem roman_iff (i : RomanDominationInstance) (f : Fin i.1 → ℕ) :
    (Graph i).IsRomanOn Set.univ f ↔ (∀ v, f v ≤ 2) ∧
      ∀ v, f v = 0 → ∃ u, (Graph i).Adj u v ∧ f u = 2 := by
  simp [SimpleGraph.IsRomanOn,SimpleGraph.adj_comm]

/-- **Exact acceptance and attaining labels in the existing representation.** Acceptance
means the underlying graph is acyclic, whether connected or not. Each returned zero has
a genuine original neighbor labeled two, and the sum of labels is exactly the returned
value. In particular a zero bound is handled without a positivity proviso.

Source: the classical Roman rule, due to E. J. Cockayne, P. A. Dreyer Jr., S. M. Hedetniemi and
S. T. Hedetniemi, *Roman domination in graphs*, Discrete Mathematics 278 (2004), 11–22 (not
read; unverified), as stated by J. D. Alvarado, S. Dantas and D. Rautenbach, *Strong Equality of
Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015),
[§1](https://arxiv.org/pdf/1507.04902v1#page=1), with the original labels and encoding. -/
theorem encoded_spec (i : RomanDominationInstance) :
    ((encoded i).isSome ↔ (Graph i).IsAcyclic) ∧ ∀ k f, encoded i = some (k,f) →
      (∀ v, f v ≤ 2) ∧ (∀ v, f v = 0 → ∃ u, (Graph i).Adj u v ∧ f u = 2) ∧
      (∑ v, f v) = k ∧ ∀ g : Fin i.1 → ℕ, (∀ v, g v ≤ 2) →
        (∀ v, g v = 0 → ∃ u, (Graph i).Adj u v ∧ g u = 2) → k ≤ ∑ v, g v := by
  obtain ⟨accept,spec⟩ := solve_spec (Graph i) univ (fun _ t => t)
  refine ⟨accept,?_⟩; intro k f ret; obtain ⟨ok,att,least⟩ := spec k f ret
  obtain ⟨bounded,guard⟩ := (roman_iff i f).mp (by simpa using ok)
  refine ⟨bounded,guard,att,?_⟩; intro g b d
  exact least.2 ⟨g,by simpa using (roman_iff i g).mpr ⟨b,d⟩,rfl⟩

/-- **Sharp threshold for `RomanDominationFeasible`.** A returned number no larger than
the input threshold exists exactly when the underlying graph is a forest and the original
decision predicate holds. Restricting to acyclic inputs removes just the first conjunct.

Source: threshold bridge proved here for the Roman domination number of E. J. Cockayne, P. A.
Dreyer Jr., S. M. Hedetniemi and S. T. Hedetniemi, *Roman domination in graphs*, Discrete
Mathematics 278 (2004), 11–22 (not read; unverified), as stated by J. D. Alvarado, S. Dantas and
D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1
(2015), [§1, p. 1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem threshold_iff (i : RomanDominationInstance) :
    (∃ k f, encoded i = some (k,f) ∧ k ≤ i.2.2) ↔
      (Graph i).IsAcyclic ∧ RomanDominationFeasible i := by
  obtain ⟨accept,spec⟩ := encoded_spec i; constructor
  · rintro ⟨k,f,ret,le⟩; obtain ⟨bd,guard,sum,_⟩ := spec k f ret
    exact ⟨accept.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩),f,bd,guard,sum.trans_le le⟩
  · rintro ⟨forest,g,bd,guard,le⟩
    obtain ⟨⟨k,f⟩,ret⟩ := Option.isSome_iff_exists.mp (accept.mpr forest)
    exact ⟨k,f,ret,((spec k f ret).2.2.2 g bd guard).trans le⟩

end Cslib.Algorithms.Lean.ForestRoman.Decision
