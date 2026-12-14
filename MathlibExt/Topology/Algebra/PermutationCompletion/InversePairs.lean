/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PermutationCompletion.Pointwise
public import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Tactic

/-!
# Closed inverse pairs for the complete permutation metric
-/

public noncomputable section
open Set Function Filter Topology UniformSpace
namespace Topology.PermutationCompletion

local notation "P" => Equiv.Perm ℕ
local notation "B" => ℕ → ℕ
attribute [local instance] PiNat.metricSpaceNatNat bilateral

lemma range_record : range record = {v : B × B | LeftInverse v.2 v.1 ∧ RightInverse v.2 v.1} := by
  ext v; constructor
  · rintro ⟨p,rfl⟩; exact ⟨p.left_inv,p.right_inv⟩
  · rintro ⟨l,r⟩; exact ⟨⟨v.1,v.2,l,r⟩,rfl⟩

private lemma eval_after (i : ℕ) : Continuous (fun v : B × B => v.2 (v.1 i)) :=
  evaluate_varying.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))

lemma inverse_pairs_closed : IsClosed (range record) := by
  rw [range_record]
  have e : {v : B × B | LeftInverse v.2 v.1 ∧ RightInverse v.2 v.1} =
      ⋂ i : ℕ, {v | v.2 (v.1 i) = i} ∩ {v | v.1 (v.2 i) = i} := by
    ext v; simp [LeftInverse,RightInverse,forall_and]
  rw [e]; apply isClosed_iInter; intro i
  exact (isClosed_eq (eval_after i) continuous_const).inter
    (isClosed_eq ((eval_after i).comp continuous_swap) continuous_const)

/-- **Agreement of permutations and their inverses gives a complete metric.**
Take the maximum of the forward first-disagreement distance of two permutations of the
naturals and the corresponding distance of their inverses. This metric is complete. The
paired observation map is an isometry onto the closed set of mutually inverse pairs in the
product of two copies of Baire space.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′6x, 28.Wx–Xx, printed p. 155, for the map and inverse topologies on homeomorphism groups;
§27x, 27.19x, p. 150, for invariant metrization context. The result here is derived. -/
theorem bilateral_complete : CompleteSpace P ∧ Isometry record ∧ IsClosed (range record) := by
  have iso : Isometry record := Isometry.of_dist_eq fun _ _ => rfl
  exact ⟨iso.isUniformInducing.completeSpace inverse_pairs_closed.isComplete,
    iso,inverse_pairs_closed⟩

lemma bilateral_dist (p q : P) : dist p q = max (dist (feed p) (feed q))
    (dist (feed p.symm) (feed q.symm)) := rfl

end Topology.PermutationCompletion
