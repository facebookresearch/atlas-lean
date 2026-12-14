/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PermutationCompletion.Pointwise
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Tactic

/-!
# The forward metric realizes the left group uniformity
-/

public noncomputable section
open Set Function Filter Topology UniformSpace
namespace Topology.PermutationCompletion

local notation "P" => Equiv.Perm ℕ
attribute [local instance] PiNat.metricSpaceNatNat forward

lemma forward_group : IsTopologicalGroup P := forward_topology ▸ topology_pair.2
attribute [local instance] forward_group

private lemma left_bound (r p q : P) : dist (r*p) (r*q) ≤ dist p q := by
  rcases eq_or_ne p q with rfl | ne
  · simp
  · have diff : feed p ≠ feed q := fun h => ne (Equiv.ext (congrFun h))
    rw [show dist p q = (1/2 : ℝ)^PiNat.firstDiff (feed p) (feed q) from PiNat.dist_eq_of_ne diff]
    apply (forward_prefix ..).mpr; intro i hi
    exact congrArg r (PiNat.apply_eq_of_lt_firstDiff hi)

lemma left_dist (r p q : P) : dist (r*p) (r*q) = dist p q := by
  apply le_antisymm (left_bound ..); simpa using left_bound r⁻¹ (r*p) (r*q)

/-- **The forward prefix metric realizes the left group uniformity on permutations.**
Composing both permutations on the left by the same permutation preserves their first
disagreement distance. Its entourages are exactly the left group entourages for the
pointwise topology, testing whether the relative permutation fixes a sufficiently long
initial segment.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′6x, 28.Wx–Xx, printed p. 155, for the map and inverse topologies on homeomorphism groups;
§27x, 27.19x, p. 150, for invariant metrization context. The result here is derived. -/
theorem left_uniformity :
    UniformSpace.comap feed (inferInstance : UniformSpace (ℕ → ℕ)) =
      IsTopologicalGroup.leftUniformSpace P := by
  apply UniformSpace.ext; ext V
  change V ∈ uniformity P ↔ V ∈ comap (fun p : P × P => p.1⁻¹ * p.2) (𝓝 1)
  rw [Metric.uniformity_basis_dist.mem_iff,(Metric.nhds_basis_ball.comap _).mem_iff]
  apply exists_congr; intro ε; refine and_congr_right fun _ => ?_
  have eq : (fun p : P × P => p.1⁻¹*p.2) ⁻¹' Metric.ball 1 ε = {p | dist p.1 p.2 < ε} := by
    ext ⟨p,q⟩; change dist (p⁻¹*q) 1 < ε ↔ dist p q < ε
    rw [← left_dist p (p⁻¹*q) 1]; simp [dist_comm]
  rw [eq]

end Topology.PermutationCompletion
