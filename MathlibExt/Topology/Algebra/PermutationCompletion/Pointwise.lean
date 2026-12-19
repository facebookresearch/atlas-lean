/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Permutation.PointwiseTopology
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# Forward and inverse observations of a permutation
-/

public noncomputable section
open Set Function Filter Topology UniformSpace
namespace Topology.PermutationCompletion

local notation "P" => Equiv.Perm ℕ
local notation "B" => ℕ → ℕ
attribute [local instance] PiNat.metricSpaceNatNat

abbrev feed (p : P) : B := p
abbrev record (p : P) : B × B := (feed p, feed p.symm)

abbrev forward : MetricSpace P := MetricSpace.induced feed Equiv.coe_fn_injective inferInstance

abbrev bilateral : MetricSpace P := MetricSpace.induced record
  (fun _ _ e => Equiv.ext (congrFun (congrArg Prod.fst e))) inferInstance

local notation "topOf" m:arg => @UniformSpace.toTopologicalSpace _
  (@PseudoMetricSpace.toUniformSpace _ (@MetricSpace.toPseudoMetricSpace _ m))

lemma forward_topology : topOf forward = Equiv.Perm.pointwiseTopology := by
  change TopologicalSpace.induced feed (Pi.topologicalSpace) = _
  unfold Equiv.Perm.pointwiseTopology; congr 1

section
attribute [local instance] forward

lemma forward_isometry : Isometry feed := Isometry.of_dist_eq fun _ _ => rfl
lemma eval_cont (i : ℕ) : Continuous (fun p : P => p i) :=
  (continuous_apply i).comp forward_isometry.continuous

lemma inverse_cont : Continuous (fun p : P => p.symm) := by
  apply forward_isometry.isEmbedding.isInducing.continuous_iff.mpr; apply continuous_pi; intro i
  apply continuous_iff_continuousAt.mpr; intro p
  apply (continuousAt_const (y := p.symm i)).congr_of_eventuallyEq
  have fixed := (eval_cont (p.symm i)).continuousAt.preimage_mem_nhds (t := {i})
    ((isOpen_discrete _).mem_nhds (p.apply_symm_apply i))
  filter_upwards [fixed] with q h; apply q.injective
  change q (q.symm i) = q (p.symm i); rw [q.apply_symm_apply]; exact h.symm

lemma evaluate_varying : Continuous (fun v : B × ℕ => v.1 v.2) :=
  continuous_prod_of_discrete_right.mpr fun i => continuous_apply i

lemma mul_cont : Continuous (fun q : P × P => q.1 * q.2) := by
  apply forward_isometry.isEmbedding.isInducing.continuous_iff.mpr; apply continuous_pi; intro i
  exact evaluate_varying.comp ((forward_isometry.continuous.comp continuous_fst).prodMk
    ((eval_cont i).comp continuous_snd))

lemma record_cont : Continuous record := forward_isometry.continuous.prodMk
  (forward_isometry.continuous.comp inverse_cont)

/-- **The two-sided permutation metric induces the ordinary pointwise topology.**
On the permutations of the naturals, reading a permutation alone or reading it together with
its inverse gives the same topology. In particular group multiplication and inversion are
continuous for the pointwise topology. Agreement on inverse values is not an additional
topological convergence requirement when the limit is already a permutation.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′6x, 28.Wx–Xx, printed p. 155, for the map and inverse topologies on homeomorphism groups;
§27x, 27.19x, p. 150, for invariant metrization context. The result here is derived. -/
theorem topology_pair : topOf bilateral = Equiv.Perm.pointwiseTopology ∧
    @IsTopologicalGroup P Equiv.Perm.pointwiseTopology _ := by
  rw [← forward_topology]
  refine ⟨?_,{ continuous_mul := mul_cont, continuous_inv := inverse_cont }⟩
  apply le_antisymm
  · let := bilateral
    have recIso : Isometry record := Isometry.of_dist_eq fun _ _ => rfl
    exact (continuous_fst.comp recIso.continuous).le_induced
  · exact record_cont.le_induced

lemma forward_prefix (p q : P) (k : ℕ) : dist p q ≤ (1/2:ℝ)^k ↔ ∀ i < k, p i = q i :=
  (PiNat.mem_cylinder_iff_dist_le (x := feed q) (y := feed p)).symm.trans PiNat.mem_cylinder_iff

end

end Topology.PermutationCompletion
