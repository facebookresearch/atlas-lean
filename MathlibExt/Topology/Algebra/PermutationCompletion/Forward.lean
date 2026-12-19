/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PermutationCompletion.Images
public import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Tactic

/-!
# The completed forward metric, with its marking
-/

public noncomputable section
open Set Function Filter Topology UniformSpace
namespace Topology.PermutationCompletion

local notation "P" => Equiv.Perm ℕ
local notation "B" => ℕ → ℕ
local notation "J" => {f : ℕ → ℕ // Injective f}
attribute [local instance] PiNat.metricSpaceNatNat forward

abbrev mark (p : P) : J := ⟨feed p,p.injective⟩

lemma dense_mark : DenseRange mark := by
  rw [DenseRange, Subtype.dense_iff (s := {f : B | Injective f}), ← range_comp]
  change {f : B | Injective f} ⊆ closure (range (fun p : P => ⇑p))
  rw [closure_permutations]

lemma mark_isometry : Isometry mark := Isometry.of_dist_eq fun _ _ => rfl

@[expose]
def injectivePackage : AbstractCompletion P where
  space := J
  coe := mark
  uniformStruct := inferInstance
  complete := (closed_injections (A := ℕ)).isComplete.completeSpace_coe
  separation := inferInstance
  isUniformInducing := mark_isometry.isUniformInducing
  dense := dense_mark

/-- **The completion of the forward permutation metric consists exactly of injective self-maps.**
For permutations of the naturals with their forward first-disagreement metric, the canonical
completion is isometric to the injections $\mathbb N\to\mathbb N$ with that same metric.
An original permutation is carried to its actual function. Surjectivity need not survive in
the completion; injectivity always does.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′6x, 28.Wx–Xx, printed p. 155, for the map and inverse topologies on homeomorphism groups;
§27x, 27.19x, p. 150, for invariant metrization context. The result here is derived. -/
def forward_chart : Completion P ≃ᵢ J := by
  let e : Completion P ≃ᵤ J := Completion.cPkg.compareEquiv injectivePackage
  have read (p : P) : e (p : Completion P) = mark p := Completion.cPkg.compare_coe _ p
  refine { e.toEquiv with isometry_toFun := Isometry.of_dist_eq ?_ }
  intro x y; apply Completion.induction_on₂ (p := fun x y => dist (e x) (e y) = dist x y) x y
  · exact isClosed_eq ((e.continuous.comp continuous_fst).dist (e.continuous.comp continuous_snd))
      (continuous_fst.dist continuous_snd)
  · intro p q
    rw [read, read, Completion.dist_eq]; rfl

lemma chart_read (p : P) : forward_chart (p : Completion P) = mark p :=
  Completion.cPkg.compare_coe injectivePackage p

lemma inverse_read (p : P) : forward_chart.symm (mark p) = (p : Completion P) :=
  forward_chart.injective (by rw [forward_chart.apply_symm_apply,chart_read])

end Topology.PermutationCompletion
