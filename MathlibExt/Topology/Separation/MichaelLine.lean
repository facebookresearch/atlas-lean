/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Separation.MichaelDiagonal
public import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic

/-! # The nonnormal product of the Michael line and the usual irrationals -/

public noncomputable section

open Set Filter Function Topology TopologicalSpace

namespace MichaelModification

local notation "P" => Set.ofPred Irrational
local notation "M" => WithTopology ℝ (topology P)

private lemma not_layers : ¬ ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧ ⋃ n, F n = P := by
  rintro ⟨F, cl, eq⟩
  have inP (n : ℕ) : F n ⊆ P := eq ▸ subset_iUnion F n
  have avoid (n : ℕ) : ∀ᶠ x in residual ℝ, x ∉ F n := by
    apply residual_of_dense_open (cl n).isOpen_compl
    apply Rat.denseRange_cast.mono; rintro _ ⟨q, rfl⟩ hq
    exact (inP n hq) ⟨q, rfl⟩
  have many : {x : ℝ | Irrational x ∧ ∀ n, x ∉ F n} ∈ residual ℝ :=
    eventually_residual_irrational.and (eventually_countable_forall.mpr avoid)
  obtain ⟨x, irr, miss⟩ := (dense_of_mem_residual many).nonempty
  exact (not_exists.mpr miss) (mem_iUnion.mp (eq.symm ▸ (show x ∈ P from irr) : x ∈ ⋃ n, F n))

/-- **The Michael line times the ordinary irrationals is not normal.**

Isolate the irrational labels in the real line, and keep the ordinary Euclidean subspace
topology on the irrational second factor. Both factors are normal, and the Michael line is
hereditarily normal but not metrizable. In their product the closed irrational diagonal
and the closed wall of pairs with rational first coordinate have no disjoint open
neighborhoods. In particular the product is not normal.

Source: Classical nonnormal-product example of E. Michael, *The product of a normal space
and a metric space need not be normal*. The marked obstruction here follows from the
envelope criterion. For the modification and the metrizability test, A. W. Miller,
[*On squares of spaces and $F_\sigma$-sets*](https://arxiv.org/pdf/math/0404421v1), p. 3,
Proposition 3 and the definition preceding it. -/
theorem irrational_product : CompletelyNormalSpace M ∧ NormalSpace M ∧ NormalSpace P ∧
    ¬ MetrizableSpace M ∧ ¬ NormalSpace (M × P) ∧
    ¬ SeparatedNhds {p : M × P | p.1.ofTopology = p.2.val}
      {p : M × P | ¬ Irrational p.1.ofTopology} := by
  have c := hereditarily_normal P
  have h := full_probe P
  exact ⟨c, c.toNormalSpace, inferInstance, not_layers ∘ h.2.2.mpr,
    fun n ↦ not_layers (h.2.1.mp (h.1.mp n)), not_layers ∘ h.2.1.mp⟩

end MichaelModification
