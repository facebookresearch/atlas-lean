/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.DescriptiveSetTheory.MarkedBaireScheme
public import MathlibExt.Topology.DescriptiveSetTheory.SigmaCompactKernel
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-! # The intrinsic Polish Hurewicz dichotomy, localized at a point -/

public noncomputable section

open Set Filter Topology TopologicalSpace PiNat Function

namespace PolishKernel

private lemma empty_interior {S : Set (ℕ → ℕ)} (co : IsSigmaCompact S) : interior S = ∅ := by
  classical
  obtain ⟨K, kc, eq⟩ := co
  apply not_nonempty_iff_eq_empty.mp; rintro ⟨x, hx⟩
  obtain ⟨V, ⟨a, k, rfl⟩, _, sub⟩ :=
    (isTopologicalBasis_cylinders (fun _ ↦ ℕ)).exists_subset_of_mem_open hx isOpen_interior
  have finite (n) := ((kc n).image (continuous_apply (k + n))).finite_of_discrete
  choose b no using fun n ↦ (finite n).exists_notMem
  let z (i : ℕ) := if i < k then a i else b (i-k)
  have mem : z ∈ cylinder a k := mem_cylinder_iff.mpr fun i hi ↦ by simp [z, hi]
  obtain ⟨n, hn⟩ := mem_iUnion.mp (show z ∈ ⋃ n, K n from eq ▸ interior_subset (sub mem))
  apply no n; refine ⟨z, hn, ?_⟩; simp [z]

variable {X : Type*} [TopologicalSpace X]

/-- **Closed Baire copies avoid the open σ-compact part.**

For a closed embedding of Baire space into a topological space, every point of its image
lies in the kernel of local σ-compactness. No separability or metrizability of the target
is needed in this direction.

Source: Local obstruction derived here. P. Lücke, L. Motto Ros and P. Schlicht,
[*The Hurewicz dichotomy for generalized Baire spaces*](https://arxiv.org/abs/1506.03364v2),
abstract only, for the classical Polish dichotomy. -/
theorem closed_range {f : (ℕ → ℕ) → X} (e : IsClosedEmbedding f) : range f ⊆ kernel X := by
  rintro _ ⟨a, rfl⟩ U ou ha ⟨K, kc, eq⟩
  have co : IsSigmaCompact (f ⁻¹' U) := by
    rw [← eq, preimage_iUnion]; exact isSigmaCompact_iUnion_of_isCompact _ fun n ↦
      e.isProperMap.isCompact_preimage (kc n)
  have no := empty_interior co; rw [(ou.preimage e.continuous).interior_eq] at no
  exact (no ▸ (show a ∈ f ⁻¹' U from ha) : a ∈ (∅ : Set (ℕ → ℕ))).elim

/-- **Every neighborhood of a kernel point contains a closed Baire copy through it.**

In a Polish space, a point belongs to the kernel of local σ-compactness if and only if
every open neighborhood of that point contains the range of a closed embedding of Baire
space sending the all-zero sequence to the specified point. The range is closed in the
whole Polish space, not merely in the neighborhood.

Source: Marked localization derived here. P. Lücke, L. Motto Ros and P. Schlicht,
[*The Hurewicz dichotomy for generalized Baire spaces*](https://arxiv.org/abs/1506.03364v2),
abstract only, for the classical unmarked dichotomy. -/
theorem marked [PolishSpace X] (x : X) : x ∈ kernel X ↔
    ∀ U : Set X, IsOpen U → x ∈ U → ∃ f : (ℕ → ℕ) → X,
      IsClosedEmbedding f ∧ f (fun _ ↦ 0) = x ∧ range f ⊆ U := by
  constructor
  · intro hx U ou xu
    have c := (exterior X).1.isClosedEmbedding_subtypeVal
    let : PolishSpace (kernel X) := c.polishSpace
    let := upgradeIsCompletelyMetrizable (kernel X)
    obtain ⟨f, e, eq, sub⟩ := marked_scheme (nowhere X).2 (⟨x, hx⟩ : kernel X)
      (ou.preimage continuous_subtype_val) xu
    exact ⟨Subtype.val ∘ f, c.comp e, congrArg Subtype.val eq,
      fun _ ⟨a, h⟩ ↦ h ▸ sub (mem_range_self a)⟩
  · intro h; obtain ⟨f, e, m, _⟩ := h univ isOpen_univ (mem_univ x); exact closed_range e ⟨_, m⟩

/-- **The Hurewicz dichotomy for a Polish space.**

A Polish space is σ-compact exactly when it has no closed subspace homeomorphic to Baire
space. Equivalently, σ-compactness is precisely emptiness of its kernel of points with
no open σ-compact neighborhood.

Source: Classical Polish-space case of the dichotomy attributed to Hurewicz, Kechris and
Saint-Raymond in the abstract of P. Lücke, L. Motto Ros and P. Schlicht,
[*The Hurewicz dichotomy for generalized Baire spaces*](https://arxiv.org/abs/1506.03364v2),
abstract only. The kernel readout is derived here. -/
theorem dichotomy (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    (IsSigmaCompact (univ : Set X) ↔ ¬ ∃ f : (ℕ → ℕ) → X, IsClosedEmbedding f) ∧
    (IsSigmaCompact (univ : Set X) ↔ kernel X = ∅) := by
  have ke : IsSigmaCompact (univ : Set X) ↔ kernel X = ∅ := by
    constructor
    · intro c; exact not_nonempty_iff_eq_empty.mp (fun ⟨x, h⟩ ↦ h univ isOpen_univ (mem_univ _) c)
    · intro eq; simpa [eq] using (exterior X).2.1
  refine ⟨ke.trans ⟨?_, ?_⟩, ke⟩
  · rintro eq ⟨f, e⟩
    exact (eq ▸ closed_range e (mem_range_self (f := f) (fun _ ↦ 0)) : _ ∈ (∅ : Set X)).elim
  · intro no; apply not_nonempty_iff_eq_empty.mp; rintro ⟨x, hx⟩
    obtain ⟨f, e, _, _⟩ := (marked x).mp hx univ isOpen_univ trivial; exact no ⟨f, e⟩

end PolishKernel
