/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactness.CardinalProbe.Covers
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-!
# Tubes with a bound on the size of the neighborhood basis
-/

public noncomputable section
open Set Function Filter Topology TopologicalSpace Cardinal
open scoped Cardinal
namespace Topology.CardinalProbe

universe u v w

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem tube {κ : Cardinal.{u}} {A : Set X} (h : Initial κ A) {z : Z}
    {J : Type u} (size : #J ≤ κ) {B : J → Set Z} (basis : (𝓝 z).HasBasis (fun _ => True) B)
    {N : Set (X × Z)} (op : IsOpen N) (inc : ∀ x ∈ A, (x, z) ∈ N) :
    ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ ∃ W ∈ 𝓝 z, V ×ˢ W ⊆ N := by
  classical
  let U (i : J) := interior {x : X | ∀ t ∈ B i, (x, t) ∈ N}
  have covers : A ⊆ ⋃ i, U i := by
    intro x hx; obtain ⟨P, hP, Q, hQ, rect⟩ := mem_nhds_prod_iff.mp (op.mem_nhds (inc x hx))
    obtain ⟨i, _, hi⟩ := basis.mem_iff.mp hQ
    exact mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr (mem_of_superset hP
      (fun v hv t ht => rect (show (v, t) ∈ P ×ˢ Q from ⟨hv, hi ht⟩)))⟩
  obtain ⟨F, sub⟩ := h J size U (fun _ => isOpen_interior) covers
  refine ⟨⋃ i ∈ F, U i, isOpen_biUnion fun _ _ => isOpen_interior, sub,
    ⋂ i ∈ F, B i, (Filter.biInter_finset_mem _).mpr (fun i _ => basis.mem_of_mem trivial), ?_⟩
  rintro ⟨v, t⟩ ⟨hv, ht⟩; obtain ⟨i, hi, mem⟩ := mem_iUnion₂.mp hv
  exact interior_subset mem t (mem_iInter₂.mp ht i hi)

/-- **Closed maps with initially κ-compact fibers remain closed after bounded-character products.**
If $f$ is closed and every fiber admits finite subcovers for covers of size at most $\kappa$,
then $f\times\mathrm{id}_Z$ is closed whenever each point of $Z$ has a neighborhood basis
of size at most $\kappa$. Neither continuity nor surjectivity of $f$ is required.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, 20.18–20.19, printed p. 109, for context on closed projections with a compact factor.
The cardinal test here is derived. -/
theorem closed_product {κ : Cardinal.{u}} {f : X → Y} (closed : IsClosedMap f)
    (fiber : ∀ y, Initial κ (f ⁻¹' {y})) (hz : LocalSize κ Z) :
    IsClosedMap (Prod.map f (id : Z → Z)) := by
  apply isClosedMap_iff_kernImage.mpr; intro N op
  apply isOpen_iff_mem_nhds.mpr; rintro ⟨y, z⟩ hyz
  obtain ⟨J, size, B, hB⟩ := hz z
  have inc (x : X) (hx : x ∈ f ⁻¹' {y}) : (x, z) ∈ N := hyz (Prod.ext hx rfl)
  obtain ⟨V, oV, incl, W, nW, rect⟩ := tube (fiber y) size hB op inc
  have yV : y ∈ kernImage f V := fun _ e => incl e
  have near := (isClosedMap_iff_kernImage.mp closed oV).mem_nhds yV
  refine mem_of_superset (prod_mem_nhds near nW) ?_
  rintro ⟨b, t⟩ ⟨hv, ht⟩ ⟨a, v⟩ eq
  exact rect ⟨hv (congrArg Prod.fst eq), (show v = t from congrArg Prod.snd eq).symm ▸ ht⟩

end Topology.CardinalProbe
