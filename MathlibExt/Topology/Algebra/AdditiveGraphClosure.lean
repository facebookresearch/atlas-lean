/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Graph
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Fibers in the graph closure of a real-parameter additive map

An additive map need not be real-linear. Its graph is stable under rational scaling, so
its closure is a real subspace. This subspace contains the line through the origin and
$(1,f(1))$. Subtracting that line describes every fiber using one closed subspace of the
target.
-/

public section

open Set Topology

namespace AddMonoidHom

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- **Closed space of vertical defects of an additive map from the real line.**
For an additive map $f:\mathbb R\to E$ into a real topological vector space, take the
closed real linear span of all vectors $f(t)-t f(1)$. This is the defect space of $f$.

Source: proved here. -/
def graphDefectSpace (f : ℝ →+ E) : Submodule ℝ E :=
  (Submodule.span ℝ (Set.range (fun t : ℝ ↦ f t - t • f 1))).topologicalClosure

private lemma defect_mem (f : ℝ →+ E) (t : ℝ) : f t - t • f 1 ∈ f.graphDefectSpace :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self t))

private def closedGraphSpace (f : ℝ →+ E) : Submodule ℝ (ℝ × E) where
  carrier := closure (f.graph : Set (ℝ × E))
  zero_mem' := f.graph.topologicalClosure.zero_mem
  add_mem' := f.graph.topologicalClosure.add_mem
  smul_mem' r p hp := by
    have hc : IsClosed (closure (f.graph : Set (ℝ × E))) := isClosed_closure
    apply closure_minimal (t := (fun z : ℝ × E ↦ r • z) ⁻¹' closure (f.graph : Set (ℝ × E)))
      (fun z hz ↦ ?_) (hc.preimage (continuous_const_smul r)) hp
    apply (Rat.denseRange_cast (𝕜 := ℝ)).induction_on (p := fun a : ℝ ↦ a • z ∈ closure
      (f.graph : Set (ℝ × E))) r (hc.preimage (continuous_id.smul continuous_const))
    intro q; apply subset_closure
    change f ((q : ℝ) • z.1) = (q : ℝ) • z.2
    rw [map_ratCast_smul f ℝ ℝ q, show f z.1 = z.2 from hz]

/-- **Every fiber of an additive graph closure is a translate of the defect space.**
Let $f:\mathbb R\to E$ be additive, where $E$ is a real topological vector space. A pair
$(x,y)$ belongs to the closure of its graph exactly when $y-x f(1)$ belongs to the closed
real span of the defects $f(t)-t f(1)$.

Source: proved here. -/
theorem closure_graph_eq_defect_fibers (f : ℝ →+ E) :
    closure (f.graph : Set (ℝ × E)) = {p | p.2 - p.1 • f 1 ∈ f.graphDefectSpace} := by
  let G := closedGraphSpace f
  have hc : IsClosed (f.graphDefectSpace : Set E) := Submodule.isClosed_topologicalClosure _
  have raw (t : ℝ) : (t, f t) ∈ G := subset_closure (show (t, f t) ∈ f.graph from rfl)
  have line (t : ℝ) : (t, t • f 1) ∈ G := by simpa using G.smul_mem t (raw 1)
  have vert : f.graphDefectSpace ≤ G.comap (LinearMap.inr ℝ ℝ E) := by
    apply Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    · exact isClosed_closure.preimage (continuous_const.prodMk continuous_id)
    · rintro _ ⟨t, rfl⟩
      change (0, f t - t • f 1) ∈ G
      simpa only [Prod.mk_sub_mk, sub_self] using G.sub_mem (raw t) (line t)
  apply le_antisymm
  · apply closure_minimal _ (hc.preimage
      (continuous_snd.sub (continuous_fst.smul continuous_const)))
    intro p hp
    change p.2 - p.1 • f 1 ∈ f.graphDefectSpace
    rw [← (show f p.1 = p.2 from hp)]; exact defect_mem f p.1
  · rintro ⟨x,y⟩ hy
    have hv : (0, y - x • f 1) ∈ G := vert hy
    change (x, y) ∈ G
    simpa only [Prod.mk_add_mk, zero_add, sub_add_cancel] using G.add_mem hv (line x)

/-- **Continuous linear observations of an additive map.**
Let $f:\mathbb R\to E$ be additive on the real line with values in a real topological
vector space $E$. Let $L:E\to F$ be continuous and real-linear, where $F$ is a Hausdorff
real vector space with continuous scalar multiplication. Then $L\circ f$ is continuous
precisely when $L$ vanishes on the closed real span of all $f(t)-t f(1)$.

Source: proved here. -/
theorem continuous_comp_iff_graphDefectSpace_le_ker {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] [T2Space F]
    (f : ℝ →+ E) (L : E →L[ℝ] F) : Continuous (L ∘ f) ↔ f.graphDefectSpace ≤ L.ker := by
  have eqv : (∀ t : ℝ, L (f t) = t • L (f 1)) ↔ f.graphDefectSpace ≤ L.ker := by
    constructor
    · intro h
      apply Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
      rintro _ ⟨t, rfl⟩; change L (f t - t • f 1) = 0; simp [h t]
    · intro h t
      have hz := h (defect_mem f t)
      change L (f t - t • f 1) = 0 at hz
      simpa only [map_sub, map_smul, sub_eq_zero] using hz
  rw [← eqv]
  constructor
  · intro h t
    have H := map_real_smul (L.toLinearMap.toAddMonoidHom.comp f) h t (1 : ℝ)
    simpa using H
  · intro h
    have he : L ∘ f = fun t : ℝ ↦ t • L (f 1) := funext h
    rw [he]; exact continuous_id.smul continuous_const

/-- **An additive real function has dense graph exactly when it is discontinuous.**
For an additive function $f:\mathbb R\to\mathbb R$, its graph is dense in the plane if and
only if $f$ is not continuous.

Source: proved here. -/
theorem dense_graph_iff_not_continuous_real (f : ℝ →+ ℝ) :
    Dense (f.graph : Set (ℝ × ℝ)) ↔ ¬ Continuous f := by
  constructor
  · intro hd hf
    have h := hd (0, 1)
    rw [closure_graph_eq_defect_fibers] at h
    have hker := (continuous_comp_iff_graphDefectSpace_le_ker f (ContinuousLinearMap.id ℝ ℝ)).mp hf
    have H := hker h
    change (1 : ℝ) - (0 : ℝ) • f 1 = 0 at H
    simp at H
  · intro hn
    have hnot : ¬ ∀ t : ℝ, f t = t • f 1 := by
      intro h; apply hn
      rw [show (f : ℝ → ℝ) = fun t : ℝ ↦ t • f 1 from funext h]
      exact continuous_id.smul continuous_const
    obtain ⟨t, ht⟩ := not_forall.mp hnot
    have hne := sub_ne_zero.mpr ht
    intro p; rw [closure_graph_eq_defect_fibers]
    change p.2 - p.1 • f 1 ∈ f.graphDefectSpace
    have H := f.graphDefectSpace.smul_mem ((p.2 - p.1 • f 1) / (f t - t • f 1)) (defect_mem f t)
    rwa [smul_eq_mul, div_mul_cancel₀ _ hne] at H

end AddMonoidHom
