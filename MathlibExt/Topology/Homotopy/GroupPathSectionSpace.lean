/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.GroupPathFiberChart
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic

/-! # Compact-open coordinates for all sections -/
noncomputable section
open CategoryTheory TopCat ContinuousMap Topology Set Filter Function
open scoped Uniformity SetRel
universe u

namespace PathFiberSection

private lemma uniform_graph {A Z : Type*} [TopologicalSpace A] [UniformSpace Z] :
    Continuous (fun f : C(A, Z) ↦ (ContinuousMap.id A).prodMk f) := by
  apply continuous_iff_continuousAt.mpr; intro f; apply tendsto_nhds_compactOpen.mpr
  intro K hK U hU incl
  let thick (T : Set A) := ∃ V ∈ 𝓤 Z, ∀ x ∈ T, ∀ y, (f x, y) ∈ V → (x, y) ∈ U
  -- A single entourage suffices over each compact piece of the graph.
  have tube : thick K := by
    apply hK.induction_on (p := thick)
    · exact ⟨univ, univ_mem, by simp⟩
    · rintro T S h ⟨V, hV, hS⟩; exact ⟨V, hV, fun x hx ↦ hS x (h hx)⟩
    · rintro T S ⟨V, hV, vt⟩ ⟨D, hD, ds⟩; refine ⟨V ∩ D, inter_mem hV hD, ?_⟩
      rintro x (hx | hx) y hy
      · exact vt x hx y hy.1
      · exact ds x hx y hy.2
    · intro a ha
      obtain ⟨O, N, hO, hN, ao, fn, box⟩ := isOpen_prod_iff.mp hU a (f a) (incl ha)
      obtain ⟨V, hV, small⟩ :=
        comp_mem_uniformity_sets (mem_nhds_uniformity_iff_right.mp (hN.mem_nhds fn))
      let T := O ∩ f ⁻¹' {z | (f a, z) ∈ V}
      have nh : T ∈ 𝓝 a :=
        inter_mem (hO.mem_nhds ao) (f.continuous.continuousAt (mem_nhds_left (f a) hV))
      refine ⟨T, mem_nhdsWithin_of_mem_nhds nh, V, hV, ?_⟩
      intro x hx y hy; exact box ⟨hx.1, small (show (f a, y) ∈ V ○ V from ⟨f x, hx.2, hy⟩) rfl⟩
  obtain ⟨V, hV, good⟩ := tube
  have conv := tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp (tendsto_id (α := C(A, Z))
    (x := 𝓝 f)) K hK V hV
  exact conv.mono (fun g near x hx ↦ good x hx _ (near x hx))
variable {X G : TopCat.{u}} [Group G] [IsTopologicalGroup G] (f : X ⟶ G)
local notation "F" => homotopyFiber f 1
local notation "π" => homotopyFiberToTotal f 1
local notation "Sections " A:arg h:arg =>
  {v : C(A, homotopyFiber h 1) // Function.RightInverse v (homotopyFiberToTotal h 1)}
local notation "Ω" => Path (1 : G) 1
variable (s : Sections X f)

private def readLoop : C(F, Ω) := ContinuousMap.snd.comp (ContinuousMap.ofClass (chart f s))

private def fromGraph (l : C(X, Ω)) :=
  (ContinuousMap.ofClass (chart f s).symm).comp ((ContinuousMap.id X).prodMk l)

/-- **Compact-open coordinates for the space of all sections.**
Choosing one strict section identifies the entire compact-open space of strict sections
with the compact-open space of continuous maps from the source to the based loop space.
The source need not be locally compact or Hausdorff.

Source: Derived here for topological-group-valued maps in the actual path-space model.
See A. Hatcher, *Algebraic Topology*, author's online edition, §4.3, pp. 407, 412 and
Exercise 22 on p. 420 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public def sectionChart : (Sections X f) ≃ₜ C(X, Ω) where
  toFun r := (readLoop f s).comp r.val
  invFun l := ⟨fromGraph f s l, fun x ↦ chart_symm_base f s x (l x)⟩
  left_inv r := by
    apply Subtype.ext; ext x; apply (chart f s).injective
    change chart f s ((chart f s).symm (x, (chart f s (r.val x)).2)) = chart f s (r.val x)
    rw [(chart f s).apply_symm_apply]; exact Prod.ext ((chart_base f s _).trans (r.2 x)).symm rfl
  right_inv l := by
    ext x t; exact congrArg (fun z : X × Ω ↦ z.2 t) ((chart f s).apply_symm_apply (x, l x))
  continuous_toFun := (continuous_postcomp _).comp continuous_subtype_val
  continuous_invFun := by
    let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
    let _ : UniformSpace Ω := UniformSpace.comap Path.toContinuousMap inferInstance
    apply Continuous.subtype_mk
    exact (continuous_postcomp (ContinuousMap.ofClass (chart f s).symm)).comp uniform_graph

public theorem sectionChart_apply (r : Sections X f) (x : X) (t) : sectionChart f s r x t =
    (trace f (s.val x) t)⁻¹ * trace f (r.val x) t := by
  change (chart f s (r.val x)).2 t = _; rw [chart_loop, r.2]

public theorem sectionChart_symm (l : C(X, Ω)) (x : X) (t) :
    trace f (((sectionChart f s).symm l).val x) t = trace f (s.val x) t * l x t :=
      chart_symm_trace ..

end PathFiberSection
end
