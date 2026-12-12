/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.ComponentQuotient
import Counterexamples.TopologistsSineCurve
import Mathlib.Topology.Instances.RatLemmas

/-! # Component quotients and restrictions for a nonsurjective equivalence -/

open Set Function Topology ContinuousMap
open scoped unitInterval

noncomputable section

namespace ComponentRestrictionTest

-- Including the horizontal slice at height two misses every point at height seven.
private def slice (X : Type*) [TopologicalSpace X] : X ≃ₕ (X × ℝ) where
  toFun := (ContinuousMap.id X).prodMk (ContinuousMap.const X 2)
  invFun := ContinuousMap.fst
  left_inv := .refl _
  right_inv := ⟨{
    toFun := fun w => (w.2.1, (1 - w.1.val) * 2 + w.1.val * w.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro x; refine Prod.ext rfl ?_; change (1 - (0 : ℝ)) * 2 + 0 * x.2 = 2; ring
    map_one_left := by
      intro x; refine Prod.ext rfl ?_; change (1 - (1 : ℝ)) * 2 + 1 * x.2 = x.2; ring }⟩

private def vertical (x : ℚ) : Path (slice ℚ x) (x, 7) where
  toFun t := (x, 2 + t.val * 5)
  continuous_toFun := by fun_prop
  source' := by refine Prod.ext rfl ?_; change 2 + (0 : ℝ) * 5 = 2; ring
  target' := by refine Prod.ext rfl ?_; change 2 + (1 : ℝ) * 5 = 7; ring

-- Both actual subspace equivalences reach the correct component, not every point of it.
example (x : ℚ) : ¬ Surjective ((slice ℚ).onPathComponent x) ∧
    ¬ Surjective ((slice ℚ).onConnectedComponent x) := by
  have j : Joined (slice ℚ x) (x, 7) := ⟨vertical x⟩
  constructor
  · intro h; obtain ⟨a, ha⟩ := h ⟨(x, 7), j⟩
    have v := congrArg (fun z : pathComponent (slice ℚ x) => z.val.2) ha
    change ((slice ℚ).onPathComponent x a).val.2 = 7 at v
    rw [HomotopyEquiv.onPathComponent_apply] at v; norm_num [slice] at v
  · intro h; obtain ⟨a, ha⟩ := h ⟨(x, 7), pathComponent_subset_component _ j⟩
    have v := congrArg (fun z : connectedComponent (slice ℚ x) => z.val.2) ha
    change ((slice ℚ).onConnectedComponent x a).val.2 = 7 at v
    rw [HomotopyEquiv.onConnectedComponent_apply] at v; norm_num [slice] at v

-- The quotient homeomorphism hits even the class of a point outside the image.
example (x : ℚ) : (slice ℚ).pathComponentQuotient (.mk x) = .mk (x, (7 : ℝ)) ∧
    (slice ℚ).connectedComponentQuotient (.mk x) = .mk (x, (7 : ℝ)) := by
  have eq := ZerothHomotopy.sound (vertical x)
  exact ⟨((slice ℚ).pathComponentQuotient_mk x).trans eq,
    ((slice ℚ).connectedComponentQuotient_mk x).trans
      (congrArg ZerothHomotopy.toConnectedComponents eq)⟩

-- A component class in the quotient need not be open. Pull back the singleton class
-- along the continuous map from the rational parameter line; its preimage is {0}.
example : ¬ IsOpen ({(slice ℚ).pathComponentQuotient (.mk 0)} : Set (ZerothHomotopy (ℚ × ℝ))) := by
  intro ho
  have hc := (slice ℚ).pathComponentQuotient.continuous.comp
    ZerothHomotopy.isQuotientMap_mk.continuous
  have pre : ((slice ℚ).pathComponentQuotient ∘ ZerothHomotopy.mk) ⁻¹'
      ({(slice ℚ).pathComponentQuotient (.mk 0)} : Set _) = ({0} : Set ℚ) := by
    ext q; change (slice ℚ).pathComponentQuotient (.mk q) = _ ↔ q = 0
    rw [(slice ℚ).pathComponentQuotient.injective.eq_iff]; constructor
    · intro h
      have eq : q ∈ connectedComponent (0 : ℚ) := ConnectedComponents.coe_eq_coe'.mp
        (show (q : ConnectedComponents ℚ) = (0 : ℚ) from
          congrArg ZerothHomotopy.toConnectedComponents h)
      simpa only [connectedComponent_eq_singleton, mem_singleton_iff] using eq
    · rintro rfl; rfl
  have hopen := ho.preimage hc; rw [pre] at hopen
  exact (finite_singleton (0 : ℚ)).not_infinite (infinite_of_mem_nhds 0 (hopen.mem_nhds rfl))

-- Precomposing by negation exchanges nonzero component labels. The target class is
-- the negative rational, not the original rational at a different height.
example : let e := (Homeomorph.neg ℚ).toHomotopyEquiv.trans (slice ℚ)
    e.pathComponentQuotient (.mk 1) = .mk ((-1 : ℚ), (7 : ℝ)) ∧
    e.connectedComponentQuotient (.mk 1) ≠ .mk ((1 : ℚ), (7 : ℝ)) := by
  intro e; constructor
  · exact (e.pathComponentQuotient_mk 1).trans (ZerothHomotopy.sound (vertical (-1)))
  · rw [e.connectedComponentQuotient_mk]; intro eq
    have hh := congrArg (Continuous.connectedComponentsMap (f := Prod.fst) continuous_fst) eq
    have h : (-1 : ℚ) ∈ connectedComponent (1 : ℚ) := ConnectedComponents.coe_eq_coe'.mp hh
    rw [connectedComponent_eq_singleton, mem_singleton_iff] at h; norm_num at h

-- A nonopen union of components: two complete vertical lines. The inverse retained by
-- restrictUnion is the projection, also on points outside the image of the section.
private abbrev lines : Set (ℚ × ℝ) := {z | z.1 ∈ ({0, 1} : Set ℚ)}
private lemma lines_stable {a b : ℚ × ℝ} (ha : a ∈ lines) (h : Joined a b) : b ∈ lines := by
  have j : Joined a.1 b.1 := h.map continuous_fst
  have eq := pathComponent_subset_component a.1 j
  rw [connectedComponent_eq_singleton] at eq
  change b.1 = a.1 at eq
  change b.1 ∈ ({0, 1} : Set ℚ); rw [eq]; exact ha

example : ¬ IsOpen lines := by
  intro h
  have ho : IsOpen ({0, 1} : Set ℚ) := h.preimage (continuous_id.prodMk
    (continuous_const (y := (2 : ℝ))))
  exact (Set.toFinite ({0, 1} : Set ℚ)).not_infinite
    (infinite_of_mem_nhds 0 (ho.mem_nhds (by simp)))

example : let e := (slice ℚ).restrictUnion lines @lines_stable
    (e.symm ⟨(1, 7), by simp [lines]⟩).val = (1 : ℚ) ∧ ¬ Surjective e := by
  intro e; constructor
  · exact (slice ℚ).restrictUnion_symm_apply lines _ _
  · intro h; obtain ⟨a, ha⟩ := h ⟨(1, 7), by simp [lines]⟩
    have v := congrArg (fun z : lines => z.val.2) ha
    change (((slice ℚ).restrictUnion lines _ a).val).2 = 7 at v
    rw [HomotopyEquiv.restrictUnion_apply] at v; norm_num [slice] at v

-- Dropping saturation can lose the entire target: the singleton at height seven has
-- empty preimage under the slice inclusion, so not even an inverse function exists.
example : ¬ Nonempty (((slice ℚ) ⁻¹' ({(0, 7)} : Set (ℚ × ℝ))) ≃ₕ
    ({(0, 7)} : Set (ℚ × ℝ))) := by
  rintro ⟨e⟩
  obtain ⟨a, ha⟩ := e.symm ⟨(0, 7), rfl⟩
  change (a, (2 : ℝ)) = (0, 7) at ha
  have eq := congrArg Prod.snd ha
  norm_num at eq

-- On a connected space where path components are strictly finer the comparison fiber
-- is not a singleton. Thickening preserves this nontrivial fiber, not just connectedness.
private abbrev Sine := TopologistsSineCurve.T
private instance sine_connected : ConnectedSpace Sine :=
  isConnected_iff_connectedSpace.mp TopologistsSineCurve.isConnected_T
private lemma sine_not_pathConnected : ¬ PathConnectedSpace Sine :=
  fun h => TopologistsSineCurve.not_isPathConnected_T (isPathConnected_iff_pathConnectedSpace.mpr h)

example : ¬ ∀ z : Sine × ℝ, pathComponent z = connectedComponent z := by
  intro h; have hs := ((slice Sine).components_coincide_iff).mpr h
  let a : Sine := ⟨(0, 0), TopologistsSineCurve.zero_mem_T⟩
  exact sine_not_pathConnected (pathConnectedSpace_iff_eq.mpr
    ⟨a, (hs a).trans (PreconnectedSpace.connectedComponent_eq_univ a)⟩)

example (c : ConnectedComponents Sine) :
    Nontrivial {q : ZerothHomotopy (Sine × ℝ) //
      q.toConnectedComponents = (slice Sine).connectedComponentQuotient c} := by
  have ht : ¬ Subsingleton (ZerothHomotopy Sine) := fun h =>
    sine_not_pathConnected (pathConnectedSpace_iff_zerothHomotopy.mpr ⟨inferInstance, h⟩)
  obtain ⟨a, b, hab⟩ := not_subsingleton_iff_nontrivial.mp ht
  let E := (slice Sine).pathComponentsOver c
  exact ⟨⟨E ⟨a, Subsingleton.elim ..⟩, E ⟨b, Subsingleton.elim ..⟩,
    fun h => hab (congrArg Subtype.val (E.injective h))⟩⟩

end ComponentRestrictionTest
