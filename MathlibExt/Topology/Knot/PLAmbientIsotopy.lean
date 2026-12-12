/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.ConwayKnotShared

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Tactic.FinCases

/-!
# Explicit topological ambient isotopies for polygonal knots

This file supplies elementary ambient isotopies of Euclidean three-space for piecewise-linear
knot models. A horizontal shear may depend on the two coordinates it fixes, so its inverse is
obtained simply by negating the shear. A vertical rotation gives the rigid half-turn used to
exchange the two loop-flipping template loops.
-/

@[expose] public section

namespace MathlibExt.Topology.ConwayKnotShared.KnotTheory

/-- Identity topological ambient isotopy of Euclidean three-space.

Source: derived here. -/
def TopAmbientIsotopy.id : TopAmbientIsotopy where
  H := fun _ => _root_.id
  Hinv := fun _ => _root_.id
  continuous := continuous_snd
  continuous_inv := continuous_snd
  inv_left := fun _ _ => rfl
  inv_right := fun _ _ => rfl
  start := rfl

/-- Reverse a topological ambient isotopy by exchanging its forward and inverse maps.

Source: derived here. -/
def TopAmbientIsotopy.symm (Φ : TopAmbientIsotopy) : TopAmbientIsotopy where
  H := Φ.Hinv
  Hinv := Φ.H
  continuous := Φ.continuous_inv
  continuous_inv := Φ.continuous
  inv_left := Φ.inv_right
  inv_right := Φ.inv_left
  start := by
    funext p
    have h := Φ.inv_right 0 p
    rw [Φ.start] at h
    exact h

/-- Compose two topological ambient isotopies at equal time parameters.

Source: derived here. -/
def TopAmbientIsotopy.comp (Φ Ψ : TopAmbientIsotopy) : TopAmbientIsotopy where
  H := fun t p => Ψ.H t (Φ.H t p)
  Hinv := fun t p => Φ.Hinv t (Ψ.Hinv t p)
  continuous := Ψ.continuous.comp₂ continuous_fst Φ.continuous
  continuous_inv := Φ.continuous_inv.comp₂ continuous_fst Ψ.continuous_inv
  inv_left := by
    intro t p
    simp [Φ.inv_left, Ψ.inv_left]
  inv_right := by
    intro t p
    simp [Φ.inv_right, Ψ.inv_right]
  start := by
    funext p
    simp [Φ.start, Ψ.start]

/-- Unoriented topological ambient isotopy of subsets is reflexive.

Source: derived here. -/
theorem Set.UnorientedTopAmbIsotopic.refl (A : Set R3) :
    Set.UnorientedTopAmbIsotopic A A := by
  refine ⟨TopAmbientIsotopy.id, ?_⟩
  simp [TopAmbientIsotopy.id]

/-- Unoriented topological ambient isotopy of subsets is symmetric.

Source: derived here. -/
theorem Set.UnorientedTopAmbIsotopic.symm {A B : Set R3}
    (h : Set.UnorientedTopAmbIsotopic A B) : Set.UnorientedTopAmbIsotopic B A := by
  obtain ⟨Φ, rfl⟩ := h
  refine ⟨Φ.symm, ?_⟩
  change Φ.Hinv 1 '' (Φ.H 1 '' A) = A
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    simpa only [Φ.inv_left] using hq
  · intro hp
    exact ⟨Φ.H 1 p, ⟨p, hp, rfl⟩, Φ.inv_left 1 p⟩

/-- Unoriented topological ambient isotopy of subsets is transitive.

Source: derived here. -/
theorem Set.UnorientedTopAmbIsotopic.trans {A B C : Set R3}
    (hAB : Set.UnorientedTopAmbIsotopic A B) (hBC : Set.UnorientedTopAmbIsotopic B C) :
    Set.UnorientedTopAmbIsotopic A C := by
  obtain ⟨Φ, hΦ⟩ := hAB
  obtain ⟨Ψ, hΨ⟩ := hBC
  refine ⟨Φ.comp Ψ, ?_⟩
  rw [show (Φ.comp Ψ).H 1 '' A = Ψ.H 1 '' (Φ.H 1 '' A) by
    simp only [TopAmbientIsotopy.comp, Set.image_image]]
  rw [hΦ, hΨ]

/-- Conjugate an ambient isotopy by a continuous involution of Euclidean three-space. Although the
involution itself need not be isotopic to the identity, its conjugation of an isotopy again starts
at the identity.

Source: derived here. -/
def TopAmbientIsotopy.conjugateInvolution (Φ : TopAmbientIsotopy) (ρ : R3 → R3)
    (hρ : Function.Involutive ρ) (hρc : Continuous ρ) : TopAmbientIsotopy where
  H := fun t p => ρ (Φ.H t (ρ p))
  Hinv := fun t p => ρ (Φ.Hinv t (ρ p))
  continuous := hρc.comp (Φ.continuous.comp₂ continuous_fst (hρc.comp continuous_snd))
  continuous_inv := hρc.comp (Φ.continuous_inv.comp₂ continuous_fst (hρc.comp continuous_snd))
  inv_left := by
    intro t p
    rw [hρ, Φ.inv_left]
    exact hρ p
  inv_right := by
    intro t p
    rw [hρ, Φ.inv_right]
    exact hρ p
  start := by
    funext p
    change ρ (Φ.H 0 (ρ p)) = p
    rw [Φ.start]
    exact hρ p

/-- Applying a continuous involution to two isotopic subsets preserves their unoriented isotopy.

Source: derived here. -/
theorem Set.UnorientedTopAmbIsotopic.image_involution {A B : Set R3}
    (h : Set.UnorientedTopAmbIsotopic A B) (ρ : R3 → R3)
    (hρ : Function.Involutive ρ) (hρc : Continuous ρ) :
    Set.UnorientedTopAmbIsotopic (ρ '' A) (ρ '' B) := by
  obtain ⟨Φ, hΦ⟩ := h
  refine ⟨Φ.conjugateInvolution ρ hρ hρc, ?_⟩
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    change ρ (Φ.H 1 (ρ (ρ q))) ∈ ρ '' B
    rw [hρ q]
    have hmem : Φ.H 1 q ∈ B := by
      rw [← hΦ]
      exact ⟨q, hq, rfl⟩
    exact ⟨Φ.H 1 q, hmem, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    have hmem : q ∈ Φ.H 1 '' A := by simpa only [hΦ] using hq
    obtain ⟨r, hr, rfl⟩ := hmem
    refine ⟨ρ r, ⟨r, hr, rfl⟩, ?_⟩
    change ρ (Φ.H 1 (ρ (ρ r))) = ρ (Φ.H 1 r)
    rw [hρ r]

/-- Reflection in the projection plane, fixing the first two coordinates and negating depth.

Source: derived here. -/
noncomputable def reflectDepth (p : R3) : R3 :=
  WithLp.toLp 2 ![p 0, p 1, -p 2]

@[simp] theorem reflectDepth_apply_zero (p : R3) : reflectDepth p 0 = p 0 := by
  simp [reflectDepth, PiLp.toLp_apply]

@[simp] theorem reflectDepth_apply_one (p : R3) : reflectDepth p 1 = p 1 := by
  simp [reflectDepth, PiLp.toLp_apply]

@[simp] theorem reflectDepth_apply_two (p : R3) : reflectDepth p 2 = -p 2 := by
  simp [reflectDepth, PiLp.toLp_apply]

@[simp] theorem reflectDepth_reflectDepth (p : R3) : reflectDepth (reflectDepth p) = p := by
  ext i
  fin_cases i <;> simp

/-- Reflection in the projection plane is continuous.

Source: derived here. -/
theorem continuous_reflectDepth : Continuous reflectDepth := by
  change Continuous (fun p : R3 => WithLp.toLp 2 ![p 0, p 1, -p 2])
  fun_prop

/-- Reflection transports an unoriented ambient isotopy by conjugation.

Source: derived here. -/
theorem Set.UnorientedTopAmbIsotopic.image_reflectDepth {A B : Set R3}
    (h : Set.UnorientedTopAmbIsotopic A B) :
    Set.UnorientedTopAmbIsotopic (reflectDepth '' A) (reflectDepth '' B) :=
  h.image_involution reflectDepth reflectDepth_reflectDepth continuous_reflectDepth

/-- Unoriented ambient isotopy of piecewise-linear knots, defined at the level of their image
subsets of Euclidean three-space.

Source: derived here. -/
def PLKnot.Isotopic (K L : PLKnot) : Prop :=
  Set.UnorientedTopAmbIsotopic K.image L.image

/-- Unoriented PL-knot isotopy is reflexive.

Source: derived here. -/
theorem PLKnot.Isotopic.refl (K : PLKnot) : K.Isotopic K :=
  Set.UnorientedTopAmbIsotopic.refl K.image

/-- Unoriented PL-knot isotopy is symmetric.

Source: derived here. -/
theorem PLKnot.Isotopic.symm {K L : PLKnot} (h : K.Isotopic L) : L.Isotopic K :=
  Set.UnorientedTopAmbIsotopic.symm h

/-- Unoriented PL-knot isotopy is transitive.

Source: derived here. -/
theorem PLKnot.Isotopic.trans {K L M : PLKnot} (hKL : K.Isotopic L) (hLM : L.Isotopic M) :
    K.Isotopic M :=
  Set.UnorientedTopAmbIsotopic.trans hKL hLM

/-- Cyclic successor of a vertex index in a nonempty list.

Source: derived here. -/
def nextIndex {α : Type*} (vertices : List α) (i : Fin vertices.length) :
    Fin vertices.length :=
  ⟨(i.val + 1) % vertices.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- On one half-open period, a polygonal curve lies on a unique indexed half-open edge.

Source: derived here. -/
theorem plCurve_eq_lineMap_of_mem (vertices : List R3) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) (vertices.length : ℝ)) :
    ∃ i : Fin vertices.length, ∃ u ∈ Set.Ico (0 : ℝ) 1,
      t = (i.val : ℝ) + u ∧
      plCurve vertices t =
        AffineMap.lineMap (vertices.get i) (vertices.get (nextIndex vertices i)) u := by
  have hn : 0 < (vertices.length : ℝ) := ht.1.trans_lt ht.2
  have hn' : vertices.length ≠ 0 := by exact_mod_cast hn.ne'
  have hquot : Int.floor (t / (vertices.length : ℝ)) = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hn.le, (div_lt_one hn).mpr ht.2⟩
  let k := (Int.floor t).toNat
  have hkcast : (k : ℝ) = (Int.floor t : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht.1)]
  have hkt : (k : ℝ) ≤ t := hkcast.le.trans (Int.floor_le t)
  have hk : k < vertices.length := by exact_mod_cast hkt.trans_lt ht.2
  let i : Fin vertices.length := ⟨k, hk⟩
  refine ⟨i, t - k, ⟨sub_nonneg.mpr hkt, ?_⟩, by simp [i], ?_⟩
  · rw [sub_lt_iff_lt_add, hkcast, add_comm]
    exact Int.lt_floor_add_one t
  · simp only [plCurve, dite_eq_right hn', hquot, Int.cast_zero, mul_zero, sub_zero,
      AffineMap.lineMap_apply_module, List.get_eq_getElem, Nat.mod_eq_of_lt hk, i, k,
      nextIndex]

private theorem edge_parameters_unique {i j : ℕ} {u v : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1)
    (h : (i : ℝ) + u = (j : ℝ) + v) : i = j ∧ u = v := by
  by_cases hij : i = j
  · subst j
    exact ⟨rfl, by linarith⟩
  · rcases Nat.lt_or_gt_of_ne hij with hij | hji
    · have hc : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hij)
      exact (by linarith [hu.2, hv.1] : False).elim
    · have hc : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hji)
      exact (by linarith [hu.1, hv.2] : False).elim

/-- The polygonal parametrization agrees with the indexed affine edge at an explicit half-open
edge parameter.

Source: derived here. -/
theorem plCurve_eq_lineMap_of_index (vertices : List R3) (i : Fin vertices.length) {u : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    plCurve vertices ((i.val : ℝ) + u) =
      AffineMap.lineMap (vertices.get i) (vertices.get (nextIndex vertices i)) u := by
  have ht : (i.val : ℝ) + u ∈ Set.Ico (0 : ℝ) (vertices.length : ℝ) := by
    constructor
    · have hi0 : (0 : ℝ) ≤ i.val := by positivity
      linarith [hu.1]
    · have hi : (i.val : ℝ) + 1 ≤ vertices.length := by exact_mod_cast i.isLt
      linarith [hu.2]
  obtain ⟨j, v, hv, hjt, hcurve⟩ := plCurve_eq_lineMap_of_mem vertices ht
  obtain ⟨hij, huv⟩ := edge_parameters_unique (i := i.val) (j := j.val) hu hv hjt
  have hji : j = i := Fin.ext hij.symm
  subst j
  subst v
  exact hcurve

/-- A closed polygon is simple once its half-open cyclic edge parametrizations are pairwise
injective.

Source: derived here. -/
theorem PLKnot.isSimple_of_edge_parameters_eq (K : PLKnot)
    (h : ∀ (i j : Fin K.vertices.length) (u v : ℝ),
      u ∈ Set.Ico (0 : ℝ) 1 → v ∈ Set.Ico (0 : ℝ) 1 →
      AffineMap.lineMap (K.vertices.get i) (K.vertices.get (nextIndex K.vertices i)) u =
        AffineMap.lineMap (K.vertices.get j) (K.vertices.get (nextIndex K.vertices j)) v →
      i = j ∧ u = v) : K.IsSimple := by
  intro s t hs ht heq
  obtain ⟨i, u, hu, hsu, hi⟩ := plCurve_eq_lineMap_of_mem K.vertices hs
  obtain ⟨j, v, hv, htv, hj⟩ := plCurve_eq_lineMap_of_mem K.vertices ht
  obtain ⟨hij, huv⟩ := h i j u v hu hv (hi.symm.trans (heq.trans hj))
  subst j
  subst v
  exact hsu.trans htv.symm

/-- The geometric union of the closed edges of a cyclic vertex list.

Source: derived here. -/
def polylineImage (vertices : List R3) : Set R3 :=
  {p | ∃ i : Fin vertices.length, ∃ u ∈ Set.Icc (0 : ℝ) 1,
    p = AffineMap.lineMap (vertices.get i) (vertices.get (nextIndex vertices i)) u}

/-- The half-open parametrization of a nonempty closed polygon traces precisely its closed edges.

Source: derived here. -/
theorem plCurve_image_eq_polylineImage (vertices : List R3) :
    plCurve vertices '' Set.Ico (0 : ℝ) (vertices.length : ℝ) = polylineImage vertices := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨i, u, hu, _, hcurve⟩ := plCurve_eq_lineMap_of_mem vertices ht
    exact ⟨i, u, ⟨hu.1, hu.2.le⟩, hcurve⟩
  · rintro ⟨i, u, hu, rfl⟩
    by_cases hu1 : u < 1
    · let t : ℝ := i.val + u
      have ht : t ∈ Set.Ico (0 : ℝ) (vertices.length : ℝ) := by
        dsimp [t]
        constructor
        · have hi0 : (0 : ℝ) ≤ i.val := by positivity
          linarith [hu.1]
        · have hi : (i.val : ℝ) + 1 ≤ vertices.length := by exact_mod_cast i.isLt
          linarith [hu1]
      refine ⟨t, ht, ?_⟩
      exact plCurve_eq_lineMap_of_index vertices i ⟨hu.1, hu1⟩
    · have hu' : u = 1 := le_antisymm hu.2 (le_of_not_gt hu1)
      subst u
      let j := nextIndex vertices i
      have hjt : (j.val : ℝ) ∈ Set.Ico (0 : ℝ) (vertices.length : ℝ) := by
        exact ⟨by positivity, by exact_mod_cast j.isLt⟩
      refine ⟨j.val, hjt, ?_⟩
      have hcurve := plCurve_eq_lineMap_of_index vertices j (u := 0) (by norm_num)
      simp only [add_zero] at hcurve
      rw [hcurve]
      simp [AffineMap.lineMap_apply_module, j]

private theorem polylineImage_rotate_subset (vertices : List R3) (n : ℕ) :
    polylineImage (vertices.rotate n) ⊆ polylineImage vertices := by
  intro p hp
  rcases hp with ⟨i, u, hu, rfl⟩
  have hn : 0 < vertices.length := by
    simpa using Nat.zero_lt_of_lt i.isLt
  let j : Fin vertices.length :=
    ⟨(i.val + n) % vertices.length, Nat.mod_lt _ hn⟩
  have hfirst : (vertices.rotate n).get i = vertices.get j := by
    simp [j]
  have hnextIndex :
      ⟨((nextIndex (vertices.rotate n) i).val + n) % vertices.length,
        Nat.mod_lt _ hn⟩ = nextIndex vertices j := by
    apply Fin.ext
    simp only [nextIndex, List.length_rotate, j]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1
    omega
  have hsecond :
      (vertices.rotate n).get (nextIndex (vertices.rotate n) i) =
        vertices.get (nextIndex vertices j) := by
    rw [List.get_rotate]
    exact congrArg vertices.get hnextIndex
  exact ⟨j, u, hu, by rw [hfirst, hsecond]⟩

/-- Cyclic rotation of a nonempty vertex list does not change its geometric polygonal image.

Source: derived here. -/
theorem polylineImage_rotate (vertices : List R3) (n : ℕ) :
    polylineImage (vertices.rotate n) = polylineImage vertices := by
  by_cases hnil : vertices = []
  · subst vertices
    simp [polylineImage]
  have hn : 0 < vertices.length := List.ne_nil_iff_length_pos.mp hnil
  apply Set.Subset.antisymm (polylineImage_rotate_subset vertices n)
  let m := vertices.length - n % vertices.length
  have hmod : (n + m) % vertices.length = 0 := by
    dsimp [m]
    rw [Nat.add_mod]
    by_cases hz : n % vertices.length = 0
    · simp [hz]
    · have hr := Nat.mod_lt n hn
      have hm : vertices.length - n % vertices.length < vertices.length := by omega
      rw [Nat.mod_eq_of_lt hm]
      have hsum : n % vertices.length + (vertices.length - n % vertices.length) =
          vertices.length := by omega
      rw [hsum, Nat.mod_self]
  have hrotate : (vertices.rotate n).rotate m = vertices := by
    rw [List.rotate_rotate, ← List.rotate_mod, hmod, List.rotate_zero]
  have hsubset := polylineImage_rotate_subset (vertices.rotate n) m
  rwa [hrotate] at hsubset

private theorem polylineImage_reverse_subset (vertices : List R3) :
    polylineImage vertices.reverse ⊆ polylineImage vertices := by
  intro p hp
  rcases hp with ⟨i, u, hu, rfl⟩
  have hn : 0 < vertices.length := by
    simpa using Nat.zero_lt_of_lt i.isLt
  let k := nextIndex vertices.reverse i
  let ri : Fin vertices.length := ⟨vertices.length - 1 - i.val, by omega⟩
  let j : Fin vertices.length := ⟨vertices.length - 1 - k.val, by
    have hk := k.isLt
    simp only [List.length_reverse] at hk
    omega⟩
  have hfirst : vertices.reverse.get i = vertices.get ri := by
    simp [List.get_eq_getElem, ri]
  have hsecond : vertices.reverse.get k = vertices.get j := by
    simp [List.get_eq_getElem, j]
  have hil : i.val < vertices.length := by simpa using i.isLt
  have hnext : nextIndex vertices j = ri := by
    apply Fin.ext
    simp only [nextIndex, j, ri, k, List.length_reverse]
    by_cases hi : i.val + 1 < vertices.length
    · rw [Nat.mod_eq_of_lt hi]
      have hj : vertices.length - 1 - (i.val + 1) + 1 < vertices.length := by omega
      rw [Nat.mod_eq_of_lt hj]
      omega
    · have hieq : i.val + 1 = vertices.length := by omega
      rw [hieq, Nat.mod_self]
      have hlen : vertices.length - 1 + 1 = vertices.length := by omega
      simp only [Nat.sub_zero]
      rw [hlen, Nat.mod_self]
      omega
  refine ⟨j, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
  rw [hfirst, hsecond, hnext]
  ext d
  simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Reversing a nonempty vertex list does not change its geometric polygonal image.

Source: derived here. -/
theorem polylineImage_reverse (vertices : List R3) :
    polylineImage vertices.reverse = polylineImage vertices := by
  apply Set.Subset.antisymm (polylineImage_reverse_subset vertices)
  have hsubset := polylineImage_reverse_subset vertices.reverse
  simpa using hsubset

/-- Cyclic rotation of a vertex list preserves the image of its closed polygonal parametrization.

Source: derived here. -/
theorem plCurve_image_rotate (vertices : List R3) (n : ℕ) :
    plCurve (vertices.rotate n) '' Set.Ico (0 : ℝ) ((vertices.rotate n).length : ℝ) =
      plCurve vertices '' Set.Ico (0 : ℝ) (vertices.length : ℝ) := by
  rw [plCurve_image_eq_polylineImage, plCurve_image_eq_polylineImage,
    polylineImage_rotate]

/-- Reversing a vertex list preserves the image of its closed polygonal parametrization.

Source: derived here. -/
theorem plCurve_image_reverse (vertices : List R3) :
    plCurve vertices.reverse '' Set.Ico (0 : ℝ) (vertices.reverse.length : ℝ) =
      plCurve vertices '' Set.Ico (0 : ℝ) (vertices.length : ℝ) := by
  rw [plCurve_image_eq_polylineImage, plCurve_image_eq_polylineImage,
    polylineImage_reverse]

/-- An edgewise affine map of closed vertex lists commutes with their polygonal parametrizations on
one period. The target list may use different vertices but must have the same length.

Source: derived here. -/
theorem plCurve_map_of_edges (source target : List R3) (f : R3 → R3)
    (hlen : target.length = source.length)
    (hedge : ∀ (i : Fin source.length) (u : ℝ), u ∈ Set.Ico (0 : ℝ) 1 →
      f (AffineMap.lineMap (source.get i) (source.get (nextIndex source i)) u) =
        AffineMap.lineMap (target.get (Fin.cast hlen.symm i))
          (target.get (nextIndex target (Fin.cast hlen.symm i))) u)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (source.length : ℝ)) :
    f (plCurve source t) = plCurve target t := by
  have htt : t ∈ Set.Ico (0 : ℝ) (target.length : ℝ) := by simpa [hlen] using ht
  obtain ⟨i, u, hu, hit, hs⟩ := plCurve_eq_lineMap_of_mem source ht
  obtain ⟨j, v, hv, hjt, htgt⟩ := plCurve_eq_lineMap_of_mem target htt
  obtain ⟨hij, huv⟩ := edge_parameters_unique hu hv (hit.symm.trans hjt)
  have hj : j = Fin.cast hlen.symm i := by
    apply Fin.ext
    exact hij.symm
  subst j
  subst v
  calc
    f (plCurve source t) =
        f (AffineMap.lineMap (source.get i) (source.get (nextIndex source i)) u) :=
      congrArg f hs
    _ = AffineMap.lineMap (target.get (Fin.cast hlen.symm i))
          (target.get (nextIndex target (Fin.cast hlen.symm i))) u := hedge i u hu
    _ = plCurve target t := htgt.symm

/-- Horizontal shear which fixes the second and third coordinates. The displacement may depend on
those fixed coordinates.

Source: derived here. -/
noncomputable def horizontalShearMap (d : ℝ × ℝ → ℝ) (t : ℝ) (p : R3) : R3 :=
  WithLp.toLp 2 ![p 0 + t * d (p 1, p 2), p 1, p 2]

@[simp] theorem horizontalShearMap_apply_one (d : ℝ × ℝ → ℝ) (t : ℝ) (p : R3) :
    horizontalShearMap d t p 1 = p 1 := by
  simp [horizontalShearMap, PiLp.toLp_apply]

@[simp] theorem horizontalShearMap_apply_two (d : ℝ × ℝ → ℝ) (t : ℝ) (p : R3) :
    horizontalShearMap d t p 2 = p 2 := by
  simp [horizontalShearMap, PiLp.toLp_apply]

/-- Horizontal shearing by a continuous displacement function is a topological ambient isotopy.

Source: derived here. -/
noncomputable def TopAmbientIsotopy.horizontalShear (d : ℝ × ℝ → ℝ)
    (hd : Continuous d) : TopAmbientIsotopy where
  H := horizontalShearMap d
  Hinv := horizontalShearMap d ∘ Neg.neg
  continuous := by
    change Continuous (fun q : ℝ × R3 => WithLp.toLp 2
      ![q.2 0 + q.1 * d (q.2 1, q.2 2), q.2 1, q.2 2])
    fun_prop
  continuous_inv := by
    change Continuous (fun q : ℝ × R3 => WithLp.toLp 2
      ![q.2 0 + (-q.1) * d (q.2 1, q.2 2), q.2 1, q.2 2])
    fun_prop
  inv_left := by
    intro t p
    ext i
    fin_cases i <;> simp [horizontalShearMap, PiLp.toLp_apply]
  inv_right := by
    intro t p
    ext i
    fin_cases i <;> simp [horizontalShearMap, PiLp.toLp_apply]
  start := by
    funext p
    ext i
    fin_cases i <;> simp [horizontalShearMap, PiLp.toLp_apply]

/-- Rescale depth by the positive factor `exp (t * ℓ(x,y))`, fixing the planar projection.

Source: derived here. -/
noncomputable def depthScaleMap (ℓ : ℝ × ℝ → ℝ) (t : ℝ) (p : R3) : R3 :=
  WithLp.toLp 2 ![p 0, p 1, Real.exp (t * ℓ (p 0, p 1)) * p 2]

@[simp] theorem depthScaleMap_apply_zero (ℓ : ℝ × ℝ → ℝ) (t : ℝ) (p : R3) :
    depthScaleMap ℓ t p 0 = p 0 := by
  simp [depthScaleMap, PiLp.toLp_apply]

@[simp] theorem depthScaleMap_apply_one (ℓ : ℝ × ℝ → ℝ) (t : ℝ) (p : R3) :
    depthScaleMap ℓ t p 1 = p 1 := by
  simp [depthScaleMap, PiLp.toLp_apply]

/-- A continuous position-dependent positive depth rescaling is a topological ambient isotopy.

Source: derived here. -/
noncomputable def TopAmbientIsotopy.depthScale (ℓ : ℝ × ℝ → ℝ)
    (hℓ : Continuous ℓ) : TopAmbientIsotopy where
  H := depthScaleMap ℓ
  Hinv := depthScaleMap ℓ ∘ Neg.neg
  continuous := by
    change Continuous (fun q : ℝ × R3 => WithLp.toLp 2 ![
      q.2 0, q.2 1, Real.exp (q.1 * ℓ (q.2 0, q.2 1)) * q.2 2])
    fun_prop
  continuous_inv := by
    change Continuous (fun q : ℝ × R3 => WithLp.toLp 2 ![
      q.2 0, q.2 1, Real.exp (-q.1 * ℓ (q.2 0, q.2 1)) * q.2 2])
    fun_prop
  inv_left := by
    intro t p
    ext i
    fin_cases i
    · simp [Function.comp_apply, depthScaleMap, PiLp.toLp_apply]
    · simp [Function.comp_apply, depthScaleMap, PiLp.toLp_apply]
    · have h : Real.exp (-(t * ℓ (p 0, p 1))) *
          (Real.exp (t * ℓ (p 0, p 1)) * p 2) = p 2 := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      simpa [Function.comp_apply, depthScaleMap, PiLp.toLp_apply] using h
  inv_right := by
    intro t p
    ext i
    fin_cases i
    · simp [Function.comp_apply, depthScaleMap, PiLp.toLp_apply]
    · simp [Function.comp_apply, depthScaleMap, PiLp.toLp_apply]
    · have h : Real.exp (t * ℓ (p 0, p 1)) *
          (Real.exp (-(t * ℓ (p 0, p 1))) * p 2) = p 2 := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      simpa [Function.comp_apply, depthScaleMap, PiLp.toLp_apply] using h
  start := by
    funext p
    ext i
    fin_cases i <;> simp [depthScaleMap, PiLp.toLp_apply]

/-- Rotation about the vertical line through `(c, 0, 0)`, parallel to the second coordinate axis.

Source: derived here. -/
noncomputable def verticalRotationMap (c : ℝ) (t : ℝ) (p : R3) : R3 :=
  WithLp.toLp 2 ![
    c + Real.cos (t * Real.pi) * (p 0 - c) - Real.sin (t * Real.pi) * p 2,
    p 1,
    Real.sin (t * Real.pi) * (p 0 - c) + Real.cos (t * Real.pi) * p 2]

@[simp] theorem verticalRotationMap_apply_one (c t : ℝ) (p : R3) :
    verticalRotationMap c t p 1 = p 1 := by
  simp [verticalRotationMap, PiLp.toLp_apply]

@[simp] theorem verticalRotationMap_zero (c : ℝ) (p : R3) :
    verticalRotationMap c 0 p = p := by
  ext i
  fin_cases i <;> simp [verticalRotationMap, PiLp.toLp_apply]

@[simp] theorem verticalRotationMap_one (c : ℝ) (p : R3) :
    verticalRotationMap c 1 p = WithLp.toLp 2 ![2 * c - p 0, p 1, -p 2] := by
  ext i
  fin_cases i <;> simp [verticalRotationMap, PiLp.toLp_apply]; ring

@[simp] theorem verticalRotationMap_add (c a b : ℝ) (p : R3) :
    verticalRotationMap c a (verticalRotationMap c b p) =
      verticalRotationMap c (a + b) p := by
  ext i
  fin_cases i <;>
    simp [verticalRotationMap, PiLp.toLp_apply, add_mul, Real.cos_add, Real.sin_add] <;> ring

/-- Vertical rotation through `tπ` is a topological ambient isotopy.

Source: derived here. -/
noncomputable def TopAmbientIsotopy.verticalRotation (c : ℝ) : TopAmbientIsotopy where
  H := verticalRotationMap c
  Hinv := verticalRotationMap c ∘ Neg.neg
  continuous := by
    change Continuous (fun q : ℝ × R3 => WithLp.toLp 2 ![
      c + Real.cos (q.1 * Real.pi) * (q.2 0 - c) - Real.sin (q.1 * Real.pi) * q.2 2,
      q.2 1,
      Real.sin (q.1 * Real.pi) * (q.2 0 - c) + Real.cos (q.1 * Real.pi) * q.2 2])
    fun_prop
  continuous_inv := by
    change Continuous (fun q : ℝ × R3 => WithLp.toLp 2 ![
      c + Real.cos (-q.1 * Real.pi) * (q.2 0 - c) - Real.sin (-q.1 * Real.pi) * q.2 2,
      q.2 1,
      Real.sin (-q.1 * Real.pi) * (q.2 0 - c) + Real.cos (-q.1 * Real.pi) * q.2 2])
    fun_prop
  inv_left := by
    intro t p
    change verticalRotationMap c (-t) (verticalRotationMap c t p) = p
    rw [verticalRotationMap_add]
    simp
  inv_right := by
    intro t p
    change verticalRotationMap c t (verticalRotationMap c (-t) p) = p
    rw [verticalRotationMap_add]
    simp
  start := by
    funext p
    ext i
    fin_cases i <;> simp [verticalRotationMap, PiLp.toLp_apply]

end MathlibExt.Topology.ConwayKnotShared.KnotTheory
