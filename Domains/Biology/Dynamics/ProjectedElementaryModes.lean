/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Notation.Support
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Ring
import Batteries.Tactic.Alias

/-!
# Projected cone elementary modes

The irreversible flux cone, its coordinate projection, and elementary modes are defined here.
Every nonzero generator of an extreme ray of the projected cone is a strictly positive
multiple of the projection of an original elementary mode. The proof minimizes original
support among feasible fluxes with nonzero projection on the ray, then uses a support-reducing
subtraction and extremeness.

Source: S.-A. Marashi, L. David, A. Bockmayr, "Analysis of metabolic subnetworks by flux cone
projection", Algorithms for Molecular Biology 7 (2012) 17, Section "Flux cone projection"
(Eqs. (1)–(9)) and Theorem 1, https://doi.org/10.1186/1748-7188-7-17, PMCID PMC3408373.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.ProjectedElementaryModes

open Matrix

/-- The steady-state flux cone with all reactions irreversible. The left summand indexes
the kept reactions and the right summand indexes the discarded reactions. -/
def fluxCone {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    Set ((Fin p ⊕ Fin q) → ℝ) :=
  {v | S *ᵥ v = 0 ∧ ∀ i, 0 ≤ v i}

/-- The projection of the flux cone onto the kept reaction coordinates. -/
def projectedFluxCone {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    Set (Fin p → ℝ) :=
  {x | ∃ y : Fin q → ℝ, Sum.elim x y ∈ fluxCone S}

/-- An elementary mode is a nonzero feasible flux whose support is minimal among
nonzero feasible fluxes, using all original reaction coordinates. -/
def IsElementaryMode {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (e : (Fin p ⊕ Fin q) → ℝ) : Prop :=
  e ∈ fluxCone S ∧ e ≠ 0 ∧
    ∀ v ∈ fluxCone S, v ≠ 0 → ¬ Function.support v ⊂ Function.support e

private theorem flux_smul {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (v : (Fin p ⊕ Fin q) → ℝ) (hv : v ∈ fluxCone S) (a : ℝ) (ha : 0 ≤ a) :
    a • v ∈ fluxCone S := by
  refine ⟨?_, fun i => mul_nonneg ha (hv.2 i)⟩
  rw [mulVec_smul, hv.1, smul_zero]

private theorem projection_mem {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (v : (Fin p ⊕ Fin q) → ℝ) (hv : v ∈ fluxCone S) :
    (fun i => v (Sum.inl i)) ∈ projectedFluxCone S := by
  refine ⟨fun j => v (Sum.inr j), ?_⟩
  have h : Sum.elim (fun i => v (Sum.inl i)) (fun j => v (Sum.inr j)) = v := by
    funext i
    cases i <;> rfl
  rwa [h]

private theorem support_reduction {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (e v : (Fin p ⊕ Fin q) → ℝ) (he : e ∈ fluxCone S) (hv : v ∈ fluxCone S)
    (hv0 : v ≠ 0) (hsub : Function.support v ⊆ Function.support e) :
    ∃ t : ℝ, 0 < t ∧ e - t • v ∈ fluxCone S ∧
      Function.support (e - t • v) ⊂ Function.support e := by
  classical
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image (Function.support v)
    (fun i => e i / v i) (Set.toFinite _) (Function.support_nonempty_iff.mpr hv0)
  have hvj : 0 < v j := lt_of_le_of_ne (hv.2 j) (Ne.symm hj)
  have hej : 0 < e j := lt_of_le_of_ne (he.2 j) (Ne.symm (hsub hj))
  let t := e j / v j
  have ht : 0 < t := div_pos hej hvj
  refine ⟨t, ht, ⟨?_, ?_⟩, ?_⟩
  · rw [mulVec_sub, mulVec_smul, he.1, hv.1, smul_zero, sub_self]
  · intro i
    change 0 ≤ e i - t * v i
    by_cases hi : v i = 0
    · simpa [hi] using he.2 i
    · have hvi : 0 < v i := lt_of_le_of_ne (hv.2 i) (Ne.symm hi)
      exact sub_nonneg.mpr ((le_div_iff₀ hvi).mp (hmin i hi))
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro i hi hei
      have hvi : v i = 0 := by
        by_contra hvi
        exact hsub hvi hei
      exact hi (by simp [hei, hvi])
    · intro h
      have hjw : j ∈ Function.support (e - t • v) := h.symm ▸ hsub hj
      exact hjw (by simp [t, ne_of_gt hvj])

/-- For a finite metabolic network with all reactions irreversible, every projected cone
elementary mode is a projected elementary mode up to strictly positive scaling: if `x ≠ 0`
generates an extreme ray of the projected flux cone, there are an original elementary mode `e`
and a scalar `a > 0` with `x = a • (fun i => e (Sum.inl i))`. The extreme-ray condition says
that the closed ray `{a • x | a ≥ 0}` is an extreme subset of the projected cone.

Source: S.-A. Marashi, L. David, A. Bockmayr, "Analysis of metabolic subnetworks by flux cone
projection", Algorithms for Molecular Biology 7 (2012), 17, Theorem 1,
doi:10.1186/1748-7188-7-17. -/
public theorem exists_elementaryMode_of_projected_extremeRay {m p q : ℕ}
    (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (x : Fin p → ℝ) (hx : x ≠ 0)
    (hRay : IsExtreme ℝ (projectedFluxCone S)
      ((fun a : ℝ => a • x) '' Set.Ici 0)) :
    ∃ (e : (Fin p ⊕ Fin q) → ℝ) (a : ℝ),
      IsElementaryMode S e ∧ 0 < a ∧ x = a • (fun i => e (Sum.inl i))
    := by
  classical
  let ray := (fun a : ℝ => a • x) '' Set.Ici 0
  let P := fun e : (Fin p ⊕ Fin q) → ℝ =>
    e ∈ fluxCone S ∧ (fun i => e (Sum.inl i)) ≠ 0 ∧
      (fun i => e (Sum.inl i)) ∈ ray
  have hxray : x ∈ ray := ⟨1, by norm_num, one_smul ℝ x⟩
  obtain ⟨y, hy⟩ := hRay.subset hxray
  have hex : ∃ n : ℕ, ∃ e, P e ∧ (Function.support e).ncard = n :=
    ⟨_, Sum.elim x y, ⟨hy, hx, hxray⟩, rfl⟩
  obtain ⟨e, he, hcard⟩ := Nat.find_spec hex
  have hminimal (v : (Fin p ⊕ Fin q) → ℝ) (hv : P v) :
      (Function.support e).ncard ≤ (Function.support v).ncard := by
    rw [hcard]
    exact Nat.find_min' hex ⟨v, hv, rfl⟩
  have hem : IsElementaryMode S e := by
    refine ⟨he.1, ?_, ?_⟩
    · intro hzero
      exact he.2.1 (by rw [hzero]; rfl)
    · intro v hv hv0 hsub
      obtain ⟨t, ht, hw, hws⟩ := support_reduction S e v he.1 hv hv0 hsub.subset
      let u := (2 : ℝ) • (t • v)
      let w := (2 : ℝ) • (e - t • v)
      have hu : u ∈ fluxCone S := flux_smul S _ (flux_smul S v hv t ht.le) 2 (by norm_num)
      have hw' : w ∈ fluxCone S := flux_smul S _ hw 2 (by norm_num)
      let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
      have hmid : (fun i => e (Sum.inl i)) =
          midpoint ℝ (fun i => u (Sum.inl i)) (fun i => w (Sum.inl i)) := by
        funext i
        simp only [midpoint_eq_smul_add, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
          smul_eq_mul, invOf_eq_inv, u, w]
        ring
      have hseg := midpoint_mem_openSegment (𝕜 := ℝ)
        (fun i => u (Sum.inl i)) (fun i => w (Sum.inl i))
      rw [← hmid] at hseg
      have huray := hRay.left_mem_of_mem_openSegment
        (projection_mem S u hu) (projection_mem S w hw') he.2.2 hseg
      have hwray := hRay.right_mem_of_mem_openSegment
        (projection_mem S u hu) (projection_mem S w hw') he.2.2 hseg
      have hus : Function.support u ⊂ Function.support e := by
        simpa only [u, Function.support_const_smul_of_ne_zero _ _ (by norm_num : (2 : ℝ) ≠ 0),
          Function.support_const_smul_of_ne_zero _ _ ht.ne'] using hsub
      have hws' : Function.support w ⊂ Function.support e := by
        simpa only [w, Function.support_const_smul_of_ne_zero _ _ (by norm_num : (2 : ℝ) ≠ 0)]
          using hws
      by_cases hu0 : (fun i => u (Sum.inl i)) = 0
      · have hw0 : (fun i => w (Sum.inl i)) ≠ 0 := by
          intro hw0
          exact he.2.1 (by simpa [hu0, hw0, midpoint_eq_smul_add] using hmid)
        exact (Set.ncard_lt_ncard hws').not_ge (hminimal w ⟨hw', hw0, hwray⟩)
      · exact (Set.ncard_lt_ncard hus).not_ge (hminimal u ⟨hu, hu0, huray⟩)
  obtain ⟨b, hb, hbe⟩ := he.2.2
  have hb0 : b ≠ 0 := by
    intro hb0
    exact he.2.1 (by simpa [hb0] using hbe.symm)
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  refine ⟨e, b⁻¹, hem, inv_pos.mpr hbpos, ?_⟩
  rw [← hbe, smul_smul, inv_mul_cancel₀ hb0, one_smul]

end Domains.Biology.Dynamics.ProjectedElementaryModes

namespace WantedExt.Biology.ProjectedElementaryModesWanted

@[deprecated (since := "2026-12-10")]
public alias fluxCone :=
  Domains.Biology.Dynamics.ProjectedElementaryModes.fluxCone

@[deprecated (since := "2026-12-10")]
public alias projectedFluxCone :=
  Domains.Biology.Dynamics.ProjectedElementaryModes.projectedFluxCone

@[deprecated (since := "2026-12-10")]
public alias IsElementaryMode :=
  Domains.Biology.Dynamics.ProjectedElementaryModes.IsElementaryMode

@[deprecated (since := "2026-12-10")]
public alias exists_elementaryMode_of_projected_extremeRay :=
  Domains.Biology.Dynamics.ProjectedElementaryModes.exists_elementaryMode_of_projected_extremeRay

end WantedExt.Biology.ProjectedElementaryModesWanted
