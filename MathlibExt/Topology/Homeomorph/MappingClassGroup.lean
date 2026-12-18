/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Homotopy.Basic

/-! # Mapping classes from a subgroup of homeomorphisms -/

@[expose] public section

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X]

/-- The subgroup of `G` fixing every point of `B` and preserving `P` as a set. -/
def relativeSubgroup (G : Subgroup (X ≃ₜ X)) (B P : Set X) : Subgroup (X ≃ₜ X) where
  carrier := {f | f ∈ G ∧ (∀ x ∈ B, f x = x) ∧ ∀ x, f x ∈ P ↔ x ∈ P}
  one_mem' := ⟨G.one_mem, fun _ _ ↦ rfl, fun _ ↦ Iff.rfl⟩
  mul_mem' := by
    rintro f g ⟨hf, hfB, hfP⟩ ⟨hg, hgB, hgP⟩
    exact ⟨G.mul_mem hf hg, fun x hx ↦ by rw [mul_apply, hgB x hx, hfB x hx],
      fun x ↦ (hfP (g x)).trans (hgP x)⟩
  inv_mem' := by
    rintro f ⟨hf, hfB, hfP⟩
    refine ⟨G.inv_mem hf, fun x hx ↦ ?_, fun x ↦ ?_⟩
    · apply f.injective
      rw [inv_apply, apply_symm_apply, hfB x hx]
    · change f.symm x ∈ P ↔ x ∈ P
      simpa only [apply_symm_apply] using (hfP (f.symm x)).symm

/-- An isotopy in `G` is a jointly continuous homotopy whose every slice belongs to `G`. -/
abbrev IsotopyIn (G : Subgroup (X ≃ₜ X)) (f g : G) :=
  ContinuousMap.HomotopyWith (ContinuousMap.ofClass (f : X ≃ₜ X))
    (ContinuousMap.ofClass (g : X ≃ₜ X))
    (fun h ↦ ∃ e : G, ContinuousMap.ofClass (e : X ≃ₜ X) = h)

namespace IsotopyIn

variable {G : Subgroup (X ≃ₜ X)}

private def constant (f : G) : IsotopyIn G f f :=
  ContinuousMap.HomotopyWith.refl _ ⟨f, rfl⟩

private def mul {f g h k : G} (F : IsotopyIn G f g) (H : IsotopyIn G h k) :
    IsotopyIn G (f * h) (g * k) where
  toHomotopy :=
    { toFun := fun p ↦ F (p.1, H p)
      continuous_toFun := F.continuous.comp (continuous_fst.prodMk H.continuous)
      map_zero_left := fun x ↦ by
        change F (0, H (0, x)) = (f : X ≃ₜ X) ((h : X ≃ₜ X) x)
        rw [ContinuousMap.HomotopyWith.apply_zero, ContinuousMap.HomotopyWith.apply_zero]
        rfl
      map_one_left := fun x ↦ by
        change F (1, H (1, x)) = (g : X ≃ₜ X) ((k : X ≃ₜ X) x)
        rw [ContinuousMap.HomotopyWith.apply_one, ContinuousMap.HomotopyWith.apply_one]
        rfl }
  prop' t := by
    obtain ⟨a, ha⟩ := F.prop' t
    obtain ⟨b, hb⟩ := H.prop' t
    have ha' (x : X) : (a : X ≃ₜ X) x = F (t, x) :=
      DFunLike.congr_fun ha x
    have hb' (x : X) : (b : X ≃ₜ X) x = H (t, x) :=
      DFunLike.congr_fun hb x
    refine ⟨a * b, ContinuousMap.ext fun x ↦ ?_⟩
    change (a : X ≃ₜ X) ((b : X ≃ₜ X) x) = F (t, H (t, x))
    rw [ha', hb']

end IsotopyIn

/-- The subgroup of members of `G` which are isotopic to the identity through members of `G`. -/
def identityIsotopySubgroup (G : Subgroup (X ≃ₜ X)) : Subgroup G where
  carrier := {f | Nonempty (IsotopyIn G 1 f)}
  one_mem' := by
    exact ⟨IsotopyIn.constant 1⟩
  mul_mem' := by
    rintro f g ⟨F⟩ ⟨H⟩
    exact ⟨by simpa only [one_mul] using IsotopyIn.mul F H⟩
  inv_mem' := by
    rintro f ⟨F⟩
    have h : IsotopyIn G f 1 := F.symm
    exact ⟨by simpa only [inv_mul_cancel, mul_one] using IsotopyIn.mul (IsotopyIn.constant f⁻¹) h⟩

instance (G : Subgroup (X ≃ₜ X)) : (identityIsotopySubgroup G).Normal where
  conj_mem f hf g := by
    rcases hf with ⟨F⟩
    refine ⟨?_⟩
    simpa only [mul_one, mul_inv_cancel] using
      IsotopyIn.mul (IsotopyIn.mul (IsotopyIn.constant g) F) (IsotopyIn.constant g⁻¹)

/-- **Mapping class group of an orientable surface.** Given a subgroup $G$ of the homeomorphism
group of $X$ and subsets $B$ and $P$, take the subgroup fixing $B$ pointwise and preserving $P$
setwise, and quotient it by the homeomorphisms isotopic to the identity through that subgroup.
For a connected oriented surface of finite type, supply its orientation-preserving subgroup as
$G$, its boundary as $B$, and its set of marked points as $P$ (empty when none are marked).
Thus every stage of the isotopy fixes the boundary and preserves the marked set. The inputs
supply these geometric data; the quotient construction itself does not require manifold instances.

Source: [B. Farb and D. Margalit, *A Primer on Mapping Class Groups*
(version 5.0, §2.1, definition and punctures versus marked points,
pp. 46–47)][farbMargalitPrimerV5]. -/
abbrev mappingClassGroup (G : Subgroup (X ≃ₜ X)) (B P : Set X) :=
  relativeSubgroup G B P ⧸ identityIsotopySubgroup (relativeSubgroup G B P)

/-- Two homeomorphisms in `G` have the same class modulo the identity-isotopy subgroup
exactly when there is an isotopy between them through members of `G`. -/
theorem quotient_identityIsotopySubgroup_mk_eq_iff (G : Subgroup (X ≃ₜ X)) (f g : G) :
    QuotientGroup.mk' (identityIsotopySubgroup G) f =
      QuotientGroup.mk' (identityIsotopySubgroup G) g ↔ Nonempty (IsotopyIn G f g) := by
  change QuotientGroup.mk f = QuotientGroup.mk g ↔ Nonempty (IsotopyIn G f g)
  rw [QuotientGroup.eq]
  change Nonempty (IsotopyIn G 1 (f⁻¹ * g)) ↔ Nonempty (IsotopyIn G f g)
  constructor
  · rintro ⟨F⟩
    exact ⟨by simpa only [mul_one, mul_inv_cancel_left] using
      IsotopyIn.mul (IsotopyIn.constant f) F⟩
  · rintro ⟨F⟩
    exact ⟨by simpa only [inv_mul_cancel] using IsotopyIn.mul (IsotopyIn.constant f⁻¹) F⟩

end Homeomorph
