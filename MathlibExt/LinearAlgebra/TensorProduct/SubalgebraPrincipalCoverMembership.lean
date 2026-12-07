/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.SubalgebraLocalizationMembership
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Detecting subalgebra membership on a finite principal cover

A family of principal opens covers the spectrum exactly when their defining elements
generate the unit ideal. Each maximal localization then receives a map from one
of the corresponding away localizations. Scalar extension along this map carries
actual tensor range witnesses to actual tensor range witnesses.
-/

public section

open scoped TensorProduct

namespace Subalgebra

/-- If the elements of `s` generate the unit ideal, an element belongs to `P` exactly when
its unit tensor lies in the extension range of `P` in every corresponding away localization. -/
theorem mem_iff_forall_tmul_mem_baseChange_away {R A : Type*}
    [CommRing R] [Ring A] [Algebra R A] (P : Subalgebra R A) (a : A)
    (s : Finset R) (hcover : Ideal.span (s : Set R) = ⊤) :
    a ∈ P ↔ ∀ r ∈ s, (1 : Localization.Away r) ⊗ₜ[R] a ∈ P.baseChange (Localization.Away r) := by
  constructor
  · intro ha r hr
    exact Subalgebra.tmul_mem_baseChange ha 1
  · intro hlocal
    apply (mem_iff_forall_tmul_mem_baseChange_atPrime P a).mpr
    intro m hm
    have hmiss : ∃ r ∈ s, r ∉ m := by
      by_contra! h
      have hle : Ideal.span (s : Set R) ≤ m := Ideal.span_le.mpr h
      rw [hcover] at hle
      exact hm.ne_top (top_unique hle)
    obtain ⟨r, hrs, hrm⟩ := hmiss
    let S := Localization.Away r
    let T := Localization.AtPrime m
    have hr : IsUnit (algebraMap R T r) :=
      IsLocalization.map_units T (⟨r, hrm⟩ : m.primeCompl)
    let f : S →ₐ[R] T :=
      { __ := IsLocalization.Away.lift r hr
        commutes' := IsLocalization.Away.lift_eq r hr }
    obtain ⟨x, hx⟩ := hlocal r hrs
    let src := Algebra.TensorProduct.map (AlgHom.id R S) P.val
    let dst := Algebra.TensorProduct.map (AlgHom.id R T) P.val
    let liftP := Algebra.TensorProduct.map f (AlgHom.id R (↥P))
    let liftA := Algebra.TensorProduct.map f (AlgHom.id R A)
    have hx' : src x = (1 : S) ⊗ₜ[R] a := hx
    refine ⟨liftP x, ?_⟩
    change dst (liftP x) = (1 : T) ⊗ₜ[R] a
    have square : dst.comp liftP = liftA.comp src := by
      simp only [dst, liftP, liftA, src, ← Algebra.TensorProduct.map_comp,
        AlgHom.id_comp, AlgHom.comp_id]
    calc
      dst (liftP x) = liftA (src x) := AlgHom.congr_fun square x
      _ = (1 : T) ⊗ₜ[R] a := by
        rw [hx']
        simp only [liftA, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

end Subalgebra
