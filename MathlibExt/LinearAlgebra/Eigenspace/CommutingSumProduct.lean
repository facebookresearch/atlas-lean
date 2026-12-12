/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import MathlibExt.LinearAlgebra.Eigenspace.CommonEigenvector

/-!
# Eigenvalues of sums and products of commuting operators

On an eigenspace of the sum or product, the two operators restrict to a commuting pair.
A common eigenvector of these restrictions determines the two eigenvalues we need.
-/

@[expose] public section

open Module Module.End

namespace Commute

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {S T : End K V} {μ : K}

private theorem exists_common_eigenvector_in_eigenspace {A : End K V} (h : Commute S T)
    (hS : Commute A S) (hT : Commute A T) (hμ : A.HasEigenvalue μ) :
    ∃ (a b : K) (x : V), S.HasEigenvector a x ∧ T.HasEigenvector b x ∧ x ∈ A.eigenspace μ := by
  let E := A.eigenspace μ
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hμ
  let s : End K E := S.restrict (fun _ hx ↦ mapsTo_genEigenspace_of_comm hS μ 1 hx)
  let t : End K E := T.restrict (fun _ hx ↦ mapsTo_genEigenspace_of_comm hT μ 1 hx)
  have hst : Commute s t := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun h.eq (x : V))
  let F : Bool → End K E := fun i ↦ if i then t else s
  have hc (i j : Bool) : Commute (F i) (F j) := by
    cases i <;> cases j <;> first | exact Commute.refl _ | exact hst | exact hst.symm
  obtain ⟨χ, x, hx, hχ⟩ := exists_common_eigenvector_of_commute F hc
  have hx' : (x : V) ≠ 0 := fun he ↦ hx (Subtype.ext he)
  exact ⟨χ false, χ true, x, ⟨mem_eigenspace_iff.mpr (congrArg Subtype.val (hχ false)), hx'⟩,
    ⟨mem_eigenspace_iff.mpr (congrArg Subtype.val (hχ true)), hx'⟩, x.property⟩

/-- **Eigenvalues of a sum of commuting operators.** For commuting endomorphisms $S,T$ of a
finite-dimensional vector space over an algebraically closed field, each eigenvalue $\mu$ of
$S+T$ can be written as $a+b$, where $a$ is an eigenvalue of $S$ and $b$ is an eigenvalue of $T$.

Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., §5E, 5.81, p. 179, proves this on
finite-dimensional complex vector spaces. The extension to other algebraically closed fields
is derived here. -/
theorem exists_add_of_hasEigenvalue_add (h : Commute S T) (hμ : (S + T).HasEigenvalue μ) :
    ∃ a b, S.HasEigenvalue a ∧ T.HasEigenvalue b ∧ μ = a + b := by
  obtain ⟨a, b, x, hxS, hxT, hx⟩ := h.exists_common_eigenvector_in_eigenspace
    ((Commute.refl S).add_left h.symm) (h.add_left (Commute.refl T)) hμ
  refine ⟨a, b, hasEigenvalue_of_hasEigenvector hxS, hasEigenvalue_of_hasEigenvector hxT, ?_⟩
  apply smul_left_injective K hxS.2
  simpa only [LinearMap.add_apply, hxS.apply_eq_smul, hxT.apply_eq_smul, add_smul] using
    (mem_eigenspace_iff.mp hx).symm

/-- **Eigenvalues of a product of commuting operators.** For commuting endomorphisms $S,T$ of a
finite-dimensional vector space over an algebraically closed field, each eigenvalue $\mu$ of the
composition $ST$ can be written as $ab$, where $a$ is an eigenvalue of $S$ and $b$ is an
eigenvalue of $T$.

Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., §5E, 5.81, p. 179, proves this on
finite-dimensional complex vector spaces. The extension to other algebraically closed fields
is derived here. -/
theorem exists_mul_of_hasEigenvalue_mul (h : Commute S T) (hμ : (S * T).HasEigenvalue μ) :
    ∃ a b, S.HasEigenvalue a ∧ T.HasEigenvalue b ∧ μ = a * b := by
  obtain ⟨a, b, x, hxS, hxT, hx⟩ := h.exists_common_eigenvector_in_eigenspace
    ((Commute.refl S).mul_left h.symm) (h.mul_left (Commute.refl T)) hμ
  refine ⟨a, b, hasEigenvalue_of_hasEigenvector hxS, hasEigenvalue_of_hasEigenvector hxT, ?_⟩
  apply smul_left_injective K hxS.2
  simpa only [mul_apply_eq_comp, hxT.apply_eq_smul, map_smul, hxS.apply_eq_smul, smul_smul,
    mul_comm b a] using (mem_eigenspace_iff.mp hx).symm

end Commute
