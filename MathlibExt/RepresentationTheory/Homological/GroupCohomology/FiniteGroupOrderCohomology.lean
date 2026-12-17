/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.QuasiIso
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction

/-!
# **Finite group order and the actual coefficient comparison**

Let \(G\) be a finite group and \(k\) a commutative ring in which \(|G|\) is a unit.
The original group cohomology satisfies \(H^{n+1}(G,A)=0\). Consequently a coefficient
map induces a quasi-isomorphism of the original inhomogeneous cochain complexes exactly
when it is an isomorphism on invariants. The degree-zero comparison is the existing
\(H^0(G,A)\cong A^G\), and every positive-degree map is between zero objects.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  [Invertible (Nat.card G : k)]

/-- **Bijective multiplication by the group order.** For a \(k\)-linear representation
\(A\), the inverse of \(a\mapsto |G|a\) is \(a\mapsto |G|^{-1}a\).

Source: derived here. -/
theorem bijective_card_smul_of_invertible (A : Rep.{u} k G) :
    Function.Bijective (fun a : A => Nat.card G • a) := by
  let e : A ≃ A :=
    { toFun := fun a => (Nat.card G : k) • a
      invFun := fun a => ⅟(Nat.card G : k) • a
      left_inv := by intro a; rw [smul_smul, invOf_mul_self, one_smul]
      right_inv := by intro a; rw [smul_smul, mul_invOf_self, one_smul] }
  simpa only [Nat.cast_smul_eq_nsmul] using e.bijective

/-- **Positive-degree support vanishes for unit group order.** For every \(n\ge0\),
the original object \(H^{n+1}(G,A)\) is zero when \(|G|\in k^\times\).

Source: derived here. -/
theorem isZero_succ_of_invertible_card (A : Rep.{u} k G) (n : ℕ) :
    IsZero (groupCohomology A (n + 1)) :=
  isZero_of_bijective_card_smul A (bijective_card_smul_of_invertible A) n

/-- **The degree-zero isomorphism criterion uses invariants.** For an actual
coefficient morphism \(f:A\to B\), \(H^0(f)\) is invertible exactly when \(f^G\) is.

Source: derived here. -/
theorem isIso_map_zero_iff_invariants {A B : Rep.{u} k G} (f : A ⟶ B) :
    IsIso (map (MonoidHom.id G) f 0) ↔ IsIso ((Rep.invariantsFunctor k G).map f) := by
  constructor
  · intro hf
    letI := hf
    have he : (Rep.invariantsFunctor k G).map f =
        (H0Iso A).inv ≫ map (MonoidHom.id G) f 0 ≫ (H0Iso B).hom := by
      apply (cancel_epi (H0Iso A).hom).1
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
        (map_id_comp_H0Iso_hom f).symm
    rw [he]
    infer_instance
  · intro hf
    letI := hf
    have he : map (MonoidHom.id G) f 0 =
        (H0Iso A).hom ≫ (Rep.invariantsFunctor k G).map f ≫ (H0Iso B).inv := by
      apply (cancel_mono (H0Iso B).hom).1
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
        map_id_comp_H0Iso_hom f
    rw [he]
    infer_instance

/-- **Every positive-degree coefficient comparison is invertible.** For \(|G|\in k^\times\),
an arbitrary \(f:A\to B\) induces an isomorphism \(H^{n+1}(G,A)\to H^{n+1}(G,B)\).

Source: derived here. -/
theorem isIso_map_succ_of_invertible_card {A B : Rep.{u} k G} (f : A ⟶ B) (n : ℕ) :
    IsIso (map (MonoidHom.id G) f (n + 1)) :=
  (isZero_succ_of_invertible_card A n).isIso (isZero_succ_of_invertible_card B n) _

/-- **Actual cochain quasi-isomorphisms are detected on invariants.** With unit group order,
\(C^\bullet(G,f)\) is a quasi-isomorphism if and only if \(f^G:A^G\to B^G\) is invertible.
The cochains and their differentials are the original native inhomogeneous complex.

Source: derived here. -/
theorem quasiIso_cochainsMap_iff_invariants {A B : Rep.{u} k G} (f : A ⟶ B) :
    HomologicalComplex.QuasiIso (cochainsMap (MonoidHom.id G) f) ↔
      IsIso ((Rep.invariantsFunctor k G).map f) := by
  rw [HomologicalComplex.quasiIso_iff]
  constructor
  · intro h
    apply (isIso_map_zero_iff_invariants f).1
    exact (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap _ 0).1 (h 0)
  · intro hf n
    apply (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap _ n).2
    cases n with
    | zero => exact (isIso_map_zero_iff_invariants f).2 hf
    | succ n => exact isIso_map_succ_of_invertible_card f n

end groupCohomology
