/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import MathlibExt.Algebra.Homology.ShortComplex.ProjectiveFamilyCycleLift
import Mathlib.Tactic.Omega

/-!
# Homology detected by original projective-source cohomology quotients

A native cocycle from a single complex is an original cycle map. Its native
coboundary criterion is the existence of an actual incoming differential primitive.
Exactness lifts these cycles from every projective object. A separating projective
family reflects exactness from the vanishing of these original quotient groups.
The argument retains explicit predecessor and successor index proofs.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v uI

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K : CochainComplex C ℤ} {n : ℤ}

/-- **Exactness annihilates the actual quotient of cocycles from a projective single complex.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom world $v$, an integer complex $K$,
$n\in\mathbb Z$, and a projective object $Q\in C$. If $K$ is exact at $n$, every
$x\in H^n\operatorname{Hom}(Q[0],K)$ is zero. Native single-complex cocycles
are original cycle maps, and projectivity gives the actual incoming primitive.

Source: derived here. -/
lemma projective_fromSingle_quotient_eq_zero (Q : C) [Projective Q]
    (hK : K.ExactAt n)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Q) K n) : x = 0 := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  have hi : (ComplexShape.up ℤ).prev n = n - 1 :=
    (ComplexShape.up ℤ).prev_eq' (by change n - 1 + 1 = n; omega)
  have hk : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)
  have hS : (K.sc' (n - 1) n (n + 1)).Exact :=
    (K.exactAt_iff' (n - 1) n (n + 1) hi hk).1 hK
  apply (CohomologyClass.mk_eq_zero_iff _).2
  apply (Cocycle.fromSingleMk_mem_coboundaries_iff f (zero_add n)
    (n + 1) rfl hf (n - 1) (by omega)).2
  exact hS.projective_cycle_lift f hf

/-- **A separating projective family detects exactness through the native cohomology quotient.**
Fix abelian $C$ with independent object/Hom worlds, an indexed family $P_j$ of
projective objects with native separating object range, integer complex $K$ and
$n\in\mathbb Z$. Then $K$ is exact at $n$ if and only if every original class
$x\in H^n\operatorname{Hom}(P_j[0],K)$ is zero for every $j$.
The reverse direction uses the actual incoming primitive criterion and the native
map to cycles; no homology-comparison isomorphism is assumed.

Source: derived here. -/
lemma exactAt_iff_projective_family_quotients_zero {ι : Type uI} (P : ι → C)
    [∀ j, Projective (P j)] (hP : ObjectProperty.IsSeparating (.ofObj P)) :
    K.ExactAt n ↔ ∀ j,
      ∀ x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P j)) K n, x = 0 := by
  constructor
  · intro hK j x
    exact projective_fromSingle_quotient_eq_zero (P j) hK x
  · intro h
    have hi : (ComplexShape.up ℤ).prev n = n - 1 :=
      (ComplexShape.up ℤ).prev_eq' (by change n - 1 + 1 = n; omega)
    have hk : (ComplexShape.up ℤ).next n = n + 1 :=
      (ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)
    apply (K.exactAt_iff' (n - 1) n (n + 1) hi hk).2
    apply (ShortComplex.exact_iff_projective_family_cycle_lifts P hP _).2
    intro j f hf
    let z := Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf
    have hz := h j (CohomologyClass.mk z)
    apply (Cocycle.fromSingleMk_mem_coboundaries_iff f (zero_add n)
      (n + 1) rfl hf (n - 1) (by omega)).1
    exact (CohomologyClass.mk_eq_zero_iff z).1 hz

/-- **The same projective-source quotients detect the actual native homology object.**
Fix abelian $C$, an indexed separating projective family $P_j$, integer complex
$K$ and $n\in\mathbb Z$. The native object $H^n(K)$ is zero if and only if every
$x\in H^n\operatorname{Hom}(P_j[0],K)$ is zero. Finite projective generating
families are included, and the original native homology object is retained.

Source: derived here. -/
lemma isZero_homology_iff_projective_family_quotients_zero {ι : Type uI} (P : ι → C)
    [∀ j, Projective (P j)] (hP : ObjectProperty.IsSeparating (.ofObj P)) :
    IsZero (K.homology n) ↔ ∀ j,
      ∀ x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P j)) K n, x = 0 :=
  (K.exactAt_iff_isZero_homology n).symm.trans
    (exactAt_iff_projective_family_quotients_zero P hP)

end CochainComplex.HomComplex
