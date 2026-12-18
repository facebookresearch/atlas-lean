/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ShortExactSectionCriterion
public import MathlibExtTest.CategoryTheory.Abelian.DualNumberNativeScalarRestrictionSequence
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# An exact faithful nonfull native scalar restriction kills a genuine extension class

The original dual-number module sequence is nonsplit and its scalar-restricted
sequence has an actual section. The native Ext class criterion and native
mapExactFunctor_extClass characteristic therefore give a nonzero degree-one
class killed by exact faithful scalar restriction. This is a concrete failure
of Ext-class reflection; it makes no claim that faithfulness suffices to
descend the scalar-restricted section.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.DualNumberFaithfulNativeExtClassLoss

open MathlibExtTest.DualNumberNativeScalarRestrictionSequence

private instance : scalarRestriction.Additive := by infer_instance
private instance : scalarRestriction.Faithful := by infer_instance
private instance : PreservesFiniteLimits scalarRestriction := by infer_instance
private instance : PreservesFiniteColimits scalarRestriction := by infer_instance

/-- **The actual original dual-number module extension class is nonzero.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient module $M=k$, free $P=R$,
and original $S=(M\to^iP\to^pM)$ with $i(m)=(0,m)$ and $p(a,b)=a$.
The native class $[S]\in\operatorname{Ext}^{1}_R(M,M)$ is nonzero.
The native class-vanishing criterion would otherwise yield an actual original
section of $p$, contradicting the nilpotent-coordinate obstruction.

Source: derived here. -/
lemma original_extClass_ne_zero :
    (originalSequence_shortExact.extClass : Abelian.Ext.{0} M M 1) ≠ 0 := by
  intro hz
  exact original_projection_no_section
    ((ShortComplex.ShortExact.extClass_eq_zero_iff_exists_section
      originalSequence_shortExact).1 hz)

/-- **The actual exact faithful scalar restriction kills the original nonzero class.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, quotient module $M=k$ and original
$S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$, let the native exact faithful
$F=\operatorname{restrictScalars}(k\to R)$ be the original scalar restriction.
Its native map satisfies $\operatorname{Ext}(F)([S])=0$ in
$\operatorname{Ext}^{1}_k(FM,FM)$. The native extension-class characteristic
identifies this image with the actual mapped short exact sequence's class;
the displayed $k$-linear section $m\mapsto(m,0)$ forces that class to vanish.
No expected Ext isomorphism, fullness or mapped projectivity is assumed.

Source: derived here. -/
lemma scalarRestriction_extClass_zero :
    ((originalSequence_shortExact.extClass : Abelian.Ext.{0} M M 1).mapExactFunctor
      scalarRestriction : Abelian.Ext.{0} (scalarRestriction.obj M)
        (scalarRestriction.obj M) 1) = 0 := by
  rw [Abelian.Ext.mapExactFunctor_extClass]
  exact (ShortComplex.ShortExact.extClass_eq_zero_iff_exists_section
    (originalSequence_shortExact.map_of_exact scalarRestriction)).2
      ⟨restrictedSection, restrictedSection_projection⟩

/-- **The native degree-one Ext map of an actual exact faithful nonfull functor is not injective.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient module $M=k$, actual
original nonsplit sequence $S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$ and
native $F=\operatorname{restrictScalars}(k\to R)$.
The canonical additive map $\operatorname{Ext}^{1}_R(M,M)\to
\operatorname{Ext}^{1}_k(FM,FM)$ is not injective: its actual nonzero input
$[S]$ maps to zero. The functor's exactness and faithfulness are earned native
properties, and nonfullness follows from the explicit section that does not descend.

Source: derived here. -/
lemma scalarRestriction_mapExtAddHom_not_injective :
    ¬ Function.Injective ((scalarRestriction.mapExtAddHom M M 1) :
      Abelian.Ext.{0} M M 1 →+ Abelian.Ext.{0} (scalarRestriction.obj M)
        (scalarRestriction.obj M) 1) := by
  intro h
  apply original_extClass_ne_zero
  apply h
  simpa only [Functor.mapExtAddHom_apply, Abelian.Ext.mapExactFunctor_zero] using
    scalarRestriction_extClass_zero

end MathlibExtTest.DualNumberFaithfulNativeExtClassLoss
