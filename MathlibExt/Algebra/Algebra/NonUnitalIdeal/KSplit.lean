/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Algebra.NonUnitalIdeal
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Exact.Basic

/-!
# Linear decomposition along a split nonunital ideal

Let `I` be a two-sided nonunital subalgebra of a nonunital ring `A` over a commutative ring
`k`. A `k`-linear section `s : A/I → A` of the quotient map `q` determines the projection
`π(a) = a - s(q(a)) ∈ I`.

The maps `a ↦ (π(a), q(a))` and `(x, y) ↦ x + s(y)` are inverse `k`-linear maps, giving `I ×
(A/I) ≃ₗ[k] A`. This decomposition uses the module structure and the section equation.
-/

@[expose] public section

noncomputable section

universe u v

namespace NonUnitalSubalgebra.KSplit

variable {k : Type u} [CommRing k] {A : Type v} [NonUnitalRing A] [Module k A]
  {I : NonUnitalSubalgebra k A} [I.IsTwoSided] (s : I.KSplit)

/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. Denote the ideal component
by $\pi(a)=a-s(q(a))\in I$. Assume $I$ is two-sided. The associated $k$-linear ideal projection is
the map $A\to I$ sending $a$ to $\pi(a)$. -/
def projection : A →ₗ[k] I.toSubmodule :=
  (LinearMap.id - s.sectionMap.comp (Quotient.mkL I)).codRestrict I.toSubmodule (fun a => by
    apply (Submodule.Quotient.mk_eq_zero I.toSubmodule).mp
    change (Quotient.mkL I) (a - s.sectionMap ((Quotient.mkL I) a)) = 0
    rw [map_sub, s.quotient_section, sub_self])

omit [I.IsTwoSided] in
/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. Denote the ideal component
by $\pi(a)=a-s(q(a))\in I$. For every $a\in A$, the value in $A$ of the ideal projection is
$\pi(a)=a-s(q(a))$. -/
@[simp]
theorem projection_val (a : A) :
    (s.projection a : A) = a - s.sectionMap ((Quotient.mkL I) a) := rfl

omit [I.IsTwoSided] in
/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. Denote the ideal component
by $\pi(a)=a-s(q(a))\in I$. For every $x\in I$, the projection of its inclusion in $A$ satisfies
$\pi(x)=x$. -/
@[simp]
theorem projection_subtype (x : I.toSubmodule) : s.projection x.val = x := by
  apply Subtype.ext
  rw [s.projection_val]
  have hx : (Quotient.mkL I) x.val = 0 :=
    (Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr x.property
  rw [hx, map_zero, sub_zero]

omit [I.IsTwoSided] in
/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. Denote the ideal component
by $\pi(a)=a-s(q(a))\in I$. For every $x\in A/I$, the ideal projection kills the section value:
$\pi(s(x))=0$. -/
@[simp]
theorem projection_section (x : I.Quotient) : s.projection (s.sectionMap x) = 0 := by
  apply Subtype.ext
  rw [s.projection_val, s.quotient_section, sub_self]
  rfl

omit [I.IsTwoSided] in
/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. Denote the ideal component
by $\pi(a)=a-s(q(a))\in I$. Every $a\in A$ is reconstructed by $\pi(a)+s(q(a))=a$, with the ideal
component included in $A$. -/
theorem reconstruct (a : A) :
    (s.projection a : A) + s.sectionMap ((Quotient.mkL I) a) = a := by
  rw [s.projection_val, sub_add_cancel]

/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. Denote the ideal component
by $\pi(a)=a-s(q(a))\in I$. Assume $I$ is two-sided. The $k$-linear component map $A\to
I\times(A/I)$ sends $a$ to $(\pi(a),q(a))$. -/
def toProduct : A →ₗ[k] I.toSubmodule × I.Quotient :=
  s.projection.prod (Quotient.mkL I)

/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. Assume $I$ is two-sided. The
$k$-linear reconstruction map $I\times(A/I)\to A$ sends $(x,y)$ to $x+s(y)$, using the inclusion of
$I$ in $A$. -/
def fromProduct : I.toSubmodule × I.Quotient →ₗ[k] A :=
  I.toSubmodule.subtype.comp (LinearMap.fst k I.toSubmodule I.Quotient) +
    s.sectionMap.comp (LinearMap.snd k I.toSubmodule I.Quotient)

omit [I.IsTwoSided] in
/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. For $x\in I$ and $y\in A/I$,
the reconstruction map has value $x+s(y)\in A$. -/
@[simp]
theorem fromProduct_apply (x : I.toSubmodule) (q : I.Quotient) :
    s.fromProduct (x, q) = x.val + s.sectionMap q := rfl

/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. Denote the ideal component
by $\pi(a)=a-s(q(a))\in I$. Assume $I$ is two-sided. The linear decomposition $I\times(A/I)\simeq_k
A$ sends $(x,y)$ to $x+s(y)$; its inverse is $a\mapsto(\pi(a),q(a))$ by `productEquiv_symm_apply`. -/
def productEquiv : (I.toSubmodule × I.Quotient) ≃ₗ[k] A :=
  ((Function.Exact.splitSurjectiveEquiv
    (LinearMap.exact_subtype_mkQ I.toSubmodule) I.toSubmodule.injective_subtype)
      ⟨s.sectionMap, s.section_spec⟩).1.symm

omit [I.IsTwoSided] in
/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. The linear product
equivalence sends $x\in I$ and $y\in A/I$ to $x+s(y)\in A$. -/
@[simp]
theorem productEquiv_apply (x : I.toSubmodule) (q : I.Quotient) :
    s.productEquiv (x, q) = x.val + s.sectionMap q := rfl

omit [I.IsTwoSided] in
/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. Denote the ideal component
by $\pi(a)=a-s(q(a))\in I$. For every $a\in A$, the inverse linear product equivalence has value
$(\pi(a),q(a))$. -/
@[simp]
theorem productEquiv_symm_apply (a : A) :
    s.productEquiv.symm a = (s.projection a, (Quotient.mkL I) a) := by
  apply s.productEquiv.injective
  rw [s.productEquiv.apply_symm_apply, s.productEquiv_apply, s.reconstruct]

end NonUnitalSubalgebra.KSplit
