/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.NonUnitalSubalgebra.TwoSided
public import MathlibExt.Algebra.NonUnitalSubalgebra.Quotient
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Nonunital ideals and quotient homomorphisms

Let `k` be a commutative ring, let `A` be a nonunital ring with a `k`-module structure, and
let `I` be a two-sided nonunital `k`-subalgebra. The inclusion `I → A` and quotient map `q : A
→ A/I` are the native nonunital algebra homomorphisms `NonUnitalSubalgebraClass.subtype` and
`Quotient.mk`. The native facts `Quotient.mk_eq_zero` and `Quotient.mk_surjective` identify
the kernel with `I` and give surjectivity.

A `KSplit` is a `k`-linear section `s : A/I → A` with `q ∘ s = id`. The section is required to
preserve addition and scalars; its multiplication is unrestricted. A homomorphism carrying `I`
into another two-sided subalgebra induces maps on ideals and quotients.
-/

@[expose] public section

noncomputable section

universe u v w

open scoped NonUnitalSubalgebra.Quotient

namespace NonUnitalSubalgebra

variable {k : Type u} [CommRing k] {A : Type v} [NonUnitalRing A] [Module k A]
  (I : NonUnitalSubalgebra k A) [I.IsTwoSided]

/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. A linear quotient
splitting consists of a $k$-linear map $s:A/I\to A$ with $q\circ s=\operatorname{id}_{A/I}$; no
multiplicative equation on $s$ is part of this datum. -/
structure KSplit where
  /-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. The section component is the
map $s:A/I\to A$ assigning a representative to each quotient class. -/
  sectionMap : I.Quotient →ₗ[k] A
  /-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. The section equation is
$q\circ s=\operatorname{id}_{A/I}$ as an equality of $k$-linear maps. -/
  section_spec : (Quotient.mkL I).comp sectionMap = LinearMap.id

namespace KSplit

variable {I} (s : I.KSplit)

omit [I.IsTwoSided] in
/-- Let $k$ be a commutative ring, $A$ a nonunital ring with a $k$-module structure, and $I$ a
nonunital $k$-subalgebra of $A$. Write $q:A\to A/I$ for the linear quotient map. Let $s:A/I\to A$
be a $k$-linear section satisfying $q\circ s=\operatorname{id}_{A/I}$. For each $x\in A/I$, the
quotient of its section value is $q(s(x))=x$. -/
theorem quotient_section (x : I.Quotient) : (Quotient.mkL I) (s.sectionMap x) = x :=
  DFunLike.congr_fun s.section_spec x

end KSplit

section Maps

variable {I} {B : Type w} [NonUnitalRing B] [Module k B]
  (J : NonUnitalSubalgebra k B) [J.IsTwoSided] (f : A →ₙₐ[k] B)
  (hf : ∀ a ∈ I.toSubmodule, f a ∈ J.toSubmodule)

/-- Let $k$ be a commutative ring and $A,B$ nonunital rings with $k$-module structures. Let $I\subseteq
A$ and $J\subseteq B$ be nonunital $k$-subalgebras, and $f:A\to B$ an additive, multiplicative and
$k$-linear map with $f(I)\subseteq J$. Assume both $I$ and $J$ are two-sided. The induced additive,
multiplicative and $k$-linear map $\bar f:A/I\to B/J$ takes the class of $a\in A$ to the class of
$f(a)$. -/
def mapQuotient : I.Quotient →ₙₐ[k] J.Quotient := by
  let F : I.Quotient →ₗ[k] J.Quotient := I.toSubmodule.liftQ
    ((Quotient.mkL J).comp (f : A →ₗ[k] B)) (fun a ha => by
      change (Quotient.mk J) (f a) = 0
      exact (Quotient.mk_eq_zero J (f a)).mpr (hf a ha))
  exact
    { toFun := F
      map_zero' := map_zero _
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => map_smul _ r x
      map_mul' := fun x y => by
        refine _root_.Quotient.inductionOn₂ x y ?_
        intro a b
        change (Quotient.mkL J) (f (a * b)) =
          (Quotient.mkL J) (f a) * (Quotient.mkL J) (f b)
        rw [map_mul f]
        exact map_mul (Quotient.mk J) (f a) (f b) }

/-- Let $k$ be a commutative ring and $A,B$ nonunital rings with $k$-module structures. Let $I\subseteq
A$ and $J\subseteq B$ be nonunital $k$-subalgebras, and $f:A\to B$ an additive, multiplicative and
$k$-linear map with $f(I)\subseteq J$. Assume both $I$ and $J$ are two-sided, and denote their
quotient maps by $q_I,q_J$. For every $a\in A$, the induced quotient map satisfies $\bar
f(q_I(a))=q_J(f(a))$. -/
theorem mapQuotient_quotientMap (a : A) :
    mapQuotient J f hf ((Quotient.mk I) a) = (Quotient.mk J) (f a) := rfl

/-- Let $k$ be a commutative ring and $A,B$ nonunital rings with $k$-module structures. Let $I\subseteq
A$ and $J\subseteq B$ be nonunital $k$-subalgebras, and $f:A\to B$ an additive, multiplicative and
$k$-linear map with $f(I)\subseteq J$. Assume both $I$ and $J$ are two-sided. Restriction of $f$
gives an additive, multiplicative and $k$-linear map $f_I:I\to J$, with $f_I(x)$ having value
$f(x)$ in $B$. -/
def mapIdeal : ↥I →ₙₐ[k] ↥J :=
  NonUnitalAlgHom.codRestrict (f.comp (NonUnitalSubalgebraClass.subtype I)) J
    (fun x => hf x.1 x.2)

omit [I.IsTwoSided] [J.IsTwoSided] in
/-- Let $k$ be a commutative ring and $A,B$ nonunital rings with $k$-module structures. Let $I\subseteq
A$ and $J\subseteq B$ be nonunital $k$-subalgebras, and $f:A\to B$ an additive, multiplicative and
$k$-linear map with $f(I)\subseteq J$. Write $\iota_I:I\to A$ and $\iota_J:J\to B$ for inclusion
and $f_I:I\to J$ for restriction. For every $x\in I$, $\iota_J(f_I(x))=f(\iota_I(x))$.
Two-sidedness is not required here. -/
theorem inclusion_mapIdeal (x : ↥I) :
    NonUnitalSubalgebraClass.subtype J (mapIdeal J f hf x) =
      f (NonUnitalSubalgebraClass.subtype I x) := rfl

end Maps

end NonUnitalSubalgebra
