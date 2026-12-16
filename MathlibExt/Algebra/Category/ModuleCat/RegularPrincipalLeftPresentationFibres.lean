/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationFibres
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementLeftExtNaturality

/-!
**Regular Principal Left Presentation Fibres.**

Let $R$ be a ring and let $D_a=R/Ra$, $D_b=R/Rb$ be left $R$-modules. Scalars $r,s$ with $rb=as$
define $q^L_{r,s}:D_a\to D_b$. Fibre variables $k,e$ are elements of $R$. On representatives,
$q^L_{r,s}([x])=[xs]$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

/--
**Left Quotient Map exists.**

Let $R$ be a ring and let $D_a=R/Ra$, $D_b=R/Rb$ be left $R$-modules. Scalars $r,s$ with $rb=as$
define $q^L_{r,s}:D_a\to D_b$. Fibre variables $k,e$ are elements of $R$. On representatives,
$q^L_{r,s}([x])=[xs]$.

Every left-linear $h:D_a\to D_b$ has scalar parameters $r,s$ with $rb=as$ and $q^L_{r,s}=h$.

Source: derived here.
-/
theorem leftQuotientMap_exists (a b : R)
    (f : leftQuotient.{u, v} R a ⟶ leftQuotient.{u, v} R b) :
    ∃ (r s : R) (h : r * b = a * s), leftQuotientMap.{u, v} R a b r s h = f := by
  let F := (leftOppositeEquivalence.{u, v} R).functor
  let g := F.preimage f
  obtain ⟨r, s, h, hg⟩ := principalQuotientMap_exists.{u, v} Rᵐᵒᵖ (op a) (op b) g
  have hl : r.unop * b = a * s.unop := by
    simpa only [unop_mul, unop_op] using (congrArg unop h).symm
  refine ⟨r.unop, s.unop, hl, ?_⟩
  change F.map (principalQuotientMap Rᵐᵒᵖ (op a) (op b) (op r.unop) (op s.unop) _) = f
  simp only [op_unop]
  rw [hg, Functor.map_preimage]

/--
**Left Quotient Map eq iff fibre parameters.**

Let $R$ be a ring and let $D_a=R/Ra$, $D_b=R/Rb$ be left $R$-modules. Scalars $r,s$ with $rb=as$
define $q^L_{r,s}:D_a\to D_b$. Fibre variables $k,e$ are elements of $R$. On representatives,
$q^L_{r,s}([x])=[xs]$.

Equality of two left quotient maps is equivalent to $eb=0$, $r'=r+ak+e$, $s'=s+kb$ for some
$k,e\in R$.

Source: derived here.
-/
theorem leftQuotientMap_eq_iff_fibre_parameters (a b r s r' s' : R)
    (h : r * b = a * s) (h' : r' * b = a * s') :
    leftQuotientMap.{u, v} R a b r s h = leftQuotientMap.{u, v} R a b r' s' h' ↔
      ∃ k e : R, e * b = 0 ∧ r' = r + a * k + e ∧ s' = s + k * b := by
  constructor
  · intro hq
    have hqo : principalQuotientMap Rᵐᵒᵖ (op a) (op b) (op r) (op s)
        (leftPresentation_op_condition R a b r s h).symm =
      principalQuotientMap Rᵐᵒᵖ (op a) (op b) (op r') (op s')
        (leftPresentation_op_condition R a b r' s' h').symm :=
      (leftOppositeEquivalence.{u, v} R).functor.map_injective hq
    obtain ⟨k, e, he, hr, hs⟩ := principalQuotientMap_fibre_parameters Rᵐᵒᵖ
      (op a) (op b) (op r) (op s) (op r') (op s')
      (leftPresentation_op_condition R a b r s h).symm
      (leftPresentation_op_condition R a b r' s' h').symm hqo
    refine ⟨k.unop, e.unop, ?_, ?_, ?_⟩
    · simpa only [unop_mul, unop_op, unop_zero] using congrArg unop he
    · simpa only [unop_add, unop_mul, unop_op] using congrArg unop hr
    · simpa only [unop_add, unop_mul, unop_op] using congrArg unop hs
  · rintro ⟨k, e, he, hr, hs⟩
    have heo : op b * op e = 0 := by
      simpa only [op_mul, op_zero] using congrArg op he
    have hro : op r' = op r + op k * op a + op e := by
      simpa only [op_add, op_mul] using congrArg op hr
    have hso : op s' = op s + op b * op k := by
      simpa only [op_add, op_mul] using congrArg op hs
    have hqo := (principalQuotientMap_eq_iff_fibre_parameters Rᵐᵒᵖ
      (op a) (op b) (op r) (op s) (op r') (op s')
      (leftPresentation_op_condition R a b r s h).symm
      (leftPresentation_op_condition R a b r' s' h').symm).2 ⟨op k, op e, heo, hro, hso⟩
    exact congrArg (leftOppositeEquivalence.{u, v} R).functor.map hqo

/--
**Left Quotient Map eq iff null parameters.**

Let $R$ be a ring and let $D_a=R/Ra$, $D_b=R/Rb$ be left $R$-modules. Scalars $r,s$ with $rb=as$
define $q^L_{r,s}:D_a\to D_b$. Fibre variables $k,e$ are elements of $R$. On representatives,
$q^L_{r,s}([x])=[xs]$.

If $b$ is right-regular, equality is equivalent to $r'=r+ak$, $s'=s+kb$ for some $k\in R$.

Source: derived here.
-/
theorem leftQuotientMap_eq_iff_null_parameters (a b r s r' s' : R)
    (h : r * b = a * s) (h' : r' * b = a * s') (hb : IsRightRegular b) :
    leftQuotientMap.{u, v} R a b r s h = leftQuotientMap.{u, v} R a b r' s' h' ↔
      ∃ k : R, r' = r + a * k ∧ s' = s + k * b := by
  constructor
  · intro hq
    obtain ⟨k, e, he, hr, hs⟩ :=
      (leftQuotientMap_eq_iff_fibre_parameters R a b r s r' s' h h').1 hq
    have he0 : e = 0 := hb (by rw [he, zero_mul])
    exact ⟨k, by simpa only [he0, add_zero] using hr, hs⟩
  · rintro ⟨k, hr, hs⟩
    exact (leftQuotientMap_eq_iff_fibre_parameters R a b r s r' s' h h').2
      ⟨k, 0, zero_mul _, by simpa only [add_zero] using hr, hs⟩

/--
**Left Presentation fibre condition.**

Let $R$ be a ring and let $D_a=R/Ra$, $D_b=R/Rb$ be left $R$-modules. Scalars $r,s$ with $rb=as$
define $q^L_{r,s}:D_a\to D_b$. Fibre variables $k,e$ are elements of $R$. On representatives,
$q^L_{r,s}([x])=[xs]$.

If $rb=as$ and $eb=0$, then $(r+ak+e)b=a(s+kb)$.

Source: derived here.
-/
theorem leftPresentation_fibre_condition (a b r s k e : R)
    (h : r * b = a * s) (he : e * b = 0) :
    (r + a * k + e) * b = a * (s + k * b) := by
  rw [add_mul, add_mul, mul_add, mul_assoc, h, he, add_zero]

/--
**Left Quotient Map fibre shift.**

Let $R$ be a ring and let $D_a=R/Ra$, $D_b=R/Rb$ be left $R$-modules. Scalars $r,s$ with $rb=as$
define $q^L_{r,s}:D_a\to D_b$. Fibre variables $k,e$ are elements of $R$. On representatives,
$q^L_{r,s}([x])=[xs]$.

If $rb=as$ and $eb=0$, then $q^L_{r+ak+e,s+kb}=q^L_{r,s}$.

Source: derived here.
-/
theorem leftQuotientMap_fibre_shift (a b r s k e : R)
    (h : r * b = a * s) (he : e * b = 0) :
    leftQuotientMap.{u, v} R a b (r + a * k + e) (s + k * b)
        (leftPresentation_fibre_condition R a b r s k e h he) =
      leftQuotientMap.{u, v} R a b r s h := by
  exact ((leftQuotientMap_eq_iff_fibre_parameters R a b r s
    (r + a * k + e) (s + k * b) h
    (leftPresentation_fibre_condition R a b r s k e h he)).2 ⟨k, e, he, rfl, rfl⟩).symm

variable (M : ModuleCat.{max u v} R)

/--
**Left Quotient Ext One Pullback fibre.**

Let $R$ be a ring and let $D_a=R/Ra$, $D_b=R/Rb$ be left $R$-modules. Scalars $r,s$ with $rb=as$
define $q^L_{r,s}:D_a\to D_b$. Fibre variables $k,e$ are elements of $R$. Assume $r'b=as'$,
$eb=0$, $r'=r+ak+e$ and $s'=s+kb$. On representatives, $q^L_{r,s}([x])=[xs]$.

For a left $R$-module $M$ and the left fibre conditions, the two pullbacks on
$\operatorname{Ext}_R^1(-,M)$ agree.

Source: derived here.
-/
theorem leftQuotientExtOnePullback_fibre (a b r s r' s' k e : R)
    (h : r * b = a * s) (h' : r' * b = a * s')
    (he : e * b = 0) (hr : r' = r + a * k + e) (hs : s' = s + k * b) :
    leftQuotientExtOnePullback.{u, v} R M a b r s h =
      leftQuotientExtOnePullback.{u, v} R M a b r' s' h' := by
  dsimp only [leftQuotientExtOnePullback]
  rw [(leftQuotientMap_eq_iff_fibre_parameters R a b r s r' s' h h').2
    ⟨k, e, he, hr, hs⟩]

end ModuleCat.RegularElement
