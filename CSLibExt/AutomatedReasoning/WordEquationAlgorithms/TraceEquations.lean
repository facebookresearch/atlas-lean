/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Algebra.Star.MonoidHom
public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Trace equations with recognizable constraints

A resource alphabet $(\Gamma, \rho)$ is a finite alphabet $\Gamma$ with a map
$\rho : \Gamma \to 2^{\mathcal{R}}$ into the subsets of a finite set $\mathcal{R}$ of resources. Its
resource monoid $M(\Gamma, \rho) = \Gamma^* / \{ ab = ba : \rho(a) \cap \rho(b) = \emptyset \}$ is a
free partially commutative monoid: distinct letters commute exactly when they share no resource. An
involution $a \mapsto \bar{a}$ of $\Gamma$ with $\rho(\bar{a}) = \rho(a)$ induces an involution of
$M(\Gamma, \rho)$. A trace equation is a word equation $(U, V)$ over $\Gamma = A \cup \mathcal{X}$,
with constants $A$ and variables $\mathcal{X}$, read in $M(\Gamma, \rho)$; a recognizable constraint
is a morphism $\mu : M(\Gamma, \rho) \to N$ of monoids with involution to a finite monoid $N$ with
involution; and a solution is a morphism $\sigma : M(A \cup \mathcal{X}, \rho) \to M(A, \rho)$ of
monoids with involution that fixes the constants, with $\sigma(U) = \sigma(V)$ and
$\mu(\sigma(X)) = \mu(X)$ for every variable $X$.

## Main definitions

* `ResourceMonoid`, `ResourceMonoid.proj`: the resource monoid $M(\Gamma, \rho)$ and the
  projection $\pi : \Gamma^* \to M(\Gamma, \rho)$.
* `ResourceInvolution`, `TraceMonoid`: an involution of $\Gamma$ that keeps resources, and
  $M(\Gamma, \rho)$ with the involution it induces, the instance `TraceMonoid.instStarMul`.
  Morphisms of monoids with involution are Mathlib's star monoid morphisms `→⋆*`;
  `TraceMonoid.lift` builds them from the images of the letters.
* `ResourceInvolution.sum`, `TraceMonoid.inclConst`: the involution of $A \cup \mathcal{X}$ (the
  sum `A ⊕ X`) made of involutions of the constants and of the variables, and the morphism
  $M(A, \rho) \to M(A \cup \mathcal{X}, \rho)$ through which $\mu(\sigma(X))$ is read.
* `Constraint`, `IsSolution`, `inputSize`: constraints, solutions of $(U, V, \mu)$ over
  $M(A, \rho)$, and the input size $n = |UV| + |\Gamma|$.

## Main results

* `ResourceMonoid.commute_proj_of_iff_inter_eq_empty`: distinct letters commute in
  $M(\Gamma, \rho)$ exactly when they share no resource.
* `ResourceMonoid.proj_bijective_of_forall_mem`: when one resource is shared by all letters,
  $\pi$ is bijective, so $M(\Gamma, \rho) = \Gamma^*$.
* `TraceMonoid.inclConst_injective`: the morphism $M(A, \rho) \to M(A \cup \mathcal{X}, \rho)$
  induced by the inclusion of the constants is injective.

## Conventions

These are the conventions of the conference version of the source: a letter may have no resource,
a solution is any morphism of monoids with involution that fixes the constants, every finite monoid
with involution may carry a constraint, and the input size is $|UV| + |\Gamma|$. The source's bounds
on how the elements and the operations of $N$ are represented concern the input of its algorithm
and are not part of `Constraint`.

## Implementation notes

`ResourceMonoid ρ` is reducible to Mathlib's `PresentedMonoid (CommutationRel ρ)`, whose API it
inherits. `TraceMonoid ι` is a type synonym of it that carries the involution induced by `ι` as its
`StarMul` instance, so that the instance is not attached to `ResourceMonoid ρ` itself. The
finiteness of $\Gamma$, $\mathcal{R}$ and $N$, which a resource alphabet and a constraint require,
is kept as instance arguments of the definitions; where a definition does not use it, the argument
is named with a leading `_` and its docstring says so.

## References

* Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially
  Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016),
  https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2 ("Main result").
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.TraceEquations

open Cslib.AutomatedReasoning.StringConstraints (WordEq)

/-! ### Resource monoids -/

/-- **Partial commutation relations of a resource map.** For a map
$\rho : \Gamma \to 2^{\mathcal{R}}$, two words $u, v \in \Gamma^*$ are related when $u = ab$ and
$v = ba$ for letters $a, b \in \Gamma$ with $\rho(a) \cap \rho(b) = \emptyset$. These are the
defining relations $ab = ba$ of the resource monoid.

Source: Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially
Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016),
https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2 ("Main result"). -/
def CommutationRel {Γ R : Type*} (ρ : Γ → Set R) (u v : FreeMonoid Γ) : Prop :=
  ∃ a b : Γ, ρ a ∩ ρ b = ∅ ∧ u = .of a * .of b ∧ v = .of b * .of a

/-- **Resource monoid.** For a resource alphabet $(\Gamma, \rho)$, that is, a finite alphabet
$\Gamma$ with a map $\rho : \Gamma \to 2^{\mathcal{R}}$ into the subsets of a finite set
$\mathcal{R}$ of resources, the resource monoid
$M(\Gamma, \rho) = \Gamma^* / \{ ab = ba : \rho(a) \cap \rho(b) = \emptyset \}$ is the quotient of
the free monoid $\Gamma^*$ by the congruence generated by the relations $ab = ba$ for letters
$a, b \in \Gamma$ with $\rho(a) \cap \rho(b) = \emptyset$. Its elements are traces. A letter may
have no resource, $\rho(a) = \emptyset$. The construction does not use the finiteness of $\Gamma$
and $\mathcal{R}$, which the source requires of a resource alphabet.

Source: Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially
Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016),
https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2 ("Main result"). -/
abbrev ResourceMonoid {Γ R : Type*} [_hΓ : Finite Γ] [_hR : Finite R] (ρ : Γ → Set R) : Type _ :=
  PresentedMonoid (CommutationRel ρ)

/-- **Projection onto traces.** For a resource alphabet $(\Gamma, \rho)$, with $\Gamma$ and
$\mathcal{R}$ finite, the projection $\pi : \Gamma^* \to M(\Gamma, \rho)$ is the monoid morphism
that sends each word to its trace, its class in the quotient $M(\Gamma, \rho)$.

Source: Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially
Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016),
https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2 ("Main result"). -/
def ResourceMonoid.proj {Γ R : Type*} [Finite Γ] [Finite R] (ρ : Γ → Set R) :
    FreeMonoid Γ →* ResourceMonoid ρ :=
  PresentedMonoid.mk (CommutationRel ρ)

/-- **Distinct letters commute exactly when they share no resource.** For a resource alphabet
$(\Gamma, \rho)$, with $\Gamma$ and $\mathcal{R}$ finite, the projection
$\pi : \Gamma^* \to M(\Gamma, \rho)$ onto its resource monoid, and distinct letters $a \neq b$ of
$\Gamma$, the traces of $a$ and $b$ commute, $\pi(a)\pi(b) = \pi(b)\pi(a)$, if and only if
$\rho(a) \cap \rho(b) = \emptyset$.

Source: Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially
Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016),
https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2 ("Main result"). -/
theorem ResourceMonoid.commute_proj_of_iff_inter_eq_empty {Γ R : Type*} [Finite Γ] [Finite R]
    (ρ : Γ → Set R) {a b : Γ} (hab : a ≠ b) :
    Commute (proj ρ (.of a)) (proj ρ (.of b)) ↔ ρ a ∩ ρ b = ∅ := by
  classical
  refine ⟨fun h => ?_, fun h => PresentedMonoid.mk_eq_mk_of_rel ⟨a, b, h, rfl, rfl⟩⟩
  by_contra hne
  -- Erasing every letter other than `a` and `b` respects the defining relations.
  let f : Γ → FreeMonoid Γ := fun c => if c = a ∨ c = b then .of c else 1
  have hf : ∀ u v, CommutationRel ρ u v → FreeMonoid.lift f u = FreeMonoid.lift f v := by
    rintro _ _ ⟨c, d, hcd, rfl, rfl⟩
    simp only [map_mul, FreeMonoid.lift_eval_of]
    by_cases hc : c = a ∨ c = b
    · by_cases hd : d = a ∨ d = b
      · by_cases hcd' : c = d
        · rw [hcd']
        · refine absurd ?_ hne
          rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
          · exact absurd rfl hcd'
          · exact hcd
          · rwa [Set.inter_comm]
          · exact absurd rfl hcd'
      · simp [f, hd]
    · simp [f, hc]
  have hfc : ∀ c, c = a ∨ c = b → PresentedMonoid.lift f hf (proj ρ (.of c)) = .of c := by
    intro c hc
    change f c = FreeMonoid.of c
    exact ite_eq_left hc
  have key := congrArg (PresentedMonoid.lift f hf) h.eq
  rw [map_mul, map_mul, hfc a (.inl rfl), hfc b (.inr rfl)] at key
  have hlist := congrArg FreeMonoid.toList key
  rw [FreeMonoid.toList_of_mul, FreeMonoid.toList_of_mul, FreeMonoid.toList_of,
    FreeMonoid.toList_of] at hlist
  exact hab (List.cons.inj hlist).1

/-- **A resource shared by all letters gives the free monoid.** For a resource alphabet
$(\Gamma, \rho)$, with $\Gamma$ and $\mathcal{R}$ finite, and a resource $r \in \mathcal{R}$ with
$r \in \rho(a)$ for every letter $a$ of $\Gamma$, for instance a single resource,
$\mathcal{R} = \{r\}$, shared by all letters, the projection $\pi : \Gamma^* \to M(\Gamma, \rho)$
onto the resource monoid is bijective: $M(\Gamma, \rho) = \Gamma^*$.

Source: derived here from the definition of the resource monoid in Volker Diekert, Artur Jeż,
Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP
2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2
("Main result"). -/
theorem ResourceMonoid.proj_bijective_of_forall_mem {Γ R : Type*} [Finite Γ] [Finite R]
    (ρ : Γ → Set R) (r : R) (hr : ∀ a, r ∈ ρ a) : Function.Bijective (proj ρ) := by
  refine ⟨fun u v h => ?_, PresentedMonoid.surjective_mk⟩
  have h' : ConGen.Rel (CommutationRel ρ) u v := PresentedMonoid.mk_eq_mk_iff.1 h
  clear h
  induction h' with
  | of x y hxy =>
    obtain ⟨a, b, hab, -, -⟩ := hxy
    exact absurd hab (Set.nonempty_iff_ne_empty.1 ⟨r, hr a, hr b⟩)
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | mul _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-! ### Involutions -/

/-- **Involution of a resource alphabet.** For a map $\rho : \Gamma \to 2^{\mathcal{R}}$, an
involution $a \mapsto \bar{a}$ of $\Gamma$ that keeps resources: a map $\Gamma \to \Gamma$ with
$\bar{\bar{a}} = a$ and $\rho(\bar{a}) = \rho(a)$ for every letter $a$.

Source: Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially
Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016),
https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2 ("Main result"). -/
structure ResourceInvolution {Γ R : Type*} (ρ : Γ → Set R) where
  /-- The involution $a \mapsto \bar{a}$ of the letters. -/
  toFun : Γ → Γ
  /-- $\bar{\bar{a}} = a$ for every letter $a$. -/
  involutive : Function.Involutive toFun
  /-- $\rho(\bar{a}) = \rho(a)$ for every letter $a$. -/
  resources_toFun : ∀ a, ρ (toFun a) = ρ a

theorem ResourceInvolution.lift_eq_of_commutationRel {Γ R : Type*} [Finite Γ] [Finite R]
    {ρ : Γ → Set R} (ι : ResourceInvolution ρ) (u v : FreeMonoid Γ)
    (h : CommutationRel ρ u v) :
    FreeMonoid.lift (fun a => MulOpposite.op (ResourceMonoid.proj ρ (.of (ι.toFun a)))) u =
      FreeMonoid.lift (fun a => MulOpposite.op (ResourceMonoid.proj ρ (.of (ι.toFun a)))) v := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := h
  simp only [map_mul, FreeMonoid.lift_eval_of, ← MulOpposite.op_mul]
  congr 1
  refine PresentedMonoid.mk_eq_mk_of_rel ⟨ι.toFun b, ι.toFun a, ?_, rfl, rfl⟩
  rw [ι.resources_toFun, ι.resources_toFun, Set.inter_comm, hab]

/-- **Reversal with barred letters.** For a resource alphabet $(\Gamma, \rho)$, with $\Gamma$ and
$\mathcal{R}$ finite, and an involution $a \mapsto \bar{a}$ of $\Gamma$ with
$\rho(\bar{a}) = \rho(a)$, the monoid morphism $M(\Gamma, \rho) \to M(\Gamma, \rho)^{\mathrm{op}}$
from the resource monoid to its opposite that sends the trace of each letter $a$ to the trace of
$\bar{a}$. It sends the trace of $a_1 \cdots a_n$ to the trace of $\bar{a}_n \cdots \bar{a}_1$,
read in the opposite monoid. -/
def ResourceInvolution.rev {Γ R : Type*} [Finite Γ] [Finite R] {ρ : Γ → Set R}
    (ι : ResourceInvolution ρ) : ResourceMonoid ρ →* (ResourceMonoid ρ)ᵐᵒᵖ :=
  PresentedMonoid.lift (fun a => MulOpposite.op (ResourceMonoid.proj ρ (.of (ι.toFun a))))
    ι.lift_eq_of_commutationRel

@[simp]
theorem ResourceInvolution.rev_proj_of {Γ R : Type*} [Finite Γ] [Finite R] {ρ : Γ → Set R}
    (ι : ResourceInvolution ρ) (a : Γ) :
    ι.rev (ResourceMonoid.proj ρ (.of a)) =
      MulOpposite.op (ResourceMonoid.proj ρ (.of (ι.toFun a))) :=
  rfl

theorem ResourceInvolution.unop_rev_unop_rev {Γ R : Type*} [Finite Γ] [Finite R]
    {ρ : Γ → Set R} (ι : ResourceInvolution ρ) (x : ResourceMonoid ρ) :
    (ι.rev (ι.rev x).unop).unop = x := by
  induction x using PresentedMonoid.inductionOn with
  | h w =>
    change (ι.rev (ι.rev (ResourceMonoid.proj ρ w)).unop).unop = ResourceMonoid.proj ρ w
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul a w ih =>
      rw [map_mul, map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul, ih,
        ι.rev_proj_of, MulOpposite.unop_op, ι.rev_proj_of, MulOpposite.unop_op, ι.involutive]

theorem ResourceInvolution.unop_rev_mul {Γ R : Type*} [Finite Γ] [Finite R] {ρ : Γ → Set R}
    (ι : ResourceInvolution ρ) (x y : ResourceMonoid ρ) :
    (ι.rev (x * y)).unop = (ι.rev y).unop * (ι.rev x).unop := by
  rw [map_mul, MulOpposite.unop_mul]

/-- **Resource monoid with involution.** For a resource alphabet $(\Gamma, \rho)$, with $\Gamma$ and
$\mathcal{R}$ finite, and an involution $a \mapsto \bar{a}$ of $\Gamma$ with
$\rho(\bar{a}) = \rho(a)$: the resource monoid $M(\Gamma, \rho)$ together with the involution
$x \mapsto \bar{x}$ that the involution of $\Gamma$ induces, which sends the trace of
$a_1 \cdots a_n$ to the trace of $\bar{a}_n \cdots \bar{a}_1$. It satisfies $\bar{\bar{x}} = x$,
so it is a bijection, and $\overline{xy} = \bar{y}\,\bar{x}$. This is the free partially
commutative monoid with involution in which trace equations are read.

Source: Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially
Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016),
https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2 ("Main result"). -/
def TraceMonoid {Γ R : Type*} [Finite Γ] [Finite R] {ρ : Γ → Set R}
    (_ι : ResourceInvolution ρ) : Type _ :=
  ResourceMonoid ρ

/-- The monoid structure of the resource monoid. -/
instance TraceMonoid.instMonoid {Γ R : Type*} [Finite Γ] [Finite R] {ρ : Γ → Set R}
    (ι : ResourceInvolution ρ) : Monoid (TraceMonoid ι) :=
  inferInstanceAs (Monoid (ResourceMonoid ρ))

/-- The involution of the resource monoid induced by the involution of the letters: the image of
`x` under the reversal with barred letters. -/
instance TraceMonoid.instStarMul {Γ R : Type*} [Finite Γ] [Finite R] {ρ : Γ → Set R}
    (ι : ResourceInvolution ρ) : StarMul (TraceMonoid ι) where
  star x := (ι.rev x).unop
  star_involutive := ι.unop_rev_unop_rev
  star_mul := ι.unop_rev_mul

/-- **Projection onto traces, with involution.** For a resource alphabet $(\Gamma, \rho)$, with
$\Gamma$ and $\mathcal{R}$ finite, and an involution of $\Gamma$ that keeps resources, the
projection $\pi : \Gamma^* \to M(\Gamma, \rho)$ into the resource monoid with the induced
involution: the monoid morphism that sends each word to its trace.

Source: Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially
Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016),
https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2 ("Main result"). -/
def TraceMonoid.proj {Γ R : Type*} [Finite Γ] [Finite R] {ρ : Γ → Set R}
    (ι : ResourceInvolution ρ) : FreeMonoid Γ →* TraceMonoid ι :=
  ResourceMonoid.proj ρ

/-- **The involution of traces is induced by the involution of letters.** For a resource alphabet
$(\Gamma, \rho)$, with $\Gamma$ and $\mathcal{R}$ finite, and an involution $a \mapsto \bar{a}$ of
$\Gamma$ with $\rho(\bar{a}) = \rho(a)$, the involution that it induces on the resource monoid
$M(\Gamma, \rho)$ sends the trace of each letter $a$ to the trace of $\bar{a}$:
$\overline{\pi(a)} = \pi(\bar{a})$ for the projection $\pi : \Gamma^* \to M(\Gamma, \rho)$. -/
@[simp]
theorem TraceMonoid.star_proj_of {Γ R : Type*} [Finite Γ] [Finite R] {ρ : Γ → Set R}
    (ι : ResourceInvolution ρ) (a : Γ) :
    star (TraceMonoid.proj ι (.of a)) = TraceMonoid.proj ι (.of (ι.toFun a)) :=
  rfl

theorem TraceMonoid.lift_eq_of_commutationRel {Γ R M : Type*} [Monoid M] {ρ : Γ → Set R}
    (f : Γ → M) (hf : ∀ a b, ρ a ∩ ρ b = ∅ → f a * f b = f b * f a) (u v : FreeMonoid Γ)
    (h : CommutationRel ρ u v) : FreeMonoid.lift f u = FreeMonoid.lift f v := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := h
  simpa only [map_mul, FreeMonoid.lift_eval_of] using hf a b hab

theorem TraceMonoid.lift_star {Γ R M : Type*} [Finite Γ] [Finite R] [Monoid M] [StarMul M]
    {ρ : Γ → Set R} (ι : ResourceInvolution ρ) (f : Γ → M)
    (hf : ∀ a b, ρ a ∩ ρ b = ∅ → f a * f b = f b * f a)
    (hstar : ∀ a, f (ι.toFun a) = star (f a)) (x : ResourceMonoid ρ) :
    PresentedMonoid.lift f (TraceMonoid.lift_eq_of_commutationRel f hf) (ι.rev x).unop =
      star (PresentedMonoid.lift f (TraceMonoid.lift_eq_of_commutationRel f hf) x) := by
  induction x using PresentedMonoid.inductionOn with
  | h w =>
    change PresentedMonoid.lift f _ (ι.rev (ResourceMonoid.proj ρ w)).unop =
      star (PresentedMonoid.lift f _ (ResourceMonoid.proj ρ w))
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul a w ih =>
      simp only [map_mul, MulOpposite.unop_mul, star_mul, ι.rev_proj_of, MulOpposite.unop_op, ih]
      change star _ * f (ι.toFun a) = star _ * star (f a)
      rw [hstar]

/-- **Morphisms out of a resource monoid with involution.** For a resource alphabet
$(\Gamma, \rho)$, with $\Gamma$ and $\mathcal{R}$ finite, an involution $a \mapsto \bar{a}$ of
$\Gamma$ with $\rho(\bar{a}) = \rho(a)$, a monoid $M$ with involution and a map
$f : \Gamma \to M$ such that $f(a) f(b) = f(b) f(a)$ whenever $\rho(a) \cap \rho(b) = \emptyset$
and $f(\bar{a}) = \overline{f(a)}$ for every letter $a$: the morphism of monoids with involution
$M(\Gamma, \rho) \to M$, from the resource monoid with the involution induced by
$a \mapsto \bar{a}$, that sends the trace of each letter $a$ to $f(a)$. -/
def TraceMonoid.lift {Γ R M : Type*} [Finite Γ] [Finite R] [Monoid M] [StarMul M]
    {ρ : Γ → Set R} (ι : ResourceInvolution ρ) (f : Γ → M)
    (hf : ∀ a b, ρ a ∩ ρ b = ∅ → f a * f b = f b * f a)
    (hstar : ∀ a, f (ι.toFun a) = star (f a)) : TraceMonoid ι →⋆* M where
  toMonoidHom := PresentedMonoid.lift f (TraceMonoid.lift_eq_of_commutationRel f hf)
  map_star' := TraceMonoid.lift_star ι f hf hstar

@[simp]
theorem TraceMonoid.lift_proj_of {Γ R M : Type*} [Finite Γ] [Finite R] [Monoid M] [StarMul M]
    {ρ : Γ → Set R} (ι : ResourceInvolution ρ) (f : Γ → M)
    (hf : ∀ a b, ρ a ∩ ρ b = ∅ → f a * f b = f b * f a)
    (hstar : ∀ a, f (ι.toFun a) = star (f a)) (a : Γ) :
    TraceMonoid.lift ι f hf hstar (TraceMonoid.proj ι (.of a)) = f a :=
  rfl

/-! ### Constants and variables -/

theorem ResourceInvolution.sum_map_involutive {A X R : Type*} {ρ : A ⊕ X → Set R}
    (ιA : ResourceInvolution (ρ ∘ Sum.inl)) (ιX : ResourceInvolution (ρ ∘ Sum.inr)) :
    Function.Involutive (Sum.map ιA.toFun ιX.toFun) := by
  rintro (a | x)
  · simp [ιA.involutive a]
  · simp [ιX.involutive x]

theorem ResourceInvolution.resources_sum_map {A X R : Type*} {ρ : A ⊕ X → Set R}
    (ιA : ResourceInvolution (ρ ∘ Sum.inl)) (ιX : ResourceInvolution (ρ ∘ Sum.inr))
    (g : A ⊕ X) : ρ (Sum.map ιA.toFun ιX.toFun g) = ρ g := by
  rcases g with a | x
  · exact ιA.resources_toFun a
  · exact ιX.resources_toFun x

/-- **Involution of constants and variables.** For $\Gamma = A \cup \mathcal{X}$ partitioned into
constants $A$ and variables $\mathcal{X}$ and a map $\rho : \Gamma \to 2^{\mathcal{R}}$, involutions
of $A$ and of $\mathcal{X}$ that keep resources combine into the involution $a \mapsto \bar{a}$ of
$\Gamma$ that agrees with them on $A$ and on $\mathcal{X}$. It keeps resources,
$\rho(\bar{a}) = \rho(a)$, and $A$ and $\mathcal{X}$ are both closed under it.

Source: Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially
Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016),
https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2 ("Main result"). -/
def ResourceInvolution.sum {A X R : Type*} {ρ : A ⊕ X → Set R}
    (ιA : ResourceInvolution (ρ ∘ Sum.inl)) (ιX : ResourceInvolution (ρ ∘ Sum.inr)) :
    ResourceInvolution ρ where
  toFun := Sum.map ιA.toFun ιX.toFun
  involutive := ιA.sum_map_involutive ιX
  resources_toFun := ιA.resources_sum_map ιX

theorem TraceMonoid.proj_inl_mul_comm {A X R : Type*} [Finite A] [Finite X] [Finite R]
    {ρ : A ⊕ X → Set R} (ιA : ResourceInvolution (ρ ∘ Sum.inl))
    (ιX : ResourceInvolution (ρ ∘ Sum.inr)) (a b : A)
    (hab : (ρ ∘ Sum.inl) a ∩ (ρ ∘ Sum.inl) b = ∅) :
    TraceMonoid.proj (ιA.sum ιX) (.of (.inl a)) * TraceMonoid.proj (ιA.sum ιX) (.of (.inl b)) =
      TraceMonoid.proj (ιA.sum ιX) (.of (.inl b)) *
        TraceMonoid.proj (ιA.sum ιX) (.of (.inl a)) :=
  PresentedMonoid.mk_eq_mk_of_rel ⟨.inl a, .inl b, hab, rfl, rfl⟩

theorem TraceMonoid.proj_inl_toFun {A X R : Type*} [Finite A] [Finite X] [Finite R]
    {ρ : A ⊕ X → Set R} (ιA : ResourceInvolution (ρ ∘ Sum.inl))
    (ιX : ResourceInvolution (ρ ∘ Sum.inr)) (a : A) :
    TraceMonoid.proj (ιA.sum ιX) (.of (.inl (ιA.toFun a))) =
      star (TraceMonoid.proj (ιA.sum ιX) (.of (.inl a))) :=
  rfl

/-- **Morphism induced by the inclusion of the constants.** For $\Gamma = A \cup \mathcal{X}$
partitioned into finite sets of constants $A$ and variables $\mathcal{X}$, a map
$\rho : \Gamma \to 2^{\mathcal{R}}$ with $\mathcal{R}$ finite, and involutions of $A$ and of
$\mathcal{X}$ that keep resources, combined into an involution of $\Gamma$: the morphism of monoids
with involution $M(A, \rho) \to M(A \cup \mathcal{X}, \rho)$ between the resource monoids, with
their induced involutions, that the inclusion $A \subseteq A \cup \mathcal{X}$ induces; it sends
the trace of each constant $a$ to the trace of $a$. Here $M(A, \rho)$ is the resource monoid of the
constants, with the restrictions of $\rho$ and of the involution to $A$. -/
def TraceMonoid.inclConst {A X R : Type*} [Finite A] [Finite X] [Finite R] {ρ : A ⊕ X → Set R}
    (ιA : ResourceInvolution (ρ ∘ Sum.inl)) (ιX : ResourceInvolution (ρ ∘ Sum.inr)) :
    TraceMonoid ιA →⋆* TraceMonoid (ιA.sum ιX) :=
  TraceMonoid.lift ιA (fun a => TraceMonoid.proj (ιA.sum ιX) (.of (.inl a)))
    (TraceMonoid.proj_inl_mul_comm ιA ιX) (TraceMonoid.proj_inl_toFun ιA ιX)

/-- The images of the letters under the morphism that erases the variables: the trace of each
constant, and $1$ for each variable. -/
private def eraseVarsImage {A X R : Type*} [Finite A] [Finite R] {ρ : A ⊕ X → Set R}
    (ιA : ResourceInvolution (ρ ∘ Sum.inl)) : A ⊕ X → TraceMonoid ιA
  | .inl a => TraceMonoid.proj ιA (.of a)
  | .inr _ => 1

private theorem eraseVarsImage_mul_comm {A X R : Type*} [Finite A] [Finite R]
    {ρ : A ⊕ X → Set R} (ιA : ResourceInvolution (ρ ∘ Sum.inl)) (g h : A ⊕ X)
    (hgh : ρ g ∩ ρ h = ∅) :
    eraseVarsImage ιA g * eraseVarsImage ιA h = eraseVarsImage ιA h * eraseVarsImage ιA g := by
  rcases g with a | x <;> rcases h with b | y
  · exact PresentedMonoid.mk_eq_mk_of_rel ⟨a, b, hgh, rfl, rfl⟩
  · simp [eraseVarsImage]
  · simp [eraseVarsImage]
  · simp [eraseVarsImage]

private theorem eraseVarsImage_toFun {A X R : Type*} [Finite A] [Finite R] {ρ : A ⊕ X → Set R}
    (ιA : ResourceInvolution (ρ ∘ Sum.inl)) (ιX : ResourceInvolution (ρ ∘ Sum.inr)) (g : A ⊕ X) :
    eraseVarsImage ιA ((ιA.sum ιX).toFun g) = star (eraseVarsImage ιA g) := by
  rcases g with a | x
  · rfl
  · exact (star_one _).symm

/-- The morphism $M(A \cup \mathcal{X}, \rho) \to M(A, \rho)$ of monoids with involution that fixes
every constant and erases every variable. -/
private def eraseVars {A X R : Type*} [Finite A] [Finite X] [Finite R] {ρ : A ⊕ X → Set R}
    (ιA : ResourceInvolution (ρ ∘ Sum.inl)) (ιX : ResourceInvolution (ρ ∘ Sum.inr)) :
    TraceMonoid (ιA.sum ιX) →⋆* TraceMonoid ιA :=
  TraceMonoid.lift (ιA.sum ιX) (eraseVarsImage ιA) (eraseVarsImage_mul_comm ιA)
    (eraseVarsImage_toFun ιA ιX)

private theorem eraseVars_inclConst {A X R : Type*} [Finite A] [Finite X] [Finite R]
    {ρ : A ⊕ X → Set R} (ιA : ResourceInvolution (ρ ∘ Sum.inl))
    (ιX : ResourceInvolution (ρ ∘ Sum.inr)) (y : TraceMonoid ιA) :
    eraseVars ιA ιX (TraceMonoid.inclConst ιA ιX y) = y := by
  induction y using PresentedMonoid.inductionOn with
  | h w =>
    change eraseVars ιA ιX (TraceMonoid.inclConst ιA ιX (TraceMonoid.proj ιA w)) =
      TraceMonoid.proj ιA w
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul a w ih =>
      rw [map_mul, map_mul, map_mul, ih]
      rfl

/-- **The resource monoid of the constants embeds in that of all letters.** For
$\Gamma = A \cup \mathcal{X}$ partitioned into finite sets of constants $A$ and variables
$\mathcal{X}$, a map $\rho : \Gamma \to 2^{\mathcal{R}}$ with $\mathcal{R}$ finite, and involutions
of $A$ and of $\mathcal{X}$ that keep resources, combined into an involution of $\Gamma$, the
morphism of monoids with involution $M(A, \rho) \to M(A \cup \mathcal{X}, \rho)$ induced by the
inclusion $A \subseteq A \cup \mathcal{X}$ is injective. Here $M(A, \rho)$ is the resource monoid
of the constants, with the restrictions of $\rho$ and of the involution to $A$.

Source: derived here from Section 2 ("Main result") of Volker Diekert, Artur Jeż, Manfred
Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs
55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, which reads $M(A, \rho)$
inside $M(A \cup \mathcal{X}, \rho)$ in its condition $\mu\sigma(X) = \mu(X)$ on solutions. -/
theorem TraceMonoid.inclConst_injective {A X R : Type*} [Finite A] [Finite X] [Finite R]
    {ρ : A ⊕ X → Set R} (ιA : ResourceInvolution (ρ ∘ Sum.inl))
    (ιX : ResourceInvolution (ρ ∘ Sum.inr)) : Function.Injective (TraceMonoid.inclConst ιA ιX) :=
  Function.LeftInverse.injective (eraseVars_inclConst ιA ιX)

/-! ### Constraints and solutions -/

/-- **Constraint.** For a resource alphabet $(\Gamma, \rho)$, with $\Gamma$ and $\mathcal{R}$
finite, and an involution of $\Gamma$ that keeps resources, a constraint is a morphism
$\mu : M(\Gamma, \rho) \to N$ of monoids with involution, from the resource monoid with the
induced involution to a finite monoid $N$ with involution:
$\mu(xy) = \mu(x)\mu(y)$, $\mu(1) = 1$ and $\mu(\bar{x}) = \overline{\mu(x)}$. Every finite monoid
$N$ with involution is allowed; no bound on how the elements or the operations of $N$ are
represented is imposed. The definition does not use the finiteness of $N$, which the source
requires.

Source: Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially
Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016),
https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2 ("Main result").

Source claims: Section 2: "For our purposes, it is enough to consider constraints such that the
elements of $N$ can be represented by $O(\log |\Gamma|)$ bits, and that all necessary computations
in $N$ (multiplication, involution, etc.) can be performed in space $O(\log |\Gamma|)$ and the
specification of these operations requires $O(|\Gamma| \log |\Gamma|)$ space." -/
abbrev Constraint {Γ R : Type*} [Finite Γ] [Finite R] {ρ : Γ → Set R} (ι : ResourceInvolution ρ)
    (N : Type*) [Monoid N] [StarMul N] [_hN : Finite N] : Type _ :=
  TraceMonoid ι →⋆* N

/-- **Solution of a trace equation with recognizable constraints.** Let $(\Gamma, \rho)$ be a
resource alphabet, $\rho : \Gamma \to 2^{\mathcal{R}}$ with $\mathcal{R}$ finite, whose finite
alphabet $\Gamma = A \cup \mathcal{X}$ is partitioned into constants $A$ and variables
$\mathcal{X}$, and let $a \mapsto \bar{a}$ be an involution of $\Gamma$ with
$\rho(\bar{a}) = \rho(a)$ under which $A$ and $\mathcal{X}$ are both closed. Write
$M(A \cup \mathcal{X}, \rho)$ for the resource monoid of $(\Gamma, \rho)$ and $M(A, \rho)$ for that
of the constants, with the restriction of $\rho$ to $A$, each with the involution that
$a \mapsto \bar{a}$ induces. Let $(U, V)$ be an equation, a pair of words over $\Gamma$, and let
$\mu : M(A \cup \mathcal{X}, \rho) \to N$ be a constraint, a morphism of monoids with involution
to a finite monoid $N$ with involution. A solution of $(U, V, \mu)$ over $M(A, \rho)$ is a morphism
$\sigma : M(A \cup \mathcal{X}, \rho) \to M(A, \rho)$ of monoids with involution that fixes every
constant, $\sigma(a) = a$ for $a \in A$, with $\sigma(U) = \sigma(V)$ and $\mu(\sigma(X)) = \mu(X)$
for every variable $X \in \mathcal{X}$, where $\sigma(X) \in M(A, \rho)$ is read in
$M(A \cup \mathcal{X}, \rho)$ through the morphism induced by the inclusion
$A \subseteq A \cup \mathcal{X}$. Values $\sigma(X)$ may be empty.

Source: Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially
Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016),
https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2 ("Main result"). -/
structure IsSolution {A X R N : Type*} [Finite A] [Finite X] [Finite R] [Monoid N] [StarMul N]
    [Finite N] {ρ : A ⊕ X → Set R} {ιA : ResourceInvolution (ρ ∘ Sum.inl)}
    {ιX : ResourceInvolution (ρ ∘ Sum.inr)} (e : WordEq A X) (μ : Constraint (ιA.sum ιX) N)
    (σ : TraceMonoid (ιA.sum ιX) →⋆* TraceMonoid ιA) : Prop where
  /-- $\sigma$ fixes every constant. -/
  map_const : ∀ a : A,
    σ (TraceMonoid.proj (ιA.sum ιX) (.of (.inl a))) = TraceMonoid.proj ιA (.of a)
  /-- $\sigma(U) = \sigma(V)$. -/
  map_lhs_eq_map_rhs : σ (TraceMonoid.proj (ιA.sum ιX) (FreeMonoid.ofList e.lhs)) =
    σ (TraceMonoid.proj (ιA.sum ιX) (FreeMonoid.ofList e.rhs))
  /-- $\mu(\sigma(X)) = \mu(X)$ for every variable $X$. -/
  constraint_map_var : ∀ x : X,
    μ (TraceMonoid.inclConst ιA ιX (σ (TraceMonoid.proj (ιA.sum ιX) (.of (.inr x))))) =
      μ (TraceMonoid.proj (ιA.sum ιX) (.of (.inr x)))

/-- **Input size of a trace equation.** For an equation $(U, V)$ over $\Gamma = A \cup \mathcal{X}$,
partitioned into finite sets of constants $A$ and variables $\mathcal{X}$, the input size is
$n = |UV| + |\Gamma|$: the length of the word $UV$ plus the number of letters of $\Gamma$. The
definition does not use the finiteness of $A$ and $\mathcal{X}$, which the source requires; with
it, $|\Gamma|$ is the number of letters of $\Gamma$.

Source: Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially
Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016),
https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 2 ("Main result"). -/
noncomputable def inputSize {A X : Type*} [_hA : Finite A] [_hX : Finite X] (e : WordEq A X) :
    ℕ :=
  (e.lhs ++ e.rhs).length + Nat.card (A ⊕ X)

end Cslib.AutomatedReasoning.TraceEquations
