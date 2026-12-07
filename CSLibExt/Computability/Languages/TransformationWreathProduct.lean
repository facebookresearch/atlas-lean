/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.WithOne.Defs

/-!
# Semidirect and wreath products of transformation semigroups

Both semigroup laws are written multiplicatively, including the law Pin writes additively.
A semidirect product uses a left action of a monoid containing the acting semigroup. The
parameter `ι` is the inclusion into that monoid; in particular it can be `withOneInclusion T`,
or the identity when `T` is a monoid with its own identity acting trivially. The wreath product
of two transformation semigroups has a faithful right action on pairs when the first state
space is nonempty. Using right multiplication on `WithOne S` and `WithOne T` gives the wreath
product of the abstract semigroups. Pin's embedding keeps the second component and sends
`s` to the function `q ↦ q • s`; evaluation at the identity recovers `s`.

Reference: Jean-Éric Pin, *Mathematical Foundations of Automata Theory*, March 2025,
Chapter II §4.1 and Chapter XVIII §§1–2, equation (2.1) and the embedding in
Proposition XVIII.2.1, https://www.irif.fr/~jep/PDF/MPRI/MPRI.pdf.
-/

@[expose] public section

namespace Cslib.TransformationWreathProduct

/-- A right action of a semigroup `S` on `P`: acting by `s` and then by `t`
is acting by `s * t`. No identity is required on `S`. -/
structure RightAction (P S : Type*) [Semigroup S] where
  /-- Apply a semigroup element to a state. -/
  act : P → S → P
  /-- Successive actions multiply their elements in order. -/
  act_mul : ∀ p s t, act (act p s) t = act p (s * t)

/-- **Transformation semigroup.** A semigroup `S` acting on the right on `P`, faithfully:
if two elements of `S` have the same effect on every state in `P`, they are equal. -/
structure TransformationSemigroup (P S : Type*) [Semigroup S] extends RightAction P S where
  /-- Equality on all states detects equality of semigroup elements. -/
  faithful : ∀ {s t : S}, (∀ p, act p s = act p t) → s = t

/-- A left action of a monoid `M` on a semigroup `S` by semigroup endomorphisms.
The identity of `M` acts trivially; `S` need not have an identity. -/
structure EndomorphismAction (M S : Type*) [Monoid M] [Semigroup S] where
  /-- Apply a monoid element to a semigroup element. -/
  act : M → S → S
  /-- The monoid identity acts trivially. -/
  one_act : ∀ s, act 1 s = s
  /-- A monoid product acts by composing the actions, with the right factor acting first. -/
  mul_act : ∀ m n s, act (m * n) s = act m (act n s)
  /-- Every action map preserves the semigroup multiplication. -/
  act_mul : ∀ m s t, act m (s * t) = act m s * act m t

variable {S T M P Q : Type*} [Semigroup S] [Semigroup T] [Monoid M]

/-- **Semidirect product of semigroups.** Given `ι : T →ₙ* M` and a left action `ρ` of the
monoid `M` on the semigroup `S` by endomorphisms, the semidirect product has pairs `(s,t)`
with product `(s * ρ.act (ι t) s', t * t')`. Taking `M = T¹` and `ι` the inclusion gives
Pin's semidirect product. -/
@[ext] structure SemidirectProduct (ι : T →ₙ* M) (ρ : EndomorphismAction M S) where
  /-- The element of the semigroup acted on. -/
  base : S
  /-- The element of the acting semigroup. -/
  top : T

instance (ι : T →ₙ* M) (ρ : EndomorphismAction M S) : Semigroup (SemidirectProduct ι ρ) where
  mul x y := ⟨x.base * ρ.act (ι x.top) y.base, x.top * y.top⟩
  mul_assoc x y z := by
    apply SemidirectProduct.ext
    · change (x.base * ρ.act (ι x.top) y.base) * ρ.act (ι (x.top * y.top)) z.base =
        x.base * ρ.act (ι x.top) (y.base * ρ.act (ι y.top) z.base)
      rw [map_mul, ρ.mul_act, ρ.act_mul, mul_assoc]
    · exact mul_assoc _ _ _

/-- **Wreath product carrier.** For a semigroup `S` and a right action `τ` of a semigroup
`T` on `Q`, the wreath product consists of pairs `(f,t)` with `f : Q → S`. The product of
`(f,t)` and `(g,u)` is `(q ↦ f q * g (τ.act q t), t * u)`. -/
@[ext] structure WreathProduct (S : Type*) (τ : RightAction Q T) where
  /-- The base function, evaluated at a state in `Q`. -/
  base : Q → S
  /-- The acting element in `T`. -/
  top : T

instance (τ : RightAction Q T) : Semigroup (WreathProduct S τ) where
  mul x y := ⟨fun q ↦ x.base q * y.base (τ.act q x.top), x.top * y.top⟩
  mul_assoc x y z := by
    apply WreathProduct.ext
    · funext q
      change (x.base q * y.base (τ.act q x.top)) * z.base (τ.act q (x.top * y.top)) =
        x.base q * (y.base (τ.act q x.top) * z.base (τ.act (τ.act q x.top) y.top))
      rw [← τ.act_mul, mul_assoc]
    · exact mul_assoc _ _ _

/-- **Wreath product of transformation semigroups.** Suppose `S` and `T` act faithfully
on the right on `P` and `Q`, respectively, with `P` nonempty. The wreath product acts
faithfully on `P × Q` by sending `(p,q)` under `(f,t)` to `(p · f(q), q · t)`, where the
two dots are the original actions. Nonemptiness of `P` allows the second component of the
wreath action to be tested at every `q`. Source: Pin, *Mathematical Foundations of Automata
Theory*, Chapter XVIII §2, equation (2.1). -/
def TransformationSemigroup.wreath [Nonempty P] (X : TransformationSemigroup P S)
    (Y : TransformationSemigroup Q T) :
    TransformationSemigroup (P × Q) (WreathProduct S Y.toRightAction) where
  toRightAction :=
    { act := fun pq x ↦ (X.act pq.1 (x.base pq.2), Y.act pq.2 x.top)
      act_mul := by
        intro pq x y
        exact Prod.ext (X.act_mul pq.1 (x.base pq.2) (y.base (Y.act pq.2 x.top)))
          (Y.act_mul pq.2 x.top y.top) }
  faithful := by
    intro x y h
    obtain ⟨p₀⟩ := ‹Nonempty P›
    apply WreathProduct.ext
    · funext q
      exact X.faithful (fun p ↦ congrArg Prod.fst (h (p, q)))
    · exact Y.faithful (fun q ↦ congrArg Prod.snd (h (p₀, q)))

/-- The right action of a semigroup `T` on a monoid `M` by multiplication on the right
through a homomorphism `ι : T →ₙ* M`: the new state is `q * ι t`. -/
def rightMultiplication (ι : T →ₙ* M) : RightAction M T where
  act q t := q * ι t
  act_mul q t u := by rw [map_mul, mul_assoc]

/-- Right multiplication via an injective homomorphism from a semigroup `T` into a
monoid `M` makes `(M, T)` a transformation semigroup. Acting on the state `1`
recovers the image of the acting element. -/
def rightRegular (ι : T →ₙ* M) (hι : Function.Injective ι) : TransformationSemigroup M T where
  toRightAction := rightMultiplication ι
  faithful := by
    intro t u h
    apply hι
    have h₁ := h 1
    change 1 * ι t = 1 * ι u at h₁
    simpa only [one_mul] using h₁

/-- The multiplication-preserving inclusion of a semigroup into the monoid obtained
by adjoining a fresh identity. This is the usual inclusion `T → T¹`. -/
def withOneInclusion (T : Type*) [Semigroup T] : T →ₙ* WithOne T where
  toFun t := (t : WithOne T)
  map_mul' _ _ := rfl

/-- **Wreath product of abstract semigroups.** The semigroup of the wreath product
of the right regular actions `(S¹, S)` and `(T¹, T)`, with the identities adjoined using
`WithOne`. A pair `(f,t)` consists of `f : WithOne T → S` and `t : T`. -/
abbrev SemigroupWreathProduct (S T : Type*) [Semigroup T] :=
  WreathProduct S (rightMultiplication (withOneInclusion T))

/-- **Right regular wreath action.** The wreath product of abstract semigroups `S` and `T`
acts faithfully on `S¹ × T¹`: `(p,q)` acted on by `(f,t)` becomes `(p * ↑(f q), q * ↑t)`.
Here `S¹` and `T¹` are the monoids obtained by adjoining a fresh identity. -/
def regularWreath (S T : Type*) [Semigroup S] [Semigroup T] :
    TransformationSemigroup (WithOne S × WithOne T) (SemigroupWreathProduct S T) := by
  letI : Nonempty (WithOne S) := ⟨1⟩
  exact (rightRegular (withOneInclusion S) WithOne.coe_injective).wreath
    (rightRegular (withOneInclusion T) WithOne.coe_injective)

/-- **Semidirect product homomorphism into a wreath product.** For semigroups `S`, `T`, a
homomorphism `ι : T →ₙ* M` to a monoid, and a unital left action `ρ` of `M` on `S` by
endomorphisms, send `(s,t)` to `(q ↦ ρ.act q s, t)`. The codomain is the wreath product
using the right action `q ↦ q * ι t` on `M`. Source: Pin, *Mathematical Foundations of
Automata Theory*, Chapter XVIII §2, embedding in Proposition XVIII.2.1. -/
def semidirectToWreath (ι : T →ₙ* M) (ρ : EndomorphismAction M S) :
    SemidirectProduct ι ρ →ₙ* WreathProduct S (rightMultiplication ι) where
  toFun x := ⟨fun q ↦ ρ.act q x.base, x.top⟩
  map_mul' x y := by
    apply WreathProduct.ext
    · funext q
      change ρ.act q (x.base * ρ.act (ι x.top) y.base) =
        ρ.act q x.base * ρ.act (q * ι x.top) y.base
      rw [ρ.act_mul, ρ.mul_act]
    · rfl

/-- **Semidirect products embed into wreath products.** Given semigroups `S`, `T`, a
homomorphism `ι : T →ₙ* M` to a monoid and a unital left action `ρ` of `M` on `S` by
endomorphisms, the homomorphism `(s,t) ↦ (q ↦ ρ.act q s,t)` into the wreath product for
right multiplication on `M` is injective. Evaluating the base function at `1` recovers
`s`, and the second coordinate is unchanged. For `M = WithOne T` and `ι` its inclusion,
this makes the semidirect product isomorphic to a subsemigroup of the abstract wreath
product `S ◦ T` (Pin, Chapter XVIII §2, Proposition XVIII.2.1). -/
theorem semidirectToWreath_injective (ι : T →ₙ* M) (ρ : EndomorphismAction M S) :
    Function.Injective (semidirectToWreath ι ρ) := by
  intro x y h
  apply SemidirectProduct.ext
  · have h₁ := congrArg (fun z : WreathProduct S (rightMultiplication ι) ↦ z.base (1 : M)) h
    change ρ.act 1 x.base = ρ.act 1 y.base at h₁
    simpa only [ρ.one_act] using h₁
  · exact congrArg WreathProduct.top h

end Cslib.TransformationWreathProduct
