/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Algebra.Opposites
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Semidirect and wreath products of transformation semigroups

Both semigroup laws are written multiplicatively, including the law Pin writes additively.
A right action of a semigroup is a `SemigroupAction` of its opposite. The wreath product of
two transformation semigroups acts faithfully on pairs when the first state space is nonempty.

The semidirect product takes a homomorphism `ι : T →ₙ* M` to a monoid `M` and a left
`MulAction M S` preserving the semigroup multiplication. The homomorphism need not be
injective. Pin's wreath embedding keeps the top component and sends a base element `s`
to `q ↦ q • s`; evaluation at `1 : M` recovers `s` because a monoid action is unital.

For the abstract wreath product take `M = WithOne T` and `ι` the inclusion. The identity
of this monoid is freshly adjoined and acts trivially on the base under any such left action.
The right regular actions in the wreath product use `WithOne S` and `WithOne T` as state spaces.
No identity is required in either semigroup.

Reference: Jean-Éric Pin, *Mathematical Foundations of Automata Theory*, March 2025,
Chapter II §4.1 and Chapter XVIII §§1–2, equation (2.1) and the embedding in
Proposition XVIII.2.1, https://www.irif.fr/~jep/PDF/MPRI/MPRI.pdf.
-/

@[expose] public section

namespace Cslib.TransformationWreathProduct

variable {S T M P Q : Type*} [Semigroup S] [Semigroup T] [Monoid M]

/-- Apply a right action of `S` on `P` to `p` and `s`: this is the given left action
of `MulOpposite.op s` on `p`. -/
abbrev rightAct (τ : SemigroupAction Sᵐᵒᵖ P) (p : P) (s : S) : P :=
  letI : SemigroupAction Sᵐᵒᵖ P := τ
  MulOpposite.op s • p

private theorem rightAct_mul (τ : SemigroupAction Sᵐᵒᵖ P) (p : P) (s t : S) :
    rightAct τ (rightAct τ p s) t = rightAct τ p (s * t) := by
  letI : SemigroupAction Sᵐᵒᵖ P := τ
  exact (mul_smul (MulOpposite.op t) (MulOpposite.op s) p).symm

/-- **Transformation semigroup.** A semigroup `S` with a faithful right action on `P`,
bundled as `SemigroupAction Sᵐᵒᵖ P` and `FaithfulSMul Sᵐᵒᵖ P` for that same action.
Thus equality of the right actions on all states detects equality in `S`. -/
structure TransformationSemigroup (P S : Type*) [Semigroup S] where
  /-- Right action, written as a left action of the opposite semigroup. -/
  action : SemigroupAction Sᵐᵒᵖ P
  /-- Faithfulness for the supplied action. -/
  faithful : @FaithfulSMul Sᵐᵒᵖ P action.toSMul

/-- The right action of `s` on a state `p` of the transformation semigroup `X`. -/
abbrev TransformationSemigroup.act (X : TransformationSemigroup P S) (p : P) (s : S) : P :=
  rightAct X.action p s

private theorem eq_of_rightAct_eq (X : TransformationSemigroup P S) {s t : S}
    (h : ∀ p, X.act p s = X.act p t) : s = t := by
  letI : SemigroupAction Sᵐᵒᵖ P := X.action
  have heq : MulOpposite.op s = MulOpposite.op t := X.faithful.eq_of_smul_eq_smul h
  exact congrArg MulOpposite.unop heq

/-- A unital left action of a monoid `M` on a semigroup `S` by multiplication-preserving maps.
The `MulAction` requires the identity of `M` to act trivially; it requires no identity in `S`. -/
structure EndomorphismAction (M S : Type*) [Monoid M] [Semigroup S] where
  /-- The underlying standard monoid action. -/
  action : MulAction M S
  /-- The action of each element of `M` preserves multiplication in `S`. -/
  map_mul :
    letI : MulAction M S := action
    ∀ (m : M) (s t : S), m • (s * t) = (m • s) * (m • t)

/-- The action of `m : M` on `s : S` under the supplied multiplication-preserving action. -/
abbrev EndomorphismAction.act (ρ : EndomorphismAction M S) (m : M) (s : S) : S :=
  letI : MulAction M S := ρ.action
  m • s

private theorem EndomorphismAction.one_act (ρ : EndomorphismAction M S) (s : S) :
    ρ.act 1 s = s := by
  letI : MulAction M S := ρ.action
  exact one_smul M s

private theorem EndomorphismAction.mul_act (ρ : EndomorphismAction M S) (m n : M) (s : S) :
    ρ.act (m * n) s = ρ.act m (ρ.act n s) := by
  letI : MulAction M S := ρ.action
  exact mul_smul m n s

private theorem EndomorphismAction.act_mul (ρ : EndomorphismAction M S) (m : M) (s t : S) :
    ρ.act m (s * t) = ρ.act m s * ρ.act m t :=
  ρ.map_mul m s t

/-- **Semidirect product of semigroups.** Given any homomorphism `ι : T →ₙ* M` to a monoid
`M` and a unital left action `ρ` of `M` on `S` by semigroup endomorphisms, the semidirect
product consists of pairs `(s,t)` with product `(s * ρ.act (ι t) s', t * t')`. The map `ι`
need not be injective. For Pin's adjoined-identity convention, take `M = WithOne T` and
`ι` the inclusion; the fresh identity acts trivially. -/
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

/-- **Wreath product carrier.** For a semigroup `S` and a right action `τ` of `T` on `Q`,
the carrier consists of pairs `(f,t)` with `f : Q → S` and `t : T`. The product of
`(f,t)` and `(g,u)` is `(q ↦ f q * g (rightAct τ q t), t * u)`. -/
@[ext] structure WreathProduct (S : Type*) (τ : SemigroupAction Tᵐᵒᵖ Q) where
  /-- The base function, evaluated at a state in `Q`. -/
  base : Q → S
  /-- The acting element in `T`. -/
  top : T

instance (τ : SemigroupAction Tᵐᵒᵖ Q) : Semigroup (WreathProduct S τ) where
  mul x y := ⟨fun q ↦ x.base q * y.base (rightAct τ q x.top), x.top * y.top⟩
  mul_assoc x y z := by
    apply WreathProduct.ext
    · funext q
      change (x.base q * y.base (rightAct τ q x.top)) *
          z.base (rightAct τ q (x.top * y.top)) =
        x.base q * (y.base (rightAct τ q x.top) * z.base (rightAct τ (rightAct τ q x.top) y.top))
      rw [← rightAct_mul, mul_assoc]
    · exact mul_assoc _ _ _

/-- **Wreath product of transformation semigroups.** Suppose `S` and `T` act faithfully
on the right on `P` and `Q`, respectively, with `P` nonempty. The wreath product acts
faithfully on `P × Q` by sending `(p,q)` under `(f,t)` to `(p · f(q), q · t)`, where the
two dots are the original actions. Nonemptiness of `P` allows the second component to be
observed at every `q`. Source: Pin, Chapter XVIII §2, equation (2.1). -/
def TransformationSemigroup.wreath [Nonempty P] (X : TransformationSemigroup P S)
    (Y : TransformationSemigroup Q T) :
    TransformationSemigroup (P × Q) (WreathProduct S Y.action) where
  action :=
    { smul := fun x pq ↦
        (X.act pq.1 ((MulOpposite.unop x).base pq.2), Y.act pq.2 (MulOpposite.unop x).top)
      mul_smul := by
        intro x y pq
        let u := MulOpposite.unop y
        let v := MulOpposite.unop x
        exact (Prod.ext (rightAct_mul X.action pq.1 (u.base pq.2) (v.base (Y.act pq.2 u.top)))
          (rightAct_mul Y.action pq.2 u.top v.top)).symm }
  faithful := ⟨by
    intro x y h
    obtain ⟨p₀⟩ := ‹Nonempty P›
    apply MulOpposite.unop_injective
    apply WreathProduct.ext
    · funext q
      exact eq_of_rightAct_eq X (fun p ↦ congrArg Prod.fst (h (p, q)))
    · exact eq_of_rightAct_eq Y (fun q ↦ congrArg Prod.snd (h (p₀, q)))⟩

/-- The right action of `T` on a monoid `M` through a homomorphism `ι : T →ₙ* M`:
acting by `t` sends `q` to `q * ι t`. This is a `SemigroupAction` of `Tᵐᵒᵖ` and does
not require `ι` to be injective. -/
def rightMultiplication (ι : T →ₙ* M) : SemigroupAction Tᵐᵒᵖ M where
  smul t q := q * ι (MulOpposite.unop t)
  mul_smul t u q := by
    change q * ι (MulOpposite.unop u * MulOpposite.unop t) =
      (q * ι (MulOpposite.unop u)) * ι (MulOpposite.unop t)
    rw [map_mul, mul_assoc]

/-- Right multiplication through an injective homomorphism `ι : T →ₙ* M` makes `(M,T)`
a transformation semigroup: evaluating at `1 : M` recovers the image of the acting element. -/
def rightRegular (ι : T →ₙ* M) (hι : Function.Injective ι) : TransformationSemigroup M T where
  action := rightMultiplication ι
  faithful := ⟨by
    intro t u h
    apply MulOpposite.unop_injective
    apply hι
    have h₁ := h (1 : M)
    change 1 * ι (MulOpposite.unop t) = 1 * ι (MulOpposite.unop u) at h₁
    simpa only [one_mul] using h₁⟩

/-- The multiplication-preserving inclusion `T → WithOne T`. The newly adjoined identity
of `WithOne T` is distinct from the image of every element of `T`. -/
def withOneInclusion (T : Type*) [Semigroup T] : T →ₙ* WithOne T where
  toFun t := (t : WithOne T)
  map_mul' _ _ := rfl

/-- **Wreath product of abstract semigroups.** The carrier of the wreath product of the
right regular actions on `WithOne S` and `WithOne T`. A pair `(f,t)` has data
`f : WithOne T → S` and `t : T`; the two regular state spaces use fresh identities. -/
abbrev SemigroupWreathProduct (S T : Type*) [Semigroup T] :=
  WreathProduct S (rightMultiplication (withOneInclusion T))

/-- **Right regular wreath action.** The abstract semigroup wreath product acts faithfully
on `WithOne S × WithOne T`: `(p,q)` acted on by `(f,t)` becomes `(p * ↑(f q), q * ↑t)`.
Neither factor semigroup requires an identity. -/
def regularWreath (S T : Type*) [Semigroup S] [Semigroup T] :
    TransformationSemigroup (WithOne S × WithOne T) (SemigroupWreathProduct S T) := by
  letI : Nonempty (WithOne S) := ⟨1⟩
  exact (rightRegular (withOneInclusion S) WithOne.coe_injective).wreath
    (rightRegular (withOneInclusion T) WithOne.coe_injective)

/-- **Semidirect-to-wreath homomorphism.** Given any homomorphism `ι : T →ₙ* M` to a monoid
and a unital left action `ρ` of `M` on `S` by semigroup endomorphisms, send `(s,t)` to
`(q ↦ ρ.act q s, t)`. The target is the wreath product for `q ↦ q * ι t` on `M`.
Taking `M = WithOne T` and `ι` the inclusion gives Pin's map into the abstract wreath
product (Chapter XVIII §2, Proposition XVIII.2.1). -/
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

/-- **Semidirect products embed into wreath products.** For any homomorphism `ι : T →ₙ* M`
to a monoid and any unital multiplication-preserving left action `ρ` on `S`, the map
`(s,t) ↦ (q ↦ ρ.act q s,t)` into the wreath product for right multiplication on `M` is
injective, even if `ι` is not. The top coordinate is unchanged, and evaluating the base
function at `1 : M` recovers `s`. For `M = WithOne T` and `ι` its inclusion, this embeds
into `S ◦ T`, with the fresh identity acting trivially on `S` (Pin, Proposition XVIII.2.1). -/
theorem semidirectToWreath_injective (ι : T →ₙ* M) (ρ : EndomorphismAction M S) :
    Function.Injective (semidirectToWreath ι ρ) := by
  intro x y h
  apply SemidirectProduct.ext
  · have h₁ := congrArg (fun z : WreathProduct S (rightMultiplication ι) ↦ z.base (1 : M)) h
    change ρ.act 1 x.base = ρ.act 1 y.base at h₁
    simpa only [ρ.one_act] using h₁
  · exact congrArg WreathProduct.top h

end Cslib.TransformationWreathProduct
