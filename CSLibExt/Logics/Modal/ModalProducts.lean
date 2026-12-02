/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Logics.Modal.Unary.Basic
public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Logic.Function.Basic

/-!
# Products and commutators of modal logics

A product frame changes only the coordinate selected by the modality. This gives commutation
and the Church–Rosser property for distinct coordinates. Product logic is defined by validity
in products of component frames. The commutator is defined separately by least normal closure,
not by validity on a class of frames.

See Kurucz, [*Combining modal logics*](https://kuag19.github.io/homepage/combi.pdf),
Definitions 11 and 18 and Section 3.3.
-/

@[expose] public section

namespace ModalProducts

universe u v w

open Cslib.Logic.Modal (Model Satisfies modelsOfFrame)

/-- Indexed unary modal formulas in the CSLib language. -/
abbrev Formula (I : Type u) (Atom : Type v) :=
  Cslib.Logic.Modal.Proposition (PFunctor.linear.{u, 0} I) Atom

/-- The selected coordinate takes a step, and every other coordinate is unchanged. -/
def step {I : Type u} {W : I → Type w} (R : (i : I) → W i → W i → Prop)
    (i : I) (x y : (k : I) → W k) : Prop :=
  R i (x i) (y i) ∧ ∀ k, k ≠ i → x k = y k

/-- The product frame has the dependent product of the component world types as its worlds. -/
def frame {I : Type u} {W : I → Type w} (R : (i : I) → W i → W i → Prop) :
    Cslib.Frame ((i : I) → W i) (PFunctor.linear.{u, 0} I) :=
  Cslib.Frame.ofRelations (step R)

/-- Steps in different coordinates can be taken in the opposite order. -/
theorem step_commute {I : Type u} {W : I → Type w} (R : (i : I) → W i → W i → Prop)
    {i j : I} (hij : i ≠ j) {x y z : (k : I) → W k}
    (hxy : step R j x y) (hyz : step R i y z) : ∃ t, step R i x t ∧ step R j t z := by
  classical
  refine ⟨Function.update x i (z i), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Function.update_self, hxy.2 i hij]
    exact hyz.1
  · intro k hk
    rw [Function.update_of_ne hk]
  · rw [Function.update_of_ne hij.symm, ← hyz.2 j hij.symm]
    exact hxy.1
  · intro k hk
    by_cases hki : k = i
    · subst k
      rw [Function.update_self]
    · rw [Function.update_of_ne hki, hxy.2 k hk, hyz.2 k hki]

/-- Two steps from the same point in distinct coordinates extend to a commuting square. -/
theorem step_churchRosser {I : Type u} {W : I → Type w}
    (R : (i : I) → W i → W i → Prop) {i j : I} (hij : i ≠ j) {x y z : (k : I) → W k}
    (hxy : step R j x y) (hxz : step R i x z) : ∃ t, step R i y t ∧ step R j z t := by
  classical
  refine ⟨Function.update y i (z i), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Function.update_self, ← hxy.2 i hij]
    exact hxz.1
  · intro k hk
    rw [Function.update_of_ne hk]
  · rw [Function.update_of_ne hij.symm, ← hxz.2 j hij.symm]
    exact hxy.1
  · intro k hk
    by_cases hki : k = i
    · subst k
      rw [Function.update_self]
    · rw [Function.update_of_ne hki, ← hxy.2 k hk, hxz.2 k hki]

/-- Truth of a unimodal formula at every world of the frame under every atom valuation. -/
def factorValid {X : Type w} {Atom : Type v} (hX : Nonempty X) (R : X → X → Prop)
    (φ : Cslib.Modal.Formula Atom) : Prop :=
  ∀ val : X → Atom → Prop, Cslib.Modal.KripkeModel.Valid ⟨hX, R, val⟩ φ

/-- Product logic of the components, ranging over all families of validating factor frames. -/
def productLogic {I : Type u} {Atom : Type v} (L : I → Set (Cslib.Modal.Formula Atom)) :
    Set (Formula I Atom) :=
  {φ | ∀ (W : I → Type w) (hW : ∀ i, Nonempty (W i)) (R : (i : I) → W i → W i → Prop),
    (∀ i, ∀ p ∈ L i, factorValid (hW i) (R i) p) → φ.valid (modelsOfFrame (frame R))}

/-- Embed a unimodal formula into the language of one coordinate of the product. -/
def embed {I : Type u} {Atom : Type v} (i : I) : Cslib.Modal.Formula Atom → Formula I Atom
  | .atom a => .atom a
  | .bot => .false
  | .imp p q => (embed i p).imp (embed i q)
  | .box p => Cslib.Logic.HasDynamicBox.dynBox i (embed i p)

open scoped Cslib.Logic

/-- The formula comparing the two orders of possibility at coordinates `i` and `j`. -/
def commutation {I : Type u} {Atom : Type v} (i j : I) (p : Formula I Atom) : Formula I Atom :=
  (d⟨j⟩(d⟨i⟩p)).iff (d⟨i⟩(d⟨j⟩p))

/-- The modal axiom expressing the Church–Rosser property. -/
def churchRosser {I : Type u} {Atom : Type v} (i j : I) (p : Formula I Atom) : Formula I Atom :=
  (d⟨i⟩(d[j]p)).imp (d[j](d⟨i⟩p))

/-- Simultaneously substitute formulas for atoms. -/
def substitute {I : Type u} {Atom : Type v} (σ : Atom → Formula I Atom) :
    Formula I Atom → Formula I Atom
  | .atom a => σ a
  | .false => .false
  | .not p => .not (substitute σ p)
  | .or p q => .or (substitute σ p) (substitute σ q)
  | .triangle i ps => .triangle i (fun j ↦ substitute σ (ps j))

/-- A set containing the frame-valid formulas of the basic modal logic and closed under modus
ponens, necessitation, and uniform substitution. The base uses carrier types in the universe
of the index and atom types. -/
def IsNormal {I : Type u} {Atom : Type v} (S : Set (Formula I Atom)) : Prop :=
  (∀ φ, (∀ (X : Type (max u v)) (F : Cslib.Frame X (PFunctor.linear.{u, 0} I)),
    φ.valid (modelsOfFrame F)) → φ ∈ S) ∧
  (∀ p q, p.imp q ∈ S → p ∈ S → q ∈ S) ∧
  (∀ i p, p ∈ S → (d[i]p) ∈ S) ∧
  (∀ σ p, p ∈ S → substitute σ p ∈ S)

/-- The commutator is the intersection of the normal logics containing the embedded components
and the two interaction schemes at distinct coordinates. -/
def commutator {I : Type u} {Atom : Type v} (L : I → Set (Cslib.Modal.Formula Atom)) :
    Set (Formula I Atom) :=
  {φ | ∀ S, IsNormal S → (∀ i, ∀ p ∈ L i, embed i p ∈ S) →
    (∀ i j, i ≠ j → ∀ p, commutation i j p ∈ S ∧ churchRosser i j p ∈ S) → φ ∈ S}

end ModalProducts
