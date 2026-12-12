/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.Interchange.Prove
/-!
# Negative controls for `interchange`

This module pins the refusal boundary of the `interchange` tactic. Some goals
are not general consequences of its equations; others are true by a supplied
hypothesis or by additional functorial rewriting that the recognizer omits.
Refusal records the implementation boundary and does not refute the equation.

Accepting controls of matching shape retain the actual proof-emission gates,
while true-but-refused cases pin the documented completeness boundary.
-/

namespace CategoryTheory.Interchange.ProveNegative

open CategoryTheory Bicategory CategoryTheory.Interchange

universe w v u
universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable {B : Type u} [Bicategory.{w, v} B]

/-! ## Interchange boundary -/

/-- Positive: distinct generators on disjoint strands commute. -/
theorem disjoint_accept {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ := by
  interchange

-- Distinct generators of same type do not commute in general.
/--
error: interchange: the two sides are not equal up to interchange (no sequence of disjoint adjacent transpositions relates the two generator orders)
-/
#guard_msgs in
example {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ := by
  interchange

/-- Positive: endomorphisms on disjoint strands commute via whiskering. -/
theorem endo_disjoint_accept {a b c : B} {f : a ⟶ b} {h : b ⟶ c}
    (η : f ⟶ f) (ι : h ⟶ h) : η ▷ h ≫ f ◁ ι = f ◁ ι ≫ η ▷ h := by
  interchange

-- Two endomorphisms on same strand need not commute.
/--
error: interchange: the two sides are not equal up to interchange (no sequence of disjoint adjacent transpositions relates the two generator orders)
-/
#guard_msgs in
example {a b : B} {f : a ⟶ b} (η θ : f ⟶ f) : η ≫ θ = θ ≫ η := by
  interchange

/-- Positive: three layer accept. -/
theorem three_layer_accept {a b c : B} {f : a ⟶ b} {h : b ⟶ c}
    (η θ : f ⟶ f) (ι : h ⟶ h) :
    η ▷ h ≫ f ◁ ι ≫ θ ▷ h = η ▷ h ≫ θ ▷ h ≫ f ◁ ι := by
  interchange

-- Overlapping intervals refuse.
/--
error: interchange: the two sides are not equal up to interchange (no sequence of disjoint adjacent transpositions relates the two generator orders)
-/
#guard_msgs in
example {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    (η : f ⟶ f) (θ : f ≫ g ⟶ f ≫ g) :
    η ▷ g ≫ θ = θ ≫ η ▷ g := by
  interchange

-- Unreachable order.
/--
error: interchange: the two sides are not equal up to interchange (no sequence of disjoint adjacent transpositions relates the two generator orders)
-/
#guard_msgs in
example {a b : B} {f : a ⟶ b} (η θ : f ⟶ f) :
    η ≫ θ ≫ η = θ ≫ η ≫ η := by
  interchange

-- Different generator counts.
/--
error: interchange: the two sides have different numbers of generators (2 vs 1)
-/
#guard_msgs in
example {a b : B} {f : a ⟶ b} (η : f ⟶ f) : η ≫ η = η := by
  interchange

-- Interchange does not invent generator equations.
/--
error: interchange: the two sides have different numbers of generators (2 vs 1)
-/
#guard_msgs in
example {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) (ρ : f ⟶ h) :
    η ≫ θ = ρ := by
  interchange

/-! ## Cancellation boundary -/

/-- Positive: iso inverse pair separated by disjoint layer bubbles and cancels. -/
theorem iso_cancel_accept {a b c : B} {f g : a ⟶ b} {h h' : b ⟶ c}
    (e : f ≅ g) (θ : h ⟶ h') :
    e.hom ▷ h ≫ g ◁ θ ≫ e.inv ▷ h' = f ◁ θ := by
  interchange

-- Inverse pair separated by same-strand layer must not cancel.
/--
error: interchange: the two sides have different numbers of generators (3 vs 0)
-/
#guard_msgs in
example {a b : B} {f g : a ⟶ b} (e : f ≅ g) (ψ : g ⟶ g) :
    e.hom ≫ ψ ≫ e.inv = 𝟙 f := by
  interchange

-- Conjugate does not commute with conjugating cell, balanced counts.
/--
error: interchange: the two sides are not equal up to interchange (no sequence of disjoint adjacent transpositions relates the two generator orders)
-/
#guard_msgs in
example {a b : B} {f g : a ⟶ b} (e : f ≅ g) (ψ : g ⟶ g) (φ : f ⟶ f) :
    e.hom ≫ ψ ≫ e.inv ≫ φ = φ ≫ e.hom ≫ ψ ≫ e.inv := by
  interchange

-- Overlapping intervals prevent bubbling.
/--
error: interchange: the two sides have different numbers of generators (3 vs 1)
-/
#guard_msgs in
example {a b c : B} {f g : a ⟶ b} (h : b ⟶ c) (e : f ≅ g)
    (ψ : g ≫ h ⟶ g ≫ h) (φ : f ≫ h ⟶ f ≫ h) :
    e.hom ▷ h ≫ ψ ≫ e.inv ▷ h = φ := by
  interchange

-- Hom and inv of different isos do not cancel.
/--
error: interchange: the two sides have different numbers of generators (2 vs 0)
-/
#guard_msgs in
example {a b : B} {f g : a ⟶ b} (e e' : f ≅ g) :
    e.hom ≫ e'.inv = 𝟙 f := by
  interchange

-- Hypothesis invertibility invisible.
/--
error: interchange: the two sides have different numbers of generators (2 vs 0)
-/
#guard_msgs in
example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ f) (_h : η ≫ θ = 𝟙 f) :
    η ≫ θ = 𝟙 f := by
  interchange

-- Wrong orientation hom-hom.
/--
error: interchange: the two sides have different numbers of generators (2 vs 0)
-/
#guard_msgs in
example {a b : B} {f : a ⟶ b} (e : f ≅ f) : e.hom ≫ e.hom = 𝟙 f := by
  interchange

-- Cancellation fires but survivors on same strand must not reorder.
/--
error: interchange: the two sides are not equal up to interchange (no sequence of disjoint adjacent transpositions relates the two generator orders)
-/
#guard_msgs in
example {a b : B} {f g : a ⟶ b} (e : f ≅ g) (η θ : f ⟶ f) :
    η ≫ θ ≫ e.hom ≫ e.inv = θ ≫ η := by
  interchange

/-! ## map₂ recognizer boundary -/

section Map2

variable {B' : Type u₁} [Bicategory.{w₁, v₁} B']
variable {C : Type u₂} [Bicategory.{w₂, v₂} C]
variable {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Positive: map₂ inverse pair separated by disjoint layer. -/
theorem map2_accept (F : PrelaxFunctor B' C) {a b : B'} {s t : a ⟶ b}
    (e : s ≅ t) {c : C} {k k' : F.obj b ⟶ c} (θ : k ⟶ k') :
    F.map₂ e.hom ▷ k ≫ F.map t ◁ θ ≫ F.map₂ e.inv ▷ k' = F.map s ◁ θ := by
  interchange

def twist (F : PrelaxFunctor B' C)
    (m : ∀ {a b : B'} {f g : a ⟶ b}, (f ⟶ g) → (F.map f ⟶ F.map g))
    (mid : ∀ {a b : B'} (f : a ⟶ b), m (𝟙 f) = 𝟙 (F.map f))
    (mcomp : ∀ {a b : B'} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h),
      m (η ≫ θ) = m η ≫ m θ) : PrelaxFunctor B' C where
  obj := F.obj
  map := F.map
  map₂ := m
  map₂_id := mid
  map₂_comp := mcomp

-- Different functors must not cancel.
/--
error: interchange: the two sides have different numbers of generators (2 vs 0)
-/
#guard_msgs in
example (F : PrelaxFunctor B' C)
    (m : ∀ {a b : B'} {f g : a ⟶ b}, (f ⟶ g) → (F.map f ⟶ F.map g))
    (mid : ∀ {a b : B'} (f : a ⟶ b), m (𝟙 f) = 𝟙 (F.map f))
    (mcomp : ∀ {a b : B'} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h),
      m (η ≫ θ) = m η ≫ m θ)
    {a b : B'} {s t : a ⟶ b} (e : s ≅ t) :
    F.map₂ e.hom ≫ (twist F m mid mcomp).map₂ e.inv = 𝟙 (F.map s) := by
  interchange

-- Different isos under same functor.
/--
error: interchange: the two sides have different numbers of generators (2 vs 0)
-/
#guard_msgs in
example (F : PrelaxFunctor B' C) {a b : B'} {s t : a ⟶ b} (e e' : s ≅ t) :
    F.map₂ e.hom ≫ F.map₂ e'.inv = 𝟙 (F.map s) := by
  interchange

-- Wrong orientation under map₂.
/--
error: interchange: the two sides have different numbers of generators (2 vs 0)
-/
#guard_msgs in
example (F : PrelaxFunctor B' C) {a b : B'} {s : a ⟶ b} (e : s ≅ s) :
    F.map₂ e.hom ≫ F.map₂ e.hom = 𝟙 (F.map s) := by
  interchange

-- Only one factor pair inverse.
/--
error: interchange: the two sides have different numbers of generators (2 vs 0)
-/
#guard_msgs in
example (F : PrelaxFunctor C D) (G : PrelaxFunctor B' C)
    {a b : B'} {s t : a ⟶ b} (d d' : s ≅ t) {u : G.obj a ⟶ G.obj b}
    (e : G.map t ≅ u) :
    F.map₂ (G.map₂ d.hom ≫ e.hom) ≫ F.map₂ (e.inv ≫ G.map₂ d'.inv) =
      𝟙 (F.map (G.map s)) := by
  interchange

-- Same order composites do not cancel.
/--
error: interchange: the two sides have different numbers of generators (2 vs 0)
-/
#guard_msgs in
example (F : PrelaxFunctor B' C) {a b : B'} {s : a ⟶ b} (d e : s ≅ s) :
    F.map₂ (d.hom ≫ e.hom) ≫ F.map₂ (d.inv ≫ e.inv) = 𝟙 (F.map s) := by
  interchange

-- Hypothesis invertibility invisible to map₂.
/--
error: interchange: the two sides have different numbers of generators (2 vs 0)
-/
#guard_msgs in
example (F : PrelaxFunctor B' C) {a b : B'} {s t : a ⟶ b}
    (η : s ⟶ t) (θ : t ⟶ s) (_h : η ≫ θ = 𝟙 s) :
    F.map₂ η ≫ F.map₂ θ = 𝟙 (F.map s) := by
  interchange

-- Completeness boundary true but refused.
/--
error: interchange: the two sides have different numbers of generators (3 vs 0)
-/
#guard_msgs in
example (F : PrelaxFunctor B' C) {a b : B'} {s t u : a ⟶ b}
    (d : s ≅ t) (e : t ≅ u) :
    F.map₂ (d.hom ≫ e.hom) ≫ F.map₂ e.inv ≫ F.map₂ d.inv = 𝟙 (F.map s) := by
  interchange

end Map2

end CategoryTheory.Interchange.ProveNegative
