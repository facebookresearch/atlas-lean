/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PFun
public import Mathlib.Data.Stream.Init

@[expose] public section

/-!
# Represented spaces and realizers

A representation of a space assigns points to Baire-space names by a surjective partial
function. A realizer of a problem takes every name of a valid input to a name of an allowed
output. In sequential composition of multivalued problems, every possible intermediate
output must be a valid input to the second problem.

Source: Vasco Brattka, Guido Gherardi and Arno Pauly, *Weihrauch Complexity in Computable
Analysis*, Definition 1.2 (items 1–2), Definitions 1.4 and 2.1–2.3, and Definition 2.5 (item 1),
<https://arxiv.org/abs/1707.03202v4>.
-/

open scoped SetRel

namespace SetRel

variable {α β γ δ : Type*}

/-- `f` solves `g` when, on every input where `g` is defined, `f` has an answer and every
answer of `f` is allowed by `g`. On other inputs, `f` is unrestricted. -/
def Solves (f g : SetRel α β) : Prop :=
  g.dom ⊆ f.dom ∧ ∀ ⦃x y⦄, x ∈ g.dom → x ~[f] y → x ~[g] y

@[refl] theorem Solves.refl (f : SetRel α β) : f.Solves f := by
  refine ⟨fun _ h => h, ?_⟩
  intro _ _ _ hxy
  exact hxy

@[trans] theorem Solves.trans {f g h : SetRel α β} (hfg : f.Solves g) (hgh : g.Solves h) :
    f.Solves h := by
  refine ⟨fun _ hx => hfg.1 (hgh.1 hx), ?_⟩
  intro _ _ hx hxy
  exact hgh.2 hx (hfg.2 (hgh.1 hx) hxy)

/-- Sequential composition of problems: run `f` then `g`, only when `g` accepts every
possible output of `f` on the given input. -/
def strongComp (f : SetRel α β) (g : SetRel β γ) : SetRel α γ :=
  {p | p.1 ∈ f.core g.dom ∧ p.1 ~[f ○ g] p.2}

/-- An input is in the domain of sequential composition exactly when the first problem
has an answer and all its answers lie in the domain of the second problem. -/
theorem dom_strongComp (f : SetRel α β) (g : SetRel β γ) :
    (f.strongComp g).dom = f.dom ∩ f.core g.dom := by
  ext x
  constructor
  · rintro ⟨z, hc, y, hxy, _⟩
    exact ⟨⟨y, hxy⟩, hc⟩
  · rintro ⟨⟨y, hxy⟩, hc⟩
    obtain ⟨z, hyz⟩ := SetRel.mem_core.mp hc hxy
    exact ⟨z, hc, y, hxy, hyz⟩

/-- For the product of problems `f` and `g`, `(y, w)` answers `(x, z)` exactly when
`x ~[f] y` and `z ~[g] w`. Equivalently, `(f × g)(x, z) = f(x) × g(z)`. -/
def problemProd (f : SetRel α β) (g : SetRel γ δ) : SetRel (α × γ) (β × δ) :=
  {p | p.1.1 ~[f] p.2.1 ∧ p.1.2 ~[g] p.2.2}

@[simp] theorem dom_problemProd (f : SetRel α β) (g : SetRel γ δ) :
    (f.problemProd g).dom = f.dom ×ˢ g.dom := by
  ext x
  constructor
  · rintro ⟨⟨y, z⟩, hy, hz⟩
    exact ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    exact ⟨(y, z), hy, hz⟩

end SetRel

namespace Cslib.Weihrauch

local notation "Baire" => (ℕ → ℕ)

variable {X Y Z : Type*}

/-- A representation of `X` is a surjective partial map from Baire space to `X`. A point
can have many names, and not every sequence has to name a point. -/
structure Representation (X : Type*) where
  decode : Baire →. X
  surjective : ∀ x, ∃ p, x ∈ decode p

/-- A represented space is a carrier equipped with a representation. -/
structure RepresentedSpace where
  Carrier : Type*
  representation : Representation Carrier

/-- A partial map of names realizes `f` if it maps each name of a valid input to some name
of an allowed output. Thus it acts on every valid name, not just one name of each point. -/
def Realizes (δX : Representation X) (δY : Representation Y) (F : Baire →. Baire)
    (f : SetRel X Y) : Prop :=
  ∀ ⦃p x⦄, x ∈ δX.decode p → x ∈ f.dom →
    ∃ q y, q ∈ F p ∧ y ∈ δY.decode q ∧ x ~[f] y

/-- `F` realizes `f` if and only if decoding the outputs of `F` solves the problem on
names induced by the input representation. -/
theorem realizes_iff_solves (δX : Representation X) (δY : Representation Y)
    (F : Baire →. Baire) (f : SetRel X Y) :
    Realizes δX δY F f ↔ (δY.decode.comp F).graph'.Solves (δX.decode.graph' ○ f) := by
  constructor
  · intro h
    constructor
    · rintro p ⟨y, x, hx, hxy⟩
      obtain ⟨q, z, hq, hz, _⟩ := h hx ⟨y, hxy⟩
      exact ⟨z, Part.mem_bind_iff.mpr ⟨q, hq, hz⟩⟩
    · rintro p y ⟨y', x, hx, hxy'⟩ hy
      obtain ⟨q, z, hq, hz, hxz⟩ := h hx ⟨y', hxy'⟩
      have he : z = y := Part.mem_unique (Part.mem_bind_iff.mpr ⟨q, hq, hz⟩) hy
      exact ⟨x, hx, he ▸ hxz⟩
  · rintro ⟨hDom, hOut⟩ p x hx ⟨y, hxy⟩
    have hd : p ∈ (δX.decode.graph' ○ f).dom := ⟨y, x, hx, hxy⟩
    obtain ⟨z, hz⟩ := hDom hd
    obtain ⟨q, hq, hqz⟩ := Part.mem_bind_iff.mp hz
    obtain ⟨x', hx', hx'z⟩ := hOut hd hz
    exact ⟨q, z, hq, hqz, (Part.mem_unique hx' hx) ▸ hx'z⟩

/-- Composing partial maps of names realizes sequential composition of their problems. -/
theorem Realizes.comp {δX : Representation X} {δY : Representation Y} {δZ : Representation Z}
    {F G : Baire →. Baire} {f : SetRel X Y} {g : SetRel Y Z}
    (hF : Realizes δX δY F f) (hG : Realizes δY δZ G g) :
    Realizes δX δZ (G.comp F) (f.strongComp g) := by
  intro p x hp hx
  rw [SetRel.dom_strongComp] at hx
  obtain ⟨q, y, hq, hy, hxy⟩ := hF hp hx.1
  obtain ⟨r, z, hr, hz, hyz⟩ := hG hy (SetRel.mem_core.mp hx.2 hxy)
  exact ⟨r, z, Part.mem_bind_iff.mpr ⟨q, hq, hr⟩, hz, hx.2, y, hxy, hyz⟩

/-- The decoder for a product takes a sequence `r` to `(x, y)` exactly when `δX` decodes
`n ↦ r (2 * n)` to `x` and `δY` decodes `n ↦ r (2 * n + 1)` to `y`. It is defined
if and only if both coordinate decoders are defined on those subsequences. -/
def Representation.prod (δX : Representation X) (δY : Representation Y) :
    Representation (X × Y) where
  decode r := (δX.decode fun n => r (2 * n)).bind fun x =>
    (δY.decode fun n => r (2 * n + 1)).map (Prod.mk x)
  surjective := by
    rintro ⟨x, y⟩
    obtain ⟨p, hp⟩ := δX.surjective x
    obtain ⟨q, hq⟩ := δY.surjective y
    refine ⟨Stream'.interleave p q, Part.mem_bind_iff.mpr
      ⟨x, ?_, (Part.mem_map_iff _).mpr ⟨y, ?_, rfl⟩⟩⟩
    · have he : (fun n => Stream'.interleave p q (2 * n)) = p :=
        funext fun n => Stream'.get_interleave_left n p q
      rw [he]
      exact hp
    · have ho : (fun n => Stream'.interleave p q (2 * n + 1)) = q :=
        funext fun n => Stream'.get_interleave_right n p q
      rw [ho]
      exact hq

/-- A sequence paired by `Stream'.interleave` names `(x, y)` exactly when the two
coordinate sequences name `x` and `y` in their respective representations. -/
@[simp] theorem mem_prod_decode_interleave {δX : Representation X} {δY : Representation Y}
    {p q : Baire} {x : X} {y : Y} :
    (x, y) ∈ (δX.prod δY).decode (Stream'.interleave p q) ↔
      x ∈ δX.decode p ∧ y ∈ δY.decode q := by
  have he : (fun n => Stream'.interleave p q (2 * n)) = p :=
    funext fun n => Stream'.get_interleave_left n p q
  have ho : (fun n => Stream'.interleave p q (2 * n + 1)) = q :=
    funext fun n => Stream'.get_interleave_right n p q
  simp [Representation.prod, he, ho, Part.mem_bind_iff, Part.mem_map_iff]

end Cslib.Weihrauch

end
