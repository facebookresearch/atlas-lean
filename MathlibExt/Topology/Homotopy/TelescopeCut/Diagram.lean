/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

/-!
# Telescopes with or without a terminal vertex
-/

@[expose] public noncomputable section
open ContinuousMap
open scoped unitInterval
namespace Topology
universe u v

structure StripDiagram (ι : Type u) where
  space : ι → TopCat.{v}
  next : ι → ι
  active : ι → Prop
  bond (i : ι) : active i → C(space i, space (next i))

namespace StripDiagram
variable {ι : Type u} (D : StripDiagram.{u, v} ι)

inductive Seam : (Σ i, D.space i) ⊕ (Σ e : Subtype D.active, I × D.space e.val) →
    (Σ i, D.space i) ⊕ (Σ e : Subtype D.active, I × D.space e.val) → Prop where
  | start (i) (h : D.active i) (x : D.space i) :
      Seam (.inr ⟨⟨i, h⟩, 0, x⟩) (.inl ⟨i, x⟩)
  | finish (i) (h : D.active i) (x : D.space i) :
      Seam (.inr ⟨⟨i, h⟩, 1, x⟩) (.inl ⟨D.next i, D.bond i h x⟩)

/-- **Gluing mapping-cylinder strips with named vertex spaces.** Take the disjoint union
of all vertex spaces and a copy of the unit interval times each active source space. Glue
the zero end to the source by the identity and the one end to the target by the bonding map.
A vertex without an outgoing strip is still present. The result has the quotient topology.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, printed p. 312, for sequential mapping telescopes. The reverse
and double cases are posed as an exercise in §3.F, Exercise 1, printed p. 320. -/
abbrev Telescope := Quot D.Seam

def vertex (i : ι) : C(D.space i, D.Telescope) :=
  ⟨fun x => Quot.mk _ (.inl ⟨i, x⟩), continuous_quot_mk.comp (continuous_inl.comp
    continuous_sigmaMk)⟩
def strip (i : ι) (h : D.active i) : C(I × D.space i, D.Telescope) :=
  ⟨fun x => Quot.mk _ (.inr ⟨⟨i, h⟩, x⟩), continuous_quot_mk.comp (continuous_inr.comp
    continuous_sigmaMk)⟩

@[simp] lemma strip_zero (i) (h) (x) : D.strip i h (0, x) = D.vertex i x :=
  Quot.sound (.start i h x)
@[simp] lemma strip_one (i) (h) (x) : D.strip i h (1, x) = D.vertex (D.next i) (D.bond i h x) :=
  Quot.sound (.finish i h x)

variable {Z : Type*} [TopologicalSpace Z]

def desc (v : ∀ i, C(D.space i, Z)) (s : ∀ i, D.active i → C(I × D.space i, Z))
    (h₀ : ∀ i h x, s i h (0, x) = v i x)
    (h₁ : ∀ i h x, s i h (1, x) = v (D.next i) (D.bond i h x)) : C(D.Telescope, Z) where
  toFun := Quot.lift (Sum.elim (fun a => v a.1 a.2) (fun a => s a.1.val a.1.property a.2)) (by
    intro _ _ h; cases h with
    | start i h x => exact h₀ i h x
    | finish i h x => exact h₁ i h x)
  continuous_toFun := continuous_quot_lift _
    ((continuous_sigma_iff.mpr (fun i => (v i).continuous)).sumElim
    (continuous_sigma_iff.mpr (fun e => (s e.val e.property).continuous)))

lemma induction {P : D.Telescope → Prop} (v : ∀ i x, P (D.vertex i x))
    (s : ∀ i h t x, P (D.strip i h (t, x))) (z : D.Telescope) : P z := by
  obtain ⟨a | b⟩ := z
  · exact v a.1 a.2
  · exact s b.1.val b.1.property b.2.1 b.2.2

-- Curry into paths before passing to the quotient so no hypothesis on the vertex spaces is needed.
def paramDesc (v : ∀ i, C(I × D.space i, Z)) (s : ∀ i, D.active i → C(I × I × D.space i, Z))
    (h₀ : ∀ i h t x, s i h (t, 0, x) = v i (t, x))
    (h₁ : ∀ i h t x, s i h (t, 1, x) = v (D.next i) (t, D.bond i h x)) : C(I × D.Telescope, Z) :=
  let V i := ((v i).comp prodSwap).curry
  let S i h := ((s i h).comp prodSwap).curry
  (D.desc V S (fun i h x => ContinuousMap.ext fun t => h₀ i h t x)
    (fun i h x => ContinuousMap.ext fun t => h₁ i h t x)).uncurry.comp prodSwap

end StripDiagram
end Topology
