/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.WirtingerMeridians
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-! # Component coordinates and a nonabelian quotient for a three-crossing presentation -/

open MathlibExt.Topology.Knot.RegularProjection DartDiagram.Wirtinger
namespace WirtingerTest

private def mate (d : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
  match d.2 with
  | 0 => (d.1 + 1, 3)
  | 1 => (d.1 + 1, 2)
  | 2 => (d.1 - 1, 1)
  | 3 => (d.1 - 1, 0)

private abbrev three (isolated : ℕ) : DartDiagram where
  Vertex := Fin 3
  pair := mate
  pair_involutive := by decide
  pair_ne_self := by decide
  isolated := isolated

private lemma connected (k : ℕ) (p : (three k).Dart) : (three k).SameComponent (0, 0) p := by
  let D := three k
  let root : D.Dart := (0, 0)
  have steps (n : ℕ) : D.SameComponent root (D.next^[n] root) := by
    induction n with
    | zero => exact Relation.EqvGen.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.EqvGen.trans _ _ _ ih (D.sameComponent_next _)
  have covers : ∀ v : Fin 3 × Fin 4, ∃ i : Fin 6, ∃ b : Bool,
      (if b then D.opposite (D.next^[i.val] root) else D.next^[i.val] root) = v := by
    change ∀ v : Fin 3 × Fin 4, ∃ i : Fin 6, ∃ b : Bool,
      (if b then (three 0).opposite ((three 0).next^[i.val] (0, 0))
      else (three 0).next^[i.val] (0, 0)) = v
    decide
  obtain ⟨i, b, hb⟩ := covers p
  rcases b with _ | _
  · exact hb ▸ steps i.val
  · exact hb ▸ Relation.EqvGen.trans _ _ _ (steps i.val) (D.sameComponent_opposite _)

private lemma count (k : ℕ) : (three k).componentCount = 1 + k := by
  have h : Nat.card (Quotient (three k).componentSetoid) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟦(show (three k).Dart from (0, 0))⟧, ?_⟩
    intro q; induction q using Quotient.inductionOn with
    | _ p => exact (Quotient.sound (connected k p)).symm
  exact congrArg (· + k) h

-- Add a genuinely separate crossingless component. Its two negative letters cannot be
-- cancelled by either positive dart meridian, even when the letters are interleaved.
example (ε : (three 1).Vertex → ℤˣ) :
    let D := three 1
    let d : D.Dart ⊕ Fin D.isolated := .inl (0, 0)
    let d' : D.Dart ⊕ Fin D.isolated := .inl (2, 1)
    let i : D.Dart ⊕ Fin D.isolated := .inr 0
    let w := [(d, true), (i, false), (d', true), (i, false)]
    let z := coordinates D ε (Additive.ofMul (Group.Abelianization.of
      (PresentedGroup.mk (relators D ε) (FreeGroup.mk w))))
    D.componentCount = 2 ∧ FreeAbelianGroup.coeff (label D d) z = 2 ∧
      FreeAbelianGroup.coeff (label D i) z = -2 := by
  intro D d d' i w z
  have e : label D d' = label D d := congrArg Sum.inl (Quotient.sound (connected 1 (2, 1))).symm
  have h : label D d ≠ label D i := Sum.inl_ne_inr
  refine ⟨count 1, ?_, ?_⟩ <;> unfold z <;> rw [word_coordinate] <;> simp [w, e, h, Ne.symm h]

private def tr (i : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap (i + 1) (i - 1)
private def coloring : (three 0).Dart ⊕ Fin (three 0).isolated → Equiv.Perm (Fin 3)
  | .inr i => Fin.elim0 i
  | .inl (v, j) => tr (if j = 1 then v + 1 else if j = 3 then v - 1 else v)
private def sign : (three 0).Vertex → ℤˣ := fun _ => 1
private def rho : PresentedGroup (relators (three 0) sign) →* Equiv.Perm (Fin 3) :=
  lift (three 0) sign coloring (by decide) (by decide) (by decide)

private lemma rho_gen (i : Fin 3) :
    rho (PresentedGroup.of (.inl ((i, 0) : (three 0).Dart))) = tr i := by
  unfold rho; rw [lift_meridian]; rfl

-- The presentation itself surjects onto S₃, even though all meridians have one abelian coordinate.
example : (three 0).componentCount = 1 ∧ Function.Surjective rho ∧
    ∃ g h : PresentedGroup (relators (three 0) sign), rho (g * h) ≠ rho (h * g) := by
  let a (i : Fin 3) := PresentedGroup.of (rels := relators (three 0) sign)
    (.inl ((i, 0) : (three 0).Dart))
  have ev (i : Fin 3) : rho (a i) = tr i := rho_gen i
  refine ⟨count 0, ?_, a 0, a 1, ?_⟩
  · have all : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = tr 0 ∨ σ = tr 1 ∨ σ = tr 2 ∨
        σ = tr 0 * tr 1 ∨ σ = tr 1 * tr 0 := by decide
    intro σ; rcases all σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨a 0, ev 0⟩
    · exact ⟨a 1, ev 1⟩
    · exact ⟨a 2, ev 2⟩
    · exact ⟨a 0 * a 1, by rw [map_mul, ev, ev]⟩
    · exact ⟨a 1 * a 0, by rw [map_mul, ev, ev]⟩
  · simp only [map_mul, ev]; decide

-- Transport a specific meridian through a supplied complement presentation; its inverse
-- has coordinate -1. No construction of the geometric presentation is smuggled in.
example (K : MathlibExt.Topology.Knot.Euclidean.ParametrizedKnot) (p : ↥((Set.range K.curve)ᶜ))
    (e : FundamentalGroup _ p ≃* PresentedGroup (relators (three 0) sign)) :
    let i : (three 0).Dart ⊕ Fin (three 0).isolated := .inl (1, 2)
    let γ := e.symm (PresentedGroup.of i)
    let φ := knotCoordinate (three 0) sign (count 0) K p e
    φ (Additive.ofMul (Group.Abelianization.of γ⁻¹)) = -1 := by
  intro i γ φ
  have pos : φ (Additive.ofMul (Group.Abelianization.of γ)) = 1 :=
    knotCoordinate_meridian (three 0) sign (count 0) K p e γ i (e.apply_symm_apply _)
  rw [map_inv]; exact (map_neg φ _).trans (congrArg Neg.neg pos)

end WirtingerTest
