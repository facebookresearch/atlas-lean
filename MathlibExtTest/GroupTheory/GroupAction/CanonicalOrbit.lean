/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupAction.CanonicalOrbit.Transitive
import MathlibExt.Topology.Covering.NumberOfSheets
import Mathlib.GroupTheory.Perm.Basic

open CategoryTheory CanonicalOrbit MulAction
noncomputable section
universe u
namespace OrbitMapTests

variable {G : Type*} [Group G] {H K L : Subgroup G}

example (f : orbit H ⟶ orbit K) : ∃ a : G, ∃ ha, f = decode (ofRep a ha) := by
  obtain ⟨a, ha, h⟩ := exists_rep (decode.symm f)
  exact ⟨a, ha, (decode.apply_symm_apply f).symm.trans (congrArg decode h.symm)⟩

example (a b : G) (ha hb) : ofRep (H := H) (K := K) a ha = ofRep b hb ↔ a⁻¹ * b ∈ K :=
  ofRep_eq ..

example (a b : G) (ha hb) :
    ((realization G).map (X := ⟨H⟩) (Y := ⟨L⟩)
      (compose (ofRep (K := K) a ha) (ofRep b hb))).hom.hom (root H) = ((a * b : G) : G ⧸ L) := by
  change (decode _).hom ((1 : G) : G ⧸ H) = _
  rw [decode_mk, one_smul, compose_rep]

example : IsoCat (MarkerObject G) (OrbitObject G) := (realization G).asIsomorphism

example (g : G) (n : N H) : (weylEquiv H (QuotientGroup.mk n)).asIso.hom.hom (g : G ⧸ H) =
    ((g * n.val⁻¹ : G) : G ⧸ H) := weyl_mk ..

private abbrev S := Equiv.Perm (Fin 3)
private def a : S := Equiv.swap 0 1
private def b : S := Equiv.swap 1 2
private def freeMark (g : S) : Arrow (⊥ : Subgroup S) ⊥ :=
  ofRep g fun h hh => by obtain rfl : h = 1 := hh; simp

-- These two composites induce the same subgroup inclusion but are distinct arrows.
example : compose (freeMark a) (freeMark b) ≠ compose (freeMark b) (freeMark a) := by
  intro h
  have e := congrArg Subtype.val h
  unfold freeMark at e; rw [compose_rep, compose_rep] at e
  have q : (a * b)⁻¹ * (b * a) = 1 := QuotientGroup.eq.mp e
  have comm : a * b = b * a := (inv_mul_eq_one.mp q)
  exact (by decide : (a * b) 0 ≠ (b * a) 0) (congrArg (fun p : S => p 0) comm)

-- Already for a finite group an arrow between two different orbits need not be invertible.
example : ∃ f : (S ⧸ (⊥ : Subgroup S)) →[S] (S ⧸ (⊤ : Subgroup S)),
    Function.Surjective f ∧ ¬ Function.Bijective f := by
  let x := ofRep (H := (⊥ : Subgroup S)) (K := ⊤) 1 (fun _ _ => Subgroup.mem_top _)
  refine ⟨markEquiv.symm x, (bijective_rep 1 _).1, fun hf => ?_⟩
  have h := (bijective_rep (H := (⊥ : Subgroup S)) (K := ⊤) 1 _).2.mp hf a
  have eq : a = 1 := h.mpr (Subgroup.mem_top _)
  exact (by decide : a 0 ≠ 0) (congrArg (fun p : S => p 0) eq)

-- Right multiplication by the inverse, tested on a non-involutive element of S₃.
private def cycleRep : N (⊥ : Subgroup S) :=
  ⟨a * b, Subgroup.le_normalizer_of_normal (Subgroup.mem_top _)⟩

example :
    (weylEquiv (⊥ : Subgroup S) (QuotientGroup.mk cycleRep)).asIso.hom.hom (root ⊥) ≠
      ((a * b : S) : S ⧸ (⊥ : Subgroup S)) := by
  rw [root, weyl_mk, one_mul]
  change (((a * b)⁻¹ : S) : S ⧸ (⊥ : Subgroup S)) ≠ _
  intro h
  have e : ((a * b)⁻¹)⁻¹ * (a * b) = 1 := QuotientGroup.eq.mp h
  have eq := inv_mul_eq_one.mp e
  exact (by decide : (a * b)⁻¹ 0 ≠ (a * b) 0) (congrArg (fun p : S => p 0) eq)

-- The transposition transports the stabilizer of 0 to that of 1; they are distinct subgroups.
private lemma swap_admissible (p : S) (hp : p ∈ stabilizer S (0 : Fin 3)) :
    a⁻¹ * p * a ∈ stabilizer S (1 : Fin 3) := by
  change p 0 = 0 at hp
  change a.symm (p (a 1)) = 1
  rw [show a 1 = 0 by decide, hp]; decide

example : stabilizer S (0 : Fin 3) ≠ stabilizer S (1 : Fin 3) ∧
    (decode (ofRep a swap_admissible)).hom (root (stabilizer S (0 : Fin 3))) =
      (a : S ⧸ stabilizer S (1 : Fin 3)) := by
  refine ⟨fun h => ?_, (move_read a swap_admissible 1).trans (congrArg _ (one_mul a))⟩
  have hb : b ∈ stabilizer S (0 : Fin 3) := by decide
  rw [h] at hb; exact (by decide : b 1 ≠ 1) hb

-- The chart really parametrizes the fiber of a covering; no homeomorphism of covers is assumed.
example {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    (hp : IsCoveringMap p) [PathConnectedSpace E] {x : B} (e : p ⁻¹' {x})
    (g : FundamentalGroup B x) :
    letI := hp.fundamentalGroupMulAction x
    letI : IsPretransitive (FundamentalGroup B x) (p ⁻¹' {x}) :=
      ⟨fun u v => by obtain ⟨γ, h⟩ := hp.exists_monodromy_eq u v; exact ⟨.of γ, h⟩⟩
    (chart (G := FundamentalGroup B x) e).hom.hom (QuotientGroup.mk g) =
      hp.quotientRangeEquivFiber e (QuotientGroup.mk g) := by
  dsimp only; exact (hp.quotientRangeEquivFiber_mk e g).symm

end OrbitMapTests
