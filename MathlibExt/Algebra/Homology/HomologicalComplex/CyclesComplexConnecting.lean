/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ZeroDifferential
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The native connecting map of the cycles-complex sequence

The connecting morphism of the canonical cycles--complex--outgoing-image
sequence is the original boundary inclusion after identifying the homology
of its zero-differential end complexes with their actual terms. Its sign
comes from the native connecting-map representative rule.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex

section ZeroDifferential

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type w} {c : ComplexShape I}
  {G : HomologicalComplex C c} {A : C}

/-- A lifted cycle in a zero-differential complex retains its original degree morphism. -/
@[reassoc]
theorem ZeroDifferential.liftCycles_homologyIso_hom
    (hG : ZeroDifferential G) {i j : I} (hj : c.next i = j) [G.HasHomology i]
    (x : A ⟶ G.X i) (hx : x ≫ G.d i j = 0) :
    G.liftCycles x j hj hx ≫ G.homologyπ i ≫
        (G.zeroDifferentialHomologyIso i hG).hom = x := by
  rw [ZeroDifferential.projection_homologyIso hG i, G.liftCycles_i]

/-- The original degree morphism followed by the canonical inverse represents its homology class. -/
theorem ZeroDifferential.liftCycles_homologyIso_inv
    (hG : ZeroDifferential G) {i j : I} (hj : c.next i = j) [G.HasHomology i]
    (x : A ⟶ G.X i) (hx : x ≫ G.d i j = 0) :
    G.liftCycles x j hj hx ≫ G.homologyπ i =
      x ≫ (G.zeroDifferentialHomologyIso i hG).inv := by
  apply (cancel_mono (G.zeroDifferentialHomologyIso i hG).hom).mp
  simp only [Category.assoc, ZeroDifferential.liftCycles_homologyIso_hom,
    Iso.inv_hom_id, Category.comp_id]

end ZeroDifferential

section CyclesSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : ChainComplex C ℕ)

/-- The native connecting map is the actual incoming image-to-cycle map with its native sign. -/
theorem cyclesComplexSequence_δ_homologyIso (n : ℕ) :
    ((outgoingImageZeroComplex K).zeroDifferentialHomologyIso (n + 1)
        (fun _ _ => rfl)).inv ≫
      (cyclesComplexSequence_shortExact K).δ (n + 1) n rfl ≫
        ((cyclesZeroComplex K).zeroDifferentialHomologyIso n
          (fun _ _ => rfl)).hom = boundaryCyclesMap K (n + 1) n := by
  let S := cyclesComplexSequence K
  let Z := cyclesZeroComplex K
  let O := outgoingImageZeroComplex K
  have hZ : ZeroDifferential Z := fun _ _ => rfl
  have hO : ZeroDifferential O := fun _ _ => rfl
  let eZ := Z.zeroDifferentialHomologyIso n hZ
  let eO := O.zeroDifferentialHomologyIso (n + 1) hO
  let b : K.X (n + 1) ⟶ O.X (n + 1) := Abelian.factorThruImage (K.d (n + 1) n)
  have hb : b ≫ O.d (n + 1) n = 0 := CategoryTheory.Limits.comp_zero
  have hx₂ : (𝟙 (K.X (n + 1))) ≫ S.g.f (n + 1) = b := Category.id_comp _
  have hx₁ : K.toCycles (n + 1) n ≫ S.f.f n =
      (𝟙 (K.X (n + 1))) ≫ K.d (n + 1) n := by
    exact (K.toCycles_i (n + 1) n).trans (Category.id_comp _).symm
  have hδ := (cyclesComplexSequence_shortExact K).δ_eq (n + 1) n rfl b hb
    (𝟙 (K.X (n + 1))) hx₂ (K.toCycles (n + 1) n) hx₁
    ((ComplexShape.down ℕ).next n) rfl
  rw [← Category.assoc, ZeroDifferential.liftCycles_homologyIso_inv hO,
    ZeroDifferential.liftCycles_homologyIso_inv hZ] at hδ
  apply (cancel_epi (Abelian.factorThruImage (K.d (n + 1) n))).mp
  rw [factorThruImage_boundaryCyclesMap]
  have h := congrArg (fun f => f ≫ eZ.hom) hδ
  simpa only [b, eO, eZ, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

end CyclesSequence

end HomologicalComplex
