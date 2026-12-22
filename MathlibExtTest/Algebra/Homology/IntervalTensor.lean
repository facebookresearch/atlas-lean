/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.IntervalTensor.Cofiber
import MathlibExt.Algebra.Homology.IntervalTensor.Naturality
import Mathlib.Tactic

noncomputable section
open CategoryTheory HomologicalComplex ChainComplex.IntervalTensor
open scoped TensorProduct
namespace IntervalTensorTests

-- Constant terms with zero differential: every scalar gives a different homotopy of zero to zero.
private abbrev ZC : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun _ => ModuleCat.of ℤ ℤ) (fun _ => 0) (fun _ => by simp)

private def scalarTrack (k : ℤ) : Homotopy (0 : ZC ⟶ ZC) 0 where
  hom i j := if i + 1 = j then k • 𝟙 (ModuleCat.of ℤ ℤ) else 0
  zero i j e := ite_eq_right e
  comm i := by
    rw [Homotopy.prevD_chainComplex]; cases i with
    | zero => rw [Homotopy.dNext_zero_chainComplex]; simp [ZC, ChainComplex.of.d]
    | succ n => rw [Homotopy.dNext_succ_chainComplex]; simp [ZC, ChainComplex.of_d]

example (k : ℤ) (n : ℕ) : (assemble (scalarTrack k)).f n (vertex ZC true n (9 : ℤ)) = 0 :=
  ConcreteCategory.congr_hom (vertex_assemble (scalarTrack k) true n) (9 : ℤ)
example (k : ℤ) (n : ℕ) : (assemble (scalarTrack k)).f n (vertex ZC false n (5 : ℤ)) = 0 :=
  ConcreteCategory.congr_hom (vertex_assemble (scalarTrack k) false n) (5 : ℤ)
example (k x : ℤ) (n : ℕ) : (assemble (scalarTrack k)).f (n + 1) (edge ZC n x) = k * x := by
  have h := ConcreteCategory.congr_hom (edge_assemble (scalarTrack k) n) x
  simpa [scalarTrack, zsmul_eq_mul] using h
example : assemble (scalarTrack 3) ≠ assemble (scalarTrack (-2)) := by
  intro e
  have eq := congrArg (fun g : tensor ℤ ZC ⟶ ZC => edge ZC 0 ≫ g.f 1) e
  rw [edge_assemble, edge_assemble] at eq
  have h := ConcreteCategory.congr_hom eq (1 : ℤ); norm_num [scalarTrack] at h

-- The positive-degree minus sign is visible over the integers: take c to be another edge.
private abbrev IC := interval ℤ
private def detectEdge : (tensor ℤ IC).X 1 ⟶ ModuleCat.of ℤ ℤ :=
  degreeMap IC 0 0 (fun j e => eqToHom (by
    have hj : j = 0 := by omega
    subst j; rfl) ≫
    ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ))
example : detectEdge ((tensor ℤ IC).d 2 1 (edge IC 1 (1 : ℤ))) = (1 : ℤ) := by
  have h := congrArg (· ≫ detectEdge) (edge_d_succ IC 0)
  rw [Preadditive.sub_comp, Preadditive.sub_comp, Category.assoc (IC.d 1 0)] at h
  unfold detectEdge at h; rw [vertex_degreeMap, vertex_degreeMap, edge_degreeMap] at h
  have hx := ConcreteCategory.congr_hom h (1 : ℤ)
  simpa [detectEdge, IC, interval, ChainComplex.of.d, boundary] using hx

example (n : ℕ) : (track ZC).hom n (n + 1) = edge ZC n := track_succ ZC n
example : (interval (ZMod 3)).d 1 0 (2 : ZMod 3) = ((1, 2) : ZMod 3 × ZMod 3) := by
  rw [show (interval (ZMod 3)).d 1 0 = boundary (ZMod 3) 0 from
    ChainComplex.of_d (cells (ZMod 3)) (boundary (ZMod 3)) 0]; decide

variable {R : Type} [CommRing R] {B C D E : ChainComplex (ModuleCat R) ℕ}
example (g : tensor R C ⟶ D) : correspondence.symm (correspondence g) = g :=
  correspondence.symm_apply_apply g
example (f₀ f₁ : C ⟶ D) (h : Homotopy f₁ f₀) :
    (fixedEquiv (f₀, f₁)) ((fixedEquiv (f₀, f₁)).symm h) = h := (fixedEquiv _).apply_symm_apply _
example (g : tensor R C ⟶ D) (x : C.X 0) : (correspondence g).2.hom 0 1 x = g.f 1 (edge C 0 x) :=
  ConcreteCategory.congr_hom (correspondence_edge g 0) x
example (f₀ f₁ : C ⟶ D) (h : Homotopy f₁ f₀) (a : B ⟶ C) (b : D ⟶ E) :
    assemble ((h.compLeft a).compRight b) = tensorHom (𝟙 (interval R)) a ≫ assemble h ≫ b :=
  assemble_natural h a b
example : endpoint C false ≫ (cylinderIso C).hom = cylinder.ι₀ C := cylinderIso_vertex C false
example : endpoint C true ≫ (cylinderIso C).hom = cylinder.ι₁ C := cylinderIso_vertex C true
example (n : ℕ) : edge C n ≫ (cylinderIso C).hom.f (n + 1) = -cylinder.inlX C n (n + 1) rfl :=
  cylinderIso_edge C n
example : (cylinderIso C).inv ≫ (cylinderIso C).hom = 𝟙 _ := (cylinderIso C).inv_hom_id

end IntervalTensorTests
