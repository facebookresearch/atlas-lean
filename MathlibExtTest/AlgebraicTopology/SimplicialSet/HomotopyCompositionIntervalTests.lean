/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.HomotopyComp
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Nonidentity composition of a nonconstant interval homotopy

Pointwise minimum gives a homotopy from the constant-zero map of the interval to identity.
Precomposition with the nonidentity constant-one map changes the constant-source edge and
time edge into the time edge. Postcomposition with constant zero collapses the diagonal edge.
The tested inputs are raw standard simplices, and both endpoint maps are evaluated separately.
-/

noncomputable section
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace HomotopyCompositionIntervalTests

private abbrev D : SSet.{0} := Δ[1]
private def vzero : D _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
private def vone : D _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
private def edge : D _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
private def zeroEdge : D _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (⦋1⦌.const ⦋1⦌ 0)
private def zeroMap : D ⟶ D := SSet.const vzero
private def oneMap : D ⟶ D := SSet.const vone

private def minimumCylinder : D ⊗ D ⟶ D where
  app n := ↾fun p => SSet.stdSimplex.objMk
    ((SSet.stdSimplex.objEquiv p.1).toOrderHom ⊓
      (SSet.stdSimplex.objEquiv p.2).toOrderHom)
  naturality {m n} f := by
    rcases m with ⟨⟨m⟩⟩
    rcases n with ⟨⟨n⟩⟩
    ext p i
    rfl

private def H : SSet.Homotopy zeroMap (𝟙 D) where
  h := minimumCylinder
  h₀ := by
    ext n x i
    change x i ⊓ (0 : Fin 2) = 0
    exact inf_bot_eq
  h₁ := by
    ext n x i
    change x i ⊓ (1 : Fin 2) = x i
    exact inf_top_eq
  rel := by
    ext n p
    exact False.elim p.1.property

private lemma vertices_ne : vzero ≠ vone := by
  intro h
  have hv := congrArg SSet.stdSimplex.obj₀Equiv h
  change (0 : Fin 2) = 1 at hv
  exact (by decide : (0 : Fin 2) ≠ 1) hv

example : oneMap ≠ 𝟙 D := by
  intro h
  have hv := ConcreteCategory.congr_hom (congrArg (fun f : D ⟶ D => f.app (op ⦋0⦌)) h)
    vzero
  exact vertices_ne (show vone = vzero from hv).symm

example : zeroMap ≠ 𝟙 D := by
  intro h
  have hv := ConcreteCategory.congr_hom (congrArg (fun f : D ⟶ D => f.app (op ⦋0⦌)) h)
    vone
  exact vertices_ne (show vzero = vone from hv)

example : (SSet.ι₀ ≫ H.h).app (op ⦋0⦌) vone = vzero := by
  rw [H.h₀]
  rfl

example : (SSet.ι₁ ≫ H.h).app (op ⦋0⦌) vone = vone := by
  rw [H.h₁]
  rfl

example : H.h.app (op ⦋1⦌) (zeroEdge, edge) = zeroEdge := by
  ext i
  change (0 : Fin 2) ⊓ i = 0
  exact bot_inf_eq

example : (H.precomp oneMap).h.app (op ⦋1⦌) (zeroEdge, edge) = edge := by
  rw [SSet.Homotopy.precomp_h]
  ext i
  change (1 : Fin 2) ⊓ i = i
  exact top_inf_eq

example : (H.postcomp zeroMap).h.app (op ⦋1⦌) (edge, edge) = zeroEdge := by
  rw [SSet.Homotopy.postcomp_h]
  rfl

example : (SSet.ι₁ ≫ (H.precomp oneMap).h).app (op ⦋0⦌) vzero = vone := by
  rw [(H.precomp oneMap).h₁]
  rfl

example : (SSet.ι₁ ≫ (H.postcomp zeroMap).h).app (op ⦋0⦌) vone = vzero := by
  rw [(H.postcomp zeroMap).h₁]
  rfl

end HomotopyCompositionIntervalTests
