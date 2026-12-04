/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.ConnectingMap

/-!
# Clients of the original Kan-fibration connecting maps

These clients retain the chosen lift, strict fiber, original basepoint equalities,
arbitrary homotopy degree, commutative square and exactness maps.
-/

open CategoryTheory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

noncomputable section

example {E B : SSet.{u}} {e : E _⦋0⦌} {b : B _⦋0⦌} {n : ℕ}
    (p : E ⟶ B) (hb : p.app _ e = b) [Fibration p] (σ : B.PtSimplex (n + 1) b) :
    SSet.yonedaEquiv.symm (SSet.ConnectingMap.chosenLift p hb σ) ≫ p =
      SSet.RelativeMorphism.map σ :=
  SSet.ConnectingMap.chosenLift_projects p hb σ

example {E B : SSet.{u}} {e : E _⦋0⦌} {b : B _⦋0⦌} {n : ℕ}
    (p : E ⟶ B) (hb : p.app _ e = b) [Fibration p] (σ : B.PtSimplex (n + 1) b)
    (j : Fin (n + 2)) (hj : j ≠ Fin.last (n + 1)) :
    SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm (SSet.ConnectingMap.chosenLift p hb σ) =
      SSet.const e :=
  SSet.ConnectingMap.chosenLift_face_eq_const p hb σ j hj

example {E B : SSet.{u}} {n : ℕ} (p : E ⟶ B) (e : E _⦋0⦌)
    {b : B _⦋0⦌} (hb : p.app _ e = b) [Fibration p] (σ : B.PtSimplex (n + 1) b) :
    SSet.ConnectingMap.connectingMap p e hb (SSet.KanComplex.π.mk σ) =
      SSet.KanComplex.π.mk (SSet.ConnectingMap.connectingPtSimplexRep p e hb σ) :=
  SSet.ConnectingMap.connectingMap_mk p e hb σ

example {E B : SSet.{u}} {n : ℕ} (p : E ⟶ B) (e : E _⦋0⦌)
    {b : B _⦋0⦌} (hb : p.app _ e = b) [Fibration p] [SSet.KanComplex B]
    (q : SSet.KanComplex.π (n + 1) B b)
    (hq : SSet.ConnectingMap.connectingMap p e hb q = 1) :
    ∃ r : SSet.KanComplex.π (n + 1) E e, SSet.KanComplex.π.map p hb (n + 1) r = q :=
  SSet.ConnectingMap.connecting_exactness_at_B p e hb q hq

example {E B : SSet.{u}} {n : ℕ} (p : E ⟶ B) (e : E _⦋0⦌)
    {b : B _⦋0⦌} (hb : p.app _ e = b) [Fibration p] [SSet.KanComplex B]
    (q : SSet.KanComplex.π n (SSet.Subcomplex.fiber p b : SSet.{u})
      (SSet.Subcomplex.fiber.basePoint (f := p) e hb))
    (hq : SSet.KanComplex.π.map (SSet.Subcomplex.fiber p b).ι rfl n q = 1) :
    ∃ r : SSet.KanComplex.π (n + 1) B b, SSet.ConnectingMap.connectingMap p e hb r = q :=
  SSet.ConnectingMap.connecting_exactness_at_fiber p e hb q hq

example {E B E' B' : SSet.{u}} {e : E _⦋0⦌} {b : B _⦋0⦌}
    {e' : E' _⦋0⦌} {b' : B' _⦋0⦌} {n : ℕ}
    {p : E ⟶ B} {p' : E' ⟶ B'} (g : E ⟶ E') (h : B ⟶ B')
    (hc : g ≫ p' = p ≫ h) {hb : p.app _ e = b} {hb' : p'.app _ e' = b'}
    (hg : g.app _ e = e') (hh : h.app _ b = b') [Fibration p] [Fibration p']
    (σ : B.PtSimplex (n + 1) b) :
    Nonempty
      ((SSet.PtSimplex.map (SSet.Subcomplex.mapFiber (f := p) (f' := p') g h hc hh)
        (SSet.ConnectingMap.connectingPtSimplexRep_naturality_mapFiber_basePoint
          g h hc hg hh)
        (SSet.ConnectingMap.connectingPtSimplexRep p e hb σ)).RelStruct₀
      (SSet.ConnectingMap.connectingPtSimplexRep p' e' hb' (SSet.PtSimplex.map h hh σ))) :=
  SSet.ConnectingMap.connectingPtSimplexRep_naturality_rel g h hc hg hh σ
