/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SemiSimplicialObject.PairedTriangleInterior

/-! # Ordinary-import checks on the branching and its triangle quotient -/

noncomputable section

open PairedTriangles Convexity Function CategoryTheory

universe u

variable {T : Type u} (P : Pairing T) (r : T → Equiv.Perm (Fin 3))
local notation "Δ" k:arg => StdSimplex ℝ (Fin (k + 1))

example [Finite T] : ∃ c : T × Fin 3 → Bool,
    (∀ d, c (P.mate d) = (c d ^^ P.flip d)) ∧ ∀ t, ∃ i j : Fin 3, c (t, i) ≠ c (t, j) :=
  P.directions
example [Finite T] : ∃ q : T → Equiv.Perm (Fin 3), P.Compatible q := P.branching
example (m : T × Fin 3 → T × Fin 3) (b : Involutive m) (s : ∀ d, m d ≠ d)
    (g : T × Fin 3 → Equiv.Perm (Fin 2)) (h : ∀ d, g (m d) = (g d).symm) (d : T × Fin 3) :
    turn ((Pairing.ofEndpoints m b s g h).flip d) 0 = g d 0 :=
  Pairing.ofEndpoints_parameter m b s g h d 0
example (p : Equiv.Perm (Fin 3)) (i : Fin 3) (j : Fin 2) :
    orderedSide p i (turn (!(Pairing.forward p i)) j) = p (side i j) := side_in_rank p i j
example (h : P.Compatible r) (d : T × Fin 3) (j : Fin 2) :
    turn (!(Pairing.forward (r (P.mate d).1) (P.mate d).2)) j =
      turn (P.flip d) (turn (!(Pairing.forward (r d.1) d.2)) j) := P.matched_parameter r h d j
example (d : T × Fin 3) :
    P.label r d.1 (orderedSide (r d.1) d.2) =
      P.label r (P.mate d).1 (orderedSide (r (P.mate d).1) (P.mate d).2) := P.paired_edges r d
example (t : T) (e : Fin 2 ↪o Fin 3) : P.restrict r e (P.triangle r t) = P.label r t e :=
  P.triangle_subface r t e
example : T ≃ P.Cell r 2 := P.topEquiv r
example : Bijective (P.triangle r) := by
  rw [← show ⇑(P.topEquiv r) = P.triangle r from funext (P.topEquiv_apply r)]
  exact (P.topEquiv r).bijective
example (t : T) : (P.topEquiv r).symm (P.triangle r t) = t := by
  rw [← P.topEquiv_apply r t, Equiv.symm_apply_apply]
example (k : ℕ) : IsEmpty (P.Cell r (k + 3)) := inferInstance
example : SemiSimplicialObject (Type u) := P.diagram r
example (d : T × Fin 3) (w : Δ 1) : P.point d.1 (w.map (side d.2)) =
    P.point (P.mate d).1 ((w.map (turn (P.flip d))).map (side (P.mate d).2)) := P.edge_points d w
example (h : P.Compatible r) : P.Realization r ≃ₜ P.Space := P.realizationHomeo r h
example (h : P.Compatible r) (c : P.Cell r 2) (w : Δ 2) :
    P.realizationHomeo r h (P.piece r c w) = P.chart r h c w := P.marked_chart r h c w
example (h : P.Compatible r) (t : T) (e : Fin 2 ↪o Fin 3) (w : Δ 1) :
    P.chart r h (P.label r t e) w = P.point t ((w.map e).map (r t).symm) := P.chart_label r h t e w
example (h : P.Compatible r) {k l : ℕ} (c : P.Cell r l) (f : Fin (k + 1) ↪o Fin (l + 1))
    (w : Δ k) : P.chart r h (P.restrict r f c) w = P.chart r h c (w.map f) :=
  P.chart_restrict r h c f w
example (h : P.Compatible r) :
    Bijective (fun z : P.InteriorPoint r ↦ P.chart r h z.cell z.weight) := P.interior_bijective r h
example (h : P.Compatible r) (A : Set P.Space) : IsOpen A ↔
    ∀ k (c : P.Cell r k), IsOpen ((P.chart r h c) ⁻¹' A) := P.weak_topology r h A

-- Each triangle pairs two of its own sides. The third sides pair to one another.
private def partner (d : Bool × Fin 3) : Bool × Fin 3 :=
  if d.2 = 2 then (!d.1, 2) else (d.1, if d.2 = 0 then 1 else 0)
private def twist (d : Bool × Fin 3) : Bool := if d.2 = 2 then true else d.1
private def selfPaired : Pairing Bool where
  mate := partner
  back := (by decide : ∀ d, partner (partner d) = d)
  other := by decide
  flip := twist
  sameFlip := by decide

example : selfPaired.mate (true, 0) = (true, 1) := rfl
example : selfPaired.flip (true, 0) = true := rfl
example : selfPaired.flip (false, 0) = false := rfl
example : ∃ ranks : Bool → Equiv.Perm (Fin 3), selfPaired.Compatible ranks := selfPaired.branching
example : ∃ ranks : Bool → Equiv.Perm (Fin 3), ∃ h : selfPaired.Compatible ranks,
    Bijective (fun z : selfPaired.InteriorPoint ranks ↦
      selfPaired.chart ranks h z.cell z.weight) := by
  obtain ⟨ranks, h, uniquePoint, _, _⟩ := selfPaired.delta_complex
  exact ⟨ranks, h, uniquePoint⟩
