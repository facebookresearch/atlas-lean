/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Constructions.SumProd
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FinCases

/-!
# A polygonal model for the free surface half-turn

There are two lifts of a surface polygon. Each handle contributes a commutator. Only the
first handle's first letter switches sheets. A closed polygon is assembled from radial
sectors: collapse the inner ends to one center, and join consecutive radial sides. The outer
ends attach to the graph by the indicated letters, with their signs.
-/

@[expose] public noncomputable section

open scoped unitInterval
open Topology

namespace SurfaceHalfTurn

variable (g : ℕ)
abbrev Handle := Fin (g + 1)
abbrev Piece := Unit ⊕ (Handle g × Bool × I) ⊕ (Handle g × Fin 4 × I × I)
abbrev Raw := Bool × Piece g

abbrev vtx (s : Bool) : Raw g := (s, .inl ())
abbrev edge (s : Bool) (k : Handle g) (e : Bool) (u : I) : Raw g := (s, .inr (.inl (k, e, u)))
abbrev sector (s : Bool) (k : Handle g) (j : Fin 4) (u r : I) : Raw g :=
  (s, .inr (.inr (k, j, u, r)))

def target (s : Bool) (k : Handle g) (e : Bool) := if k = 0 ∧ e = false then !s else s

def letter : Fin 4 → Bool := ![false, true, false, true]
def positive (j : Fin 4) : Bool := decide (j.val < 2)
def edgeSheet (s : Bool) (k : Handle g) (j : Fin 4) := if k = 0 ∧ j = 1 then !s else s

def parameter (j : Fin 4) (u : I) : I := if positive j then u else unitInterval.symm u

def nextHandle (k : Handle g) (j : Fin 4) := if j = 3 then k + 1 else k

inductive Glue : Raw g → Raw g → Prop
  | start (s k e) : Glue (edge g s k e 0) (vtx g s)
  | finish (s k e) : Glue (edge g s k e 1) (vtx g (target g s k e))
  | center (s k j u) : Glue (sector g s k j u 0) (sector g s 0 0 0 0)
  | radial (s k j r) : Glue (sector g s k j 1 r) (sector g s (nextHandle g k j) (j + 1) 0 r)
  | rim (s k j u) : Glue (sector g s k j u 1)
      (edge g (edgeSheet g s k j) k (letter j) (parameter j u))

abbrev Space := Quot (Glue g)

def flipRaw (z : Raw g) : Raw g := (!z.1, z.2)

private lemma flip_target (s k e) : target g (!s) k e = !(target g s k e) := by
  unfold target; split_ifs <;> rfl

private lemma flip_sheet (s k j) : edgeSheet g (!s) k j = !(edgeSheet g s k j) := by
  unfold edgeSheet; split_ifs <;> rfl

lemma flip_rel {z w : Raw g} (h : Glue g z w) : Glue g (flipRaw g z) (flipRaw g w) := by
  cases h with
  | start s k e => exact .start (!s) k e
  | finish s k e => simpa only [flipRaw, flip_target] using Glue.finish (g := g) (!s) k e
  | center s k j u => exact .center (!s) k j u
  | radial s k j r => exact .radial (!s) k j r
  | rim s k j u => simpa only [flipRaw, flip_sheet] using Glue.rim (g := g) (!s) k j u

/-- **Sheet exchange on the two lifted surface polygons.** Lift the boundary word consisting
of one commutator per handle to two sheets, with only the first crossing letter interchanging
them. Swapping the two labels gives a homeomorphism of the glued polygons. It exchanges the
two vertices, the two lifts of each directed edge, and the two oriented faces.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Example 2C.4, printed pp. 181–182, for the half-turn and
its handle exchanges. The lifted polygon model is constructed here. -/
def rotation : Space g ≃ₜ Space g := by
  let f := Quot.map (flipRaw g) (fun _ _ h => flip_rel g h)
  have inv : Function.Involutive f := by rintro ⟨s, p⟩; cases s <;> rfl
  have hn : Continuous (Bool.not : Bool → Bool) := continuous_of_discreteTopology
  have cont : Continuous f := continuous_quot_lift _
    (continuous_quot_mk.comp ((hn.comp continuous_fst).prodMk continuous_snd))
  exact ⟨⟨f, f, inv, inv⟩, cont, cont⟩

lemma rotation_mk (s : Bool) (p : Piece g) : rotation g (Quot.mk _ (s, p)) =
    Quot.mk _ (!s, p) := by rfl

private def edgeLabel (s : Bool) (k : Handle g) (e : Bool) (u : I) :=
  if u = 1 then target g s k e else s

private lemma seam_labels (s : Bool) (k : Handle g) (j : Fin 4) :
    edgeLabel g (edgeSheet g s k j) k (letter j) (parameter j 1) =
      edgeLabel g (edgeSheet g s (nextHandle g k j) (j + 1)) (nextHandle g k j) (letter (j + 1))
        (parameter (j + 1) 0) := by
  fin_cases j <;> by_cases h : k = 0 <;>
    simp [edgeLabel, edgeSheet, parameter, positive, letter, target, nextHandle, h]

private def labelRaw (z : Raw g) : Bool := match z with
  | (s, .inl _) => s
  | (s, .inr (.inl (k, e, u))) => edgeLabel g s k e u
  | (s, .inr (.inr (k, j, u, r))) =>
    if r = 1 then edgeLabel g (edgeSheet g s k j) k (letter j) (parameter j u) else s

private lemma label_rel {z w : Raw g} (h : Glue g z w) : labelRaw g z = labelRaw g w := by
  cases h with
  | start s k e => simp [labelRaw, edgeLabel]
  | finish s k e => simp [labelRaw, edgeLabel]
  | center s k j u => simp [labelRaw]
  | radial s k j r => by_cases h : r = 1 <;> simp [labelRaw, h, seam_labels]
  | rim s k j u => simp [labelRaw]

private def label : Space g → Bool := Quot.lift (labelRaw g) fun _ _ h => label_rel g h

private lemma label_flip (s : Bool) (p : Piece g) : labelRaw g (!s, p) = !(labelRaw g (s, p)) := by
  rcases p with _ | ⟨k, e, u⟩ | ⟨k, j, u, r⟩
  · rfl
  · simp only [labelRaw, edgeLabel, flip_target]; split_ifs <;> rfl
  · simp only [labelRaw, edgeLabel, flip_sheet, flip_target]; split_ifs <;> rfl

/-- **The surface sheet exchange has no fixed point.** In the lifted polygon quotient the
half-turn is an involution and fixes no point, including the vertices and the identified
boundary edges.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Example 2C.4, printed pp. 181–182, for the fixed-point-free
surface half-turn. The verification on this polygon quotient is derived here. -/
theorem free_involution (p : Space g) : rotation g (rotation g p) = p ∧ rotation g p ≠ p := by
  obtain ⟨s, q⟩ := p; constructor
  · rw [rotation_mk, rotation_mk, Bool.not_not]
  · intro h; apply_fun label g at h; rw [rotation_mk] at h
    change labelRaw g (!s, q) = labelRaw g (s, q) at h
    rw [label_flip] at h; exact Bool.not_ne_self _ h

abbrev pt (z : Raw g) : Space g := Quot.mk _ z

private lemma interval_joined (u v : I) : Joined u v :=
  (isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)).joined u v

private lemma vertex_joined (s : Bool) : Joined (pt g (vtx g s)) (pt g (vtx g false)) := by
  cases s with
  | false => exact Joined.refl _
  | true =>
    let f := fun u : I => pt g (edge g true 0 false u)
    have hc : Continuous f := continuous_quot_mk.comp (by unfold edge; fun_prop)
    have h := (interval_joined 0 1).map hc
    have h₀ : f 0 = pt g (vtx g true) := Quot.sound (.start ..)
    have h₁ : f 1 = pt g (vtx g false) := Quot.sound (Glue.finish true (0 : Handle g) false)
    rwa [h₀, h₁] at h

private lemma edge_joined (s k e u) : Joined (pt g (edge g s k e u)) (pt g (vtx g false)) := by
  let f := fun v : I => pt g (edge g s k e v)
  have hc : Continuous f := continuous_quot_mk.comp (by unfold edge; fun_prop)
  have h := (interval_joined u 0).map hc
  have hs : f 0 = pt g (vtx g s) := Quot.sound (.start ..)
  rw [hs] at h; exact h.trans (vertex_joined g s)

instance pathConnectedSpace : PathConnectedSpace (Space g) where
  nonempty := ⟨pt g (vtx g false)⟩
  joined a b := by
    have h (p : Space g) : Joined p (pt g (vtx g false)) := by
      obtain ⟨s,q⟩ := p
      rcases q with _ | ⟨k,e,u⟩ | ⟨k,j,u,r⟩
      · exact vertex_joined g s
      · exact edge_joined g s k e u
      · let f := fun v : I => pt g (sector g s k j u v)
        have hc : Continuous f := continuous_quot_mk.comp (by unfold sector; fun_prop)
        have hr : f 1 = pt g (edge g (edgeSheet g s k j) k (letter j) (parameter j u)) :=
          Quot.sound (.rim ..)
        have he := (interval_joined r 1).map hc; rw [hr] at he
        exact he.trans (edge_joined g _ _ _ _)
    exact (h a).trans (h b).symm

abbrev BaseGlue (p q : Piece g) := ∃ a b : Bool, Glue g (a,p) (b,q)
abbrev Base := Quot (BaseGlue g)

def projection : C(Space g, Base g) where
  toFun := Quot.map Prod.snd (fun _ _ h => ⟨_, _, h⟩)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_snd)

lemma projection_mk (s : Bool) (q : Piece g) : projection g (pt g (s,q)) = Quot.mk _ q := rfl

theorem quotient_projection : IsQuotientMap (projection g) :=
  IsQuotientMap.of_comp (continuous_quot_mk (r := Glue g)) (projection g).continuous
    ((isQuotientMap_quot_mk (r := BaseGlue g)).comp (isQuotientMap_snd (X := Bool)))

private def orbit : Setoid (Space g) where
  r a b := a = b ∨ rotation g a = b
  iseqv := ⟨fun _ => Or.inl rfl, fun {a b} h => by
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (free_involution g a).1, fun {a b c} h k => by
    rcases h with rfl | rfl
    · exact k
    · rcases k with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (free_involution g a).1.symm⟩

private def orbitPoint (q : Piece g) : Quotient (orbit g) := ⟦pt g (false,q)⟧

private lemma orbit_mk (s : Bool) (q : Piece g) :
    Quotient.mk (orbit g) (pt g (s,q)) = orbitPoint g q := by
  cases s
  · rfl
  · exact Quotient.sound (show _ = _ ∨ rotation g _ = _ from Or.inr (rotation_mk g true q))

/-- **Fibers of the polygon projection are half-turn orbits.** Forgetting the sheet
label maps the lifted polygon onto the polygon with the underlying commutator identifications.
Two points project to the same point precisely when they agree or differ by the half-turn.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Example 2C.4, printed pp. 181–182, for the free rotation.
The fiber calculation for the explicit polygon presentation is derived here. -/
theorem fiber (a b : Space g) : projection g a = projection g b ↔ a = b ∨ rotation g a = b := by
  let f : Base g → Quotient (orbit g) := Quot.lift (orbitPoint g) (by
    rintro u v ⟨s,t,h⟩; rw [← orbit_mk g s u, ← orbit_mk g t v, show pt g (s,u) = pt g (t,v)
      from Quot.sound h])
  have h (p : Space g) : f (projection g p) = Quotient.mk (orbit g) p := by
    obtain ⟨s,q⟩ := p; exact (orbit_mk g s q).symm
  constructor
  · intro e; exact Quotient.exact ((h a).symm.trans ((congrArg f e).trans (h b)))
  · rintro (rfl | rfl)
    · rfl
    · obtain ⟨s,q⟩ := a; rfl

lemma fiber_card (b : Base g) : Nat.card {z : Space g // projection g z = b} = 2 := by
  obtain ⟨p, rfl⟩ := (quotient_projection g).surjective b
  let a : {z : Space g // projection g z = projection g p} := ⟨p, rfl⟩
  let c : {z : Space g // projection g z = projection g p} :=
    ⟨rotation g p, ((fiber g p _).mpr (Or.inr rfl)).symm⟩
  let f (s : Bool) := if s then c else a
  have h : a ≠ c := fun e => (free_involution g p).2 (congrArg Subtype.val e).symm
  have hi : Function.Injective f := by rintro (_|_) (_|_) <;> simp [f, h, Ne.symm h]
  have hs : Function.Surjective f := by
    rintro ⟨z,hz⟩; rcases (fiber g p z).mp hz.symm with e | e
    · exact ⟨false, Subtype.ext e⟩
    · exact ⟨true, Subtype.ext e⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩).symm).trans (by simp)

end SurfaceHalfTurn
