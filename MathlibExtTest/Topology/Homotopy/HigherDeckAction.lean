/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.HigherDeckAction
import Mathlib.Tactic

noncomputable section
open Topology HigherDeck HomotopyGroup MulOpposite Function
variable {E B : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]

-- A homotopy to the identity need not fix the chosen sheet. Its track supplies exactly
-- the correction in the deck action, so the deck transformation acts trivially.
private theorem trivialOfMovingHomotopy (p : E → B) (e : E) (d : deck p)
    (H : (ContinuousMap.id E).Homotopy (⟨d.val, d.val.continuous⟩ : C(E, E)))
    (n : ℕ) (a : π_ (n + 1) E e) : deckAction p n e d a = a := by
  induction a using Quotient.inductionOn with | h u =>
    apply (deckAction_iff d (H.evalAt e) _ _).mpr
    let v := GenLoop.mapOfEq (⟨d.val, d.val.continuous⟩ : C(E, E)) (x := e) rfl u
    let K : u.val.Homotopy v.val :=
      { toFun := fun z ↦ H (z.1, u z.2)
        continuous_toFun := H.continuous.comp (continuous_fst.prodMk (u.val.continuous.comp
          continuous_snd))
        map_zero_left z := H.apply_zero (u z)
        map_one_left z := H.apply_one (u z) }
    exact ⟨u, v, rfl, rfl, K, fun t z hz ↦ congrArg (fun a ↦ H (t, a)) (u.2 z hz)⟩

-- Test against an arbitrary downstairs class, rather than assuming that a particular
-- cube was presented as a projection. The covering isomorphism supplies the lift.
example [TopologicalSpace B] [LocallyPathConnectedSpace E] (p : C(E, B)) (hp : IsCoveringMap p)
    (hs : Surjective p) (e : E) (n : ℕ) (g : FundamentalGroup B (p e))
    (a : π_ (n + 2) B (p e))
    (h : ∀ d : deck p, (ContinuousMap.id E).Homotopic (⟨d.val, d.val.continuous⟩ : C(E, E))) :
    loopAction (n + 1) (p e) (op g) a = a := by
  obtain ⟨v, rfl⟩ := (hp.mapOfEq_bijective (N := Fin (n + 2)) e).surjective a
  let d := (hp.fundamentalGroupMulEquivDeck hs ⟨e, rfl⟩ g).unop
  exact (covering_action p hp hs e n g v).symm.trans
    (congrArg (mapOfEq (N := Fin (n + 2)) p (x := e) rfl)
      (trivialOfMovingHomotopy p e d (h d).some _ v))

end
