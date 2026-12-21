/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Coloring the connected components
-/

public noncomputable section
open Set Function Topology TopologicalSpace Filter
namespace ContinuousMap.DiscreteTarget

variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D]

/-- **Maps to totally disconnected targets are component colorings when components are open.**
When the component quotient is discrete, giving a continuous map to a totally disconnected
space is equivalent to choosing its value independently on each component. The inverse pulls
a coloring back along the component projection. In particular this works for finitely many
components and a discrete target.

Source: Derived in connection with the counting problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §25x, Problem 25.6x, printed p. 135.
-/
@[expose]
def colorChart (X D : Type*) [TopologicalSpace X] [TopologicalSpace D] [TotallyDisconnectedSpace D]
    [DiscreteTopology (ConnectedComponents X)] : C(X, D) ≃ (ConnectedComponents X → D) where
  toFun f := f.continuous.connectedComponentsLift
  invFun u := ⟨u ∘ (↑), continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe⟩
  left_inv _ := by ext; rfl
  right_inv u := funext <| ConnectedComponents.surjective_coe.forall.mpr fun _ => rfl

lemma color_read [TotallyDisconnectedSpace D] [DiscreteTopology (ConnectedComponents X)]
    (f : C(X, D)) (x : X) : colorChart X D f (x : ConnectedComponents X) = f x := rfl

lemma color_pull [TotallyDisconnectedSpace D] [DiscreteTopology (ConnectedComponents X)]
    (u : ConnectedComponents X → D) (x : X) : (colorChart X D).symm u x = u x := rfl

lemma infinite_clopens [Infinite (ConnectedComponents X)] : Infinite (Clopens X) := by
  by_contra! h; let n := Nat.card (Clopens X)
  obtain ⟨U,hU,hn,hd,_⟩ := ConnectedComponents.exists_fun_isClopen_of_infinite X (n+1) (by omega)
  let c (i : Fin (n+1)) : Clopens X := ⟨U i,hU i⟩
  have inj : Injective c := by
    intro i j e; by_contra ne; obtain ⟨x,hx⟩ := hn i
    have eq : U i = U j := congrArg SetLike.coe e
    exact Set.disjoint_left.mp (hd ne) hx (eq ▸ hx)
  have m := Nat.card_le_card_of_injective c inj; rw [Nat.card_fin] at m; omega

def clopens_binary (X : Type*) [TopologicalSpace X] : C(X, Fin 2) ≃ Clopens X := by
  classical
  let e : C(X, Fin 2) ≃ LocallyConstant X (Fin 2) :=
    { toFun := fun f => ⟨f,(IsLocallyConstant.iff_continuous _).mpr f.continuous⟩
      invFun := fun f => f.toContinuousMap
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (LocallyConstant.equivClopens X)

end ContinuousMap.DiscreteTarget
