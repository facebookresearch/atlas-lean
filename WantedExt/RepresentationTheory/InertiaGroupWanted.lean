/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.RepresentationTheory.Intertwining

@[expose] public noncomputable section

universe u v w x

namespace WantedExt.RepresentationTheory.InertiaGroup

/-- Given an action `a` of `G` on `N` by automorphisms and a representation `ρ` of `N`,
the twist of `ρ` by `g : G` is the representation in which `n : N` acts as `ρ (a g n)`. -/
def twist {k : Type u} {G : Type v} {N : Type w} {W : Type x} [Field k] [Group G]
    [Group N] [AddCommGroup W] [Module k W] (a : G →* MulAut N) (ρ : Representation k N W)
    (g : G) : Representation k N W :=
  ρ.comp (a g).toMonoidHom

@[simp]
theorem twist_apply {k : Type u} {G : Type v} {N : Type w} {W : Type x} [Field k] [Group G]
    [Group N] [AddCommGroup W] [Module k W] (a : G →* MulAut N) (ρ : Representation k N W)
    (g : G) (n : N) (w : W) :
    twist a ρ g n w = ρ (a g n) w :=
  rfl

/-- For a representation of a normal subgroup, its twist by `g` uses conjugation by `g` as
the automorphism of the subgroup. -/
abbrev normalTwist {k : Type u} {G : Type v} {W : Type x} [Field k] [Group G]
    (N : Subgroup G) [N.Normal] [AddCommGroup W] [Module k W] (ρ : Representation k N W)
    (g : G) : Representation k N W :=
  twist (MulAut.conjNormal (G := G) (H := N)) ρ g

/-- In the normal-subgroup specialization, twisting sends `n` to `g * n * g⁻¹` before applying
the original representation. -/
@[simp]
theorem normalTwist_apply {k : Type u} {G : Type v} {W : Type x} [Field k] [Group G]
    (N : Subgroup G) [N.Normal] [AddCommGroup W] [Module k W] (ρ : Representation k N W)
    (g : G) (n : N) (w : W) :
    normalTwist N ρ g n w =
      ρ ⟨g * (n : G) * g⁻¹, Subgroup.Normal.conj_mem n.1 n.2 g⟩ w :=
  rfl

/-- **Inertia group of a module.** Let a group `G` act on a group `N` by automorphisms
`a : G →* MulAut N`, and let `ρ` be a representation of `N` on a vector space `W` over a field
`k`. The twist `W^g` has representation `twist a ρ g`, so `n : N` acts on it as `ρ (a g n)`.
Construct the subgroup `I_G(W)` whose members are exactly the `g : G` for which `W^g` and `W`
are equivalent as `k`-linear representations of `N`. When `N` is a normal subgroup of `G`,
`normalTwist` specializes the action to `MulAut.conjNormal`, under which `n` has ambient value
`g * n * g⁻¹`.

Source: [F. Szechtman, *Clifford theory for infinite dimensional modules*
(§3, Lemma 3.1 and the following paragraph, p. 4)][szechtman2017clifford]. -/
public def_wanted inertiaGroup {k : Type u} {G : Type v} {N : Type w} {W : Type x} [Field k]
    [Group G] [Group N] [AddCommGroup W] [Module k W] (a : G →* MulAut N)
    (ρ : Representation k N W) :
    { I : Subgroup G // ∀ g : G, g ∈ I ↔ Nonempty ((twist a ρ g).Equiv ρ) }

end WantedExt.RepresentationTheory.InertiaGroup
