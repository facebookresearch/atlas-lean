/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Topology.Algebra.MulAction
public import MathlibExt.GroupTheory.GroupAction.CommutingAbelianAction

/-!
# Principal homogeneous sets with a commuting group action and their homomorphisms

Let `G` be a group and `M` a commutative group acting on a nonempty set `X`, the two actions
commuting, with `M` acting freely (`IsCancelSMul M X`) and transitively: `X` is a principal
homogeneous set under `M` with a compatible action of `G`. `MulAction.commutingHom G M X`, from
`MathlibExt.GroupTheory.GroupAction.CommutingAbelianAction`, is the homomorphism `G →* M` with
`commutingHom G M X g • x = g • x`.

* Two such sets are isomorphic, by a bijection equivariant for both actions, exactly when their
  homomorphisms agree (`MulAction.exists_equivariant_equiv_iff_commutingHom_eq`).
* Every homomorphism `ρ : G →* M` arises, from `M` with `G` acting through `ρ`
  (`MulAction.TorsorOfHom`, `MulAction.commutingHom_torsorOfHom`). So the isomorphism classes
  correspond to the homomorphisms `G →* M`.
* If `G` and `X` are topological, `X` discrete and the action of `G` continuous, then
  `commutingHom G M X` is continuous for every topology on `M`
  (`MulAction.continuous_commutingHom`). This file does not show that a continuous homomorphism
  arises from a continuous action on a discrete set.

For `G = π₁(S, s̄)` acting on the geometric fibres of the coverings of a connected scheme `S`, these
results are the group-theoretic core of the classification of torsors under a finite commutative
group `M` by `Hom_cont(π₁(S, s̄), M)` (Milne, Example 11.3, p. 78, for the étale application); the
classification itself is not proved here.

The hypotheses hold for Mathlib's multiplicative `Torsor M X` (`MulAction.isCancelSMul_of_torsor`,
`MulAction.isPretransitive_of_torsor`, with `Torsor.nonempty`).

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XI, §5,
  pp. 230–231 of the annotated edition (Documents Mathématiques 3, SMF, 2003),
  arXiv:math/0206203v2.
* J. S. Milne, *Lectures on Étale Cohomology*, version 2.21 (2013), Example 11.3, p. 78, for the
  étale application, <https://www.jmilne.org/math/CourseNotes/LEC.pdf>.
-/

@[expose] public section

noncomputable section

namespace MulAction

section Torsor

variable {M X : Type*} [Group M] [Torsor M X]

-- Mathlib's multiplicative `Torsor M X` is a nonempty free transitive `M`-set. The results below
-- take freeness (`IsCancelSMul`), transitivity and nonemptiness of an `M`-action directly, as
-- `commutingHom` does, since they need a second, commuting action of `G` and use no `SDiv`;
-- these two lemmas let them apply to a `Torsor M X` (with `Torsor.nonempty`).
theorem isCancelSMul_of_torsor : IsCancelSMul M X :=
  ⟨fun _ _ c h => smul_right_cancel c h⟩

-- See `isCancelSMul_of_torsor`.
theorem isPretransitive_of_torsor : IsPretransitive M X :=
  ⟨fun x y => ⟨y /ₛ x, sdiv_smul y x⟩⟩

end Torsor

-- In a free transitive `M`-set, `m ↦ m • x` is a bijection.
theorem bijective_smul_of_isCancelSMul {M X : Type*} [Group M] [MulAction M X]
    [IsPretransitive M X] [IsCancelSMul M X] (x : X) :
    Function.Bijective fun m : M => m • x :=
  ⟨fun a b h => IsCancelSMul.right_cancel a b x h, fun y => exists_smul_eq M x y⟩

variable {G M X : Type*} [Group G] [CommGroup M] [MulAction G X] [MulAction M X]
  [SMulCommClass G M X]

/-- **The homomorphism of a continuous action on a discrete set is continuous.** Let `G` be a group
with a topology and `M` a commutative group with any topology, acting by commuting actions on a
nonempty discrete space `X`, `M` freely (`IsCancelSMul`) and transitively, and `G` continuously
(`ContinuousSMul G X`). Then the homomorphism `MulAction.commutingHom G M X : G →* M` is
continuous. -/
theorem continuous_commutingHom [TopologicalSpace G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] [TopologicalSpace M] [IsPretransitive M X] [IsCancelSMul M X]
    [Nonempty X] : Continuous (commutingHom G M X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let a := Equiv.ofBijective _ (bijective_smul_of_isCancelSMul (M := M) x₀)
  have hφ : ⇑(commutingHom G M X) = a.symm ∘ fun g : G => g • x₀ := by
    funext g
    apply a.injective
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    exact commutingHom_smul g x₀
  rw [hφ]
  exact continuous_of_discreteTopology.comp (continuous_id.smul continuous_const)

/-- **Principal homogeneous sets with a commuting action are determined up to isomorphism by their
homomorphisms.** Let `G` be a group and `M` a commutative group, and let `X` and `Y` be nonempty
sets on which `G` and `M` act by commuting actions, `M` freely (`IsCancelSMul`) and transitively.
Write `ρ_X = MulAction.commutingHom G M X` and `ρ_Y = MulAction.commutingHom G M Y` for the
homomorphisms `G →* M` with `g • x = ρ_X g • x` and `g • y = ρ_Y g • y`. Then there is a bijection
`X ≃ Y` equivariant for both actions exactly when `ρ_X = ρ_Y`.

Source: A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XI, §5,
pp. 230–231 of the annotated edition (Documents Mathématiques 3, SMF, 2003), arXiv:math/0206203v2;
for the étale application, J. S. Milne, *Lectures on Étale Cohomology*, version 2.21 (2013),
Example 11.3, p. 78. -/
theorem exists_equivariant_equiv_iff_commutingHom_eq {Y : Type*} [MulAction G Y] [MulAction M Y]
    [SMulCommClass G M Y] [IsPretransitive M X] [IsCancelSMul M X] [Nonempty X]
    [IsPretransitive M Y] [IsCancelSMul M Y] [Nonempty Y] :
    (∃ e : X ≃ Y, (∀ (g : G) (x : X), e (g • x) = g • e x) ∧
        ∀ (m : M) (x : X), e (m • x) = m • e x) ↔
      commutingHom G M X = commutingHom G M Y := by
  constructor
  · rintro ⟨e, heG, heM⟩
    ext g
    obtain ⟨x⟩ := ‹Nonempty X›
    apply IsCancelSMul.right_cancel _ _ (e x)
    rw [commutingHom_smul (S := Y) g (e x), ← heM, commutingHom_smul g x]
    exact heG g x
  · intro hρ
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    let aX := Equiv.ofBijective _ (bijective_smul_of_isCancelSMul (M := M) x₀)
    let aY := Equiv.ofBijective _ (bijective_smul_of_isCancelSMul (M := M) y₀)
    have hM : ∀ (m : M) (x : X), aX.symm (m • x) = m * aX.symm x := by
      intro m x
      apply aX.injective
      rw [Equiv.apply_symm_apply]
      change m • x = (m * aX.symm x) • x₀
      rw [mul_smul]
      change m • x = m • aX (aX.symm x)
      rw [Equiv.apply_symm_apply]
    refine ⟨aX.symm.trans aY, fun g x => ?_, fun m x => ?_⟩
    · change aX.symm (g • x) • y₀ = g • (aX.symm x • y₀)
      rw [← commutingHom_smul (C := M) g x, hM, ← commutingHom_smul (C := M) g (aX.symm x • y₀),
        hρ, mul_smul]
    · change aX.symm (m • x) • y₀ = m • (aX.symm x • y₀)
      rw [hM, mul_smul]

/-- **The principal homogeneous set of a homomorphism.** For a group `G`, a commutative group `M`
and a homomorphism `ρ : G →* M`, `TorsorOfHom ρ` is `M`, on which `M` acts by left multiplication
and `G` acts through `ρ` by left multiplication, `g • x = ρ g * x`; the instances below show that it
is nonempty, that the two actions commute and that `M` acts freely and transitively. `G` and `M`
must be different types: for `G = M` the two actions are both instances of
`MulAction M (TorsorOfHom ρ)`, and instance search picks the action through `ρ`; supply the actions
explicitly in that case. -/
def TorsorOfHom (_ρ : G →* M) : Type _ := M

namespace TorsorOfHom

variable (ρ : G →* M)

instance : MulAction M (TorsorOfHom ρ) := Monoid.toMulAction M

instance : MulAction G (TorsorOfHom ρ) := MulAction.compHom M ρ

instance : Nonempty (TorsorOfHom ρ) := ⟨(1 : M)⟩

instance : SMulCommClass G M (TorsorOfHom ρ) :=
  ⟨fun g m (x : M) => show ρ g * (m * x) = m * (ρ g * x) from mul_left_comm _ _ _⟩

instance : IsPretransitive M (TorsorOfHom ρ) := inferInstanceAs (IsPretransitive M M)

instance : IsCancelSMul M (TorsorOfHom ρ) := inferInstanceAs (IsCancelSMul M M)

end TorsorOfHom

/-- **Every homomorphism arises.** For a group `G`, a commutative group `M` and a homomorphism
`ρ : G →* M`, the homomorphism `MulAction.commutingHom G M (TorsorOfHom ρ)` attached to
`TorsorOfHom ρ` is `ρ`. -/
theorem commutingHom_torsorOfHom (ρ : G →* M) : commutingHom G M (TorsorOfHom ρ) = ρ := by
  ext g
  apply IsCancelSMul.right_cancel _ _ (show TorsorOfHom ρ from (1 : M))
  rw [commutingHom_smul]
  rfl

end MulAction
