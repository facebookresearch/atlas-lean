/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Topology.Algebra.MulAction
public import MathlibExt.GroupTheory.KuroshRank

/-!
# Principal homogeneous sets with a commuting group action and homomorphisms

Let `G` be a group and `M` a commutative group acting on a nonempty set `X`, the two actions
commuting, with `M` acting freely and transitively: `X` is a principal homogeneous set under `M`
with a compatible action of `G`.

* There is a unique homomorphism `ρ : G →* M` with `g • x = ρ g • x` for all `g` and `x`
  (`MulAction.torsorHom`, `MulAction.smul_eq_torsorHom_smul`, `MulAction.torsorHom_unique`);
  `ρ g` does not depend on `x` because `M` is commutative.
* If `G` and `X` are topological, `X` discrete and the action of `G` continuous, then `ρ` is
  continuous for every topology on `M` (`MulAction.continuous_torsorHom`).
* Two such sets are isomorphic, by a bijection equivariant for both actions, exactly when their
  homomorphisms agree (`MulAction.nonempty_equiv_iff_torsorHom_eq`), and every homomorphism
  `ρ : G →* M` arises, from `M` with `G` acting through `ρ` (`MulAction.TorsorOfHom`,
  `MulAction.torsorHom_torsorOfHom`). So the isomorphism classes correspond to the homomorphisms
  `G →* M`, and, for a profinite `G` and finite discrete sets, to the continuous ones.

For `G = π₁(X, x̄)` acting on the geometric fibre of a covering, this is the classification of
torsors under a finite commutative group `M` by `Hom_cont(π₁(X, x̄), M)`.

The freeness and transitivity hypotheses hold for Mathlib's multiplicative `Torsor M X`
(`MulAction.free_of_torsor`, `MulAction.isPretransitive_of_torsor`), and cancellation in a free
action is main's `GroupTheory.GraphTransversal.eq_of_smul_eq_smul_of_free`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XI, §5,
  pp. 230–231 of the annotated edition (Documents Mathématiques 3, SMF, 2003),
  arXiv:math/0206203v2.
* J. S. Milne, *Lectures on Étale Cohomology*, version 2.21 (2013), Example 11.3, p. 78,
  <https://www.jmilne.org/math/CourseNotes/LEC.pdf>.
-/

@[expose] public section

noncomputable section

namespace MulAction

section Torsor

variable {M X : Type*} [Group M] [Torsor M X]

-- Mathlib's multiplicative `Torsor M X` is a nonempty free transitive `M`-set, the setting of the
-- results below. They assume freeness, transitivity and nonemptiness of an `M`-action directly,
-- since they use no `SDiv` structure and need a second, commuting action of `G`; these two
-- lemmas let them apply to a `Torsor M X` (with `Torsor.nonempty`).
theorem free_of_torsor (m : M) (x : X) (h : m • x = x) : m = 1 := by
  have h1 := smul_sdiv (1 : M) x
  rw [one_smul] at h1
  rw [← smul_sdiv m x, h, h1]

-- See `free_of_torsor`.
theorem isPretransitive_of_torsor : IsPretransitive M X :=
  ⟨fun x y => ⟨y /ₛ x, sdiv_smul y x⟩⟩

end Torsor

variable {G M X : Type*} [Group G] [CommGroup M] [MulAction G X] [MulAction M X]
  [SMulCommClass G M X]

open GroupTheory.GraphTransversal (eq_of_smul_eq_smul_of_free)

-- In a free transitive `M`-set, `m ↦ m • x` is a bijection.
theorem bijective_smul_of_free [IsPretransitive M X]
    (hfree : ∀ (m : M) (x : X), m • x = x → m = 1) (x : X) :
    Function.Bijective fun m : M => m • x :=
  ⟨fun _ _ h => eq_of_smul_eq_smul_of_free hfree h, fun y => exists_smul_eq M x y⟩

-- If `g` moves one point as `m` does, it moves every point as `m` does, `M` being commutative.
theorem smul_eq_smul_of_smul_eq_smul [IsPretransitive M X] {g : G} {m : M} {x : X}
    (h : g • x = m • x) (y : X) : g • y = m • y := by
  obtain ⟨n, rfl⟩ := exists_smul_eq M x y
  rw [smul_comm g n x, h, smul_smul, smul_smul, mul_comm]

-- The homomorphism `G →* M` of a principal homogeneous `M`-set with a commuting `G`-action.
def torsorHom [IsPretransitive M X] [Nonempty X]
    (hfree : ∀ (m : M) (x : X), m • x = x → m = 1) : G →* M where
  toFun g := Classical.choose (exists_smul_eq M (Classical.arbitrary X) (g • Classical.arbitrary X))
  map_one' := by
    apply eq_of_smul_eq_smul_of_free hfree (v := Classical.arbitrary X)
    rw [Classical.choose_spec (exists_smul_eq M (Classical.arbitrary X) _), one_smul, one_smul]
  map_mul' g h := by
    set x₀ := Classical.arbitrary X
    have hc : ∀ g : G, Classical.choose (exists_smul_eq M x₀ (g • x₀)) • x₀ = g • x₀ :=
      fun g => Classical.choose_spec (exists_smul_eq M x₀ (g • x₀))
    apply eq_of_smul_eq_smul_of_free hfree (v := x₀)
    rw [hc, mul_smul]
    conv_rhs => rw [mul_comm, mul_smul, hc, ← smul_comm, hc]

-- `torsorHom` describes the action of `G` at every point.
theorem smul_eq_torsorHom_smul [IsPretransitive M X] [Nonempty X]
    (hfree : ∀ (m : M) (x : X), m • x = x → m = 1) (g : G) (x : X) :
    g • x = torsorHom hfree g • x :=
  smul_eq_smul_of_smul_eq_smul
    (Classical.choose_spec (exists_smul_eq M (Classical.arbitrary X)
      (g • Classical.arbitrary X))).symm x

-- `torsorHom` is the only homomorphism describing the action of `G`.
theorem torsorHom_unique [IsPretransitive M X] [Nonempty X]
    (hfree : ∀ (m : M) (x : X), m • x = x → m = 1) (ρ : G →* M)
    (hρ : ∀ (g : G) (x : X), g • x = ρ g • x) : ρ = torsorHom hfree := by
  ext g
  apply eq_of_smul_eq_smul_of_free hfree (v := Classical.arbitrary X)
  rw [← hρ, ← smul_eq_torsorHom_smul]

-- For a continuous action of `G` on a discrete `X`, `torsorHom` is continuous.
theorem continuous_torsorHom [TopologicalSpace G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] [TopologicalSpace M] [IsPretransitive M X] [Nonempty X]
    (hfree : ∀ (m : M) (x : X), m • x = x → m = 1) :
    Continuous (torsorHom (G := G) hfree) := by
  set x₀ := Classical.arbitrary X
  have hφ : ⇑(torsorHom (G := G) hfree) =
      (fun y => Classical.choose (exists_smul_eq M x₀ y)) ∘ fun g : G => g • x₀ := by
    funext g
    apply eq_of_smul_eq_smul_of_free hfree (v := x₀)
    rw [← smul_eq_torsorHom_smul]
    exact (Classical.choose_spec (exists_smul_eq M x₀ (g • x₀))).symm
  rw [hφ]
  exact continuous_of_discreteTopology.comp (continuous_id.smul continuous_const)

/-- **Principal homogeneous sets with a commuting action are classified by homomorphisms.** Let
`G` be a group and `M` a commutative group, and let `X` and `Y` be nonempty sets on which `G` and
`M` act by commuting actions, `M` freely and transitively. Write `ρ_X, ρ_Y : G →* M` for the
homomorphisms with `g • x = ρ_X g • x` and `g • y = ρ_Y g • y` (`MulAction.torsorHom`). Then there
is a bijection `X ≃ Y` equivariant for both actions exactly when `ρ_X = ρ_Y`. Every homomorphism
`ρ : G →* M` arises, from `M` with `G` acting through `ρ` (`MulAction.torsorHom_torsorOfHom`), so
the isomorphism classes of such sets correspond to the homomorphisms `G →* M`; for a topological
`G` acting continuously on a discrete set, `ρ` is continuous (`MulAction.continuous_torsorHom`).

For `G = π₁(S, a)` acting on the fibres of étale coverings of a connected scheme `S`, these sets
are the fibres of the principal coverings of `S` with group `M`, and the correspondence gives the
classification of torsors under a finite commutative group `M` by the continuous homomorphisms
`π₁(S, a) → M`.

Source: A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XI, §5,
pp. 230–231 of the annotated edition (Documents Mathématiques 3, SMF, 2003), arXiv:math/0206203v2;
for the statement, J. S. Milne, *Lectures on Étale Cohomology*, version 2.21 (2013), Example 11.3,
p. 78. -/
theorem nonempty_equiv_iff_torsorHom_eq {Y : Type*} [MulAction G Y] [MulAction M Y]
    [SMulCommClass G M Y] [IsPretransitive M X] [Nonempty X] [IsPretransitive M Y] [Nonempty Y]
    (hX : ∀ (m : M) (x : X), m • x = x → m = 1) (hY : ∀ (m : M) (y : Y), m • y = y → m = 1) :
    (∃ e : X ≃ Y, (∀ (g : G) (x : X), e (g • x) = g • e x) ∧
        ∀ (m : M) (x : X), e (m • x) = m • e x) ↔
      torsorHom (G := G) hX = torsorHom hY := by
  constructor
  · rintro ⟨e, heG, heM⟩
    ext g
    obtain ⟨x⟩ := ‹Nonempty X›
    apply eq_of_smul_eq_smul_of_free hY (v := e x)
    rw [← heM, ← smul_eq_torsorHom_smul, ← smul_eq_torsorHom_smul, heG]
  · intro hρ
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    let aX := Equiv.ofBijective _ (bijective_smul_of_free hX x₀)
    let aY := Equiv.ofBijective _ (bijective_smul_of_free hY y₀)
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
      rw [smul_eq_torsorHom_smul hX g x, hM, smul_eq_torsorHom_smul hY g (aX.symm x • y₀), hρ,
        mul_smul]
    · change aX.symm (m • x) • y₀ = m • (aX.symm x • y₀)
      rw [hM, mul_smul]

-- `M` with `G` acting through `ρ` by left multiplication, and `M` acting by left multiplication.
def TorsorOfHom (_ρ : G →* M) : Type _ := M

namespace TorsorOfHom

variable (ρ : G →* M)

instance : MulAction M (TorsorOfHom ρ) := Monoid.toMulAction M

instance : MulAction G (TorsorOfHom ρ) := MulAction.compHom M ρ

instance : Nonempty (TorsorOfHom ρ) := ⟨(1 : M)⟩

instance : SMulCommClass G M (TorsorOfHom ρ) :=
  ⟨fun g m (x : M) => show ρ g * (m * x) = m * (ρ g * x) from mul_left_comm _ _ _⟩

instance : IsPretransitive M (TorsorOfHom ρ) :=
  ⟨fun (x y : M) => ⟨y * x⁻¹, show y * x⁻¹ * x = y from inv_mul_cancel_right _ _⟩⟩

-- `M` acts freely on `TorsorOfHom ρ`.
theorem free : ∀ (m : M) (x : TorsorOfHom ρ), m • x = x → m = 1 :=
  fun _ (_ : M) h => mul_eq_right.1 h

end TorsorOfHom

-- The homomorphism of `TorsorOfHom ρ` is `ρ`.
theorem torsorHom_torsorOfHom (ρ : G →* M) :
    torsorHom (X := TorsorOfHom ρ) (TorsorOfHom.free ρ) = ρ :=
  (torsorHom_unique (X := TorsorOfHom ρ) (TorsorOfHom.free ρ) ρ fun _ _ => rfl).symm

end MulAction
