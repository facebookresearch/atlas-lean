/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.DeckDescent.Descent

/-!
# The comparison on ordinary pullbacks and cohomology classes
-/

public noncomputable section
open CategoryTheory HomologicalComplex AlgebraicTopology Opposite
universe u
namespace DeckCochains

variable {E X : TopCat.{u}} (p : E ⟶ X) {G : Type u} [Group G] [MulAction G E]
variable (h : IsQuotientCoveringMap p G) (M : AddCommGrpCat.{u})

-- Forgetting equivariance is not asserted to be injective on cohomology.
def forgetAction : equivariant p h M ⟶ ordinary M E where
  f i := AddCommGrpCat.ofHom
    { toFun := fun F => underlying p h F
      map_zero' := rfl
      map_add' _ _ := rfl }
  comm' i j _ := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro F
    exact (equivariant_d p h i j F).symm

/-- **The image of ordinary cochain pullback is the deck-invariant cochains.** In any degree,
ordinary cochains on the base of a quotient covering inject into ordinary cochains upstairs.
Their image consists exactly of cochains invariant under every deck translation from the acting
group. This concerns cochains, not cohomology classes.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.1, printed p. 329, for functions constant on the
orbits of lifts. The range statement for arbitrary quotient coverings is derived here. -/
theorem pullback_range (n : ℕ) :
    let pull := ((singularCochainComplexFunctor M).map p.op).f n
    Function.Injective pull ∧ ∀ φ : (K E).X n ⟶ M, φ ∈ pull.hom.range ↔
      ∀ g : G, (moveChain p h g).f n ≫ φ = φ := by
  dsimp only
  constructor
  · intro a b e; change (K X).X n ⟶ M at a b
    apply (degreeEquiv p h M n).injective; apply underlying_injective p h
    rw [degreeEquiv_apply, degreeEquiv_apply, liftCochain_read, liftCochain_read]; exact e
  · intro φ; constructor
    · rintro ⟨a, rfl⟩; exact underlying_invariant p h (liftCochain p h a)
    · intro inv; let F := fromInvariant p h φ inv
      refine ⟨(degreeEquiv p h M n).symm F, ?_⟩
      have e := congrArg (underlying p h) ((degreeEquiv p h M n).apply_symm_apply F)
      rw [degreeEquiv_apply, liftCochain_read] at e; exact e

/-- **Forgetting deck equivariance recovers ordinary pullback.** The ordinary singular
cohomology pullback along a quotient covering factors in every degree as the isomorphism to
the cohomology of trivial-target equivariant cochains followed by the map that forgets
equivariance. This factorization does not identify cohomology downstairs with the invariant
subgroup of ordinary cohomology upstairs.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.1, printed p. 329, for descent on a universal cover.
The factorization for arbitrary quotient coverings is derived here. -/
theorem forget_factor (n : ℕ) : (cohomologyIso p h M n).hom ≫ homologyMap (forgetAction p h M) n =
    (singularCohomologyFunctor M n).map p.op := by
  have eq : (comparison p h M).hom ≫ forgetAction p h M =
      (singularCochainComplexFunctor M).map p.op := by
    apply HomologicalComplex.hom_ext; intro k; apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext
    intro φ; exact comparison_read p h M k φ
  exact (homologyMap_comp ..).symm.trans (congrArg (fun f => homologyMap f n) eq)

lemma cohomologyIso_class (n : ℕ) (z : (ordinary M X).cycles n) :
    (cohomologyIso p h M n).hom ((ordinary M X).homologyπ n z) =
      (equivariant p h M).homologyπ n (cyclesMap (comparison p h M).hom n z) :=
  ConcreteCategory.congr_hom (homologyπ_naturality (comparison p h M).hom n) z

variable {M} {N : AddCommGrpCat.{u}}

/-- **Changing the trivial coefficient group commutes with cochain descent.** An additive
homomorphism of coefficient groups acts by postcomposition. Descending a group-ring-linear
cochain after postcomposition gives the same ordinary cochain as descending first and
postcomposing downstairs, in every degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.1, printed p. 329, for the trivial-target cochain
comparison. The coefficient-naturality formula for quotient covers is derived here. -/
theorem coefficient_naturality (b : M ⟶ N) {n : ℕ} (F : RingHomAt p h M n) :
    let sent := fromInvariant p h (underlying p h F ≫ b) fun g => by
      rw [← Category.assoc, underlying_invariant]
    (degreeEquiv p h N n).symm sent = (degreeEquiv p h M n).symm F ≫ b := by
  dsimp only
  apply (degreeEquiv p h N n).injective
  rw [AddEquiv.apply_symm_apply]; apply underlying_injective p h
  rw [underlying_fromInvariant, degreeEquiv_apply, liftCochain_read]
  have eq : (projectChain p).f n ≫ (degreeEquiv p h M n).symm F = underlying p h F :=
    (liftCochain_read p h _).symm.trans (congrArg (underlying p h)
      ((degreeEquiv_apply p h _).symm.trans ((degreeEquiv p h M n).apply_symm_apply F)))
  rw [← Category.assoc, eq]

/-- **Ordinary cohomology as the trivial-target deck dual of a universal cover.** For a
surjective covering with simply connected, locally path-connected total space, the full deck
group acts on the integral singular chains of the total space. With any abelian group as
trivial target, the cohomology of the group-ring Hom complex is ordinary singular cohomology
of the base in every degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.1, printed p. 329, for the cohomological assertion.
The formulation with the deck group and explicit covering hypotheses is derived here. -/
def universal [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] (hp : IsCoveringMap p)
    (onto : Function.Surjective p) (M : AddCommGrpCat.{u}) (n : ℕ) :
    (singularCohomologyFunctor M n).obj (op X) ≅
      (equivariant p (hp.isQuotientCoveringMap_deck_of_simplyConnectedSpace onto) M).homology n :=
  cohomologyIso p _ M n

end DeckCochains
