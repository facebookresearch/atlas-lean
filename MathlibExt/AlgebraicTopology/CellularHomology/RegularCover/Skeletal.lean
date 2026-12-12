/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.RegularCover.CompactSupport
public import MathlibExt.AlgebraicTopology.CellularHomology.SkeletalChains
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Deck action on the native skeletal chain groups

If the upstairs CW structure is preserved by deck translations, each deck map acts on the
relative homology of successive skeleta. This supplies the group-ring complex used by the
compact-support comparison, with its differential inherited from the pair connecting map.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Topology Set Representation

universe u
namespace CoverCochains.Skeletal

variable {G : Type u} [Group G] (E : TopCat.{u}) [T2Space E] [CWComplex (univ : Set E)]
variable [MulAction G E] [ContinuousConstSMul G E]

abbrev integral := cellularSkeletalChainComplex E singularIntegralCoefficients
abbrev Preserves := ∀ (g : G) (k : ℕ), MapsTo (g • ·)
  (CWComplex.skeletonLT (univ : Set E) k : Set E) (CWComplex.skeletonLT (univ : Set E) k)

variable {E} (h : Preserves (G := G) E)

private abbrev deck (g : G) : E ⟶ E := TopCat.ofHom ⟨_,continuous_const_smul g⟩

def chainAction (g : G) : integral E ⟶ integral E :=
  cellularSkeletalChainMap singularIntegralCoefficients (deck g) (h g)

private lemma action_one : chainAction h 1 = 𝟙 _ := by
  have e : deck (E := E) (1 : G) = 𝟙 E := by ext x; exact one_smul G x
  rw [← cellularSkeletalChainMap_id (X := E) singularIntegralCoefficients]
  unfold chainAction; congr 1

private lemma action_mul (g t : G) : chainAction h (g*t) = chainAction h t ≫ chainAction h g := by
  have e : deck (E := E) (g*t) = deck t ≫ deck g := by ext x; exact mul_smul g t x
  unfold chainAction; rw [← cellularSkeletalChainMap_comp]; congr 1

/-- **Deck translations act on relative homology of successive skeleta.** For a Hausdorff
CW space equipped with a group action by continuous maps preserving the skeleta, the maps
on the integral skeletal chains in each degree form a representation over the integers.
The action is covariant: $gt$ acts by first applying $t$, then $g$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed p. 335, for the deck action
on relative skeletal homology. This construction uses functoriality of the pair maps. -/
def action (n : ℕ) : Representation ℤ G ((integral E).X n) where
  toFun g := ((chainAction h g).f n).hom.toIntLinearMap
  map_one' := by rw [action_one]; rfl
  map_mul' g t := by rw [action_mul]; rfl

private def bd (n : ℕ) : (action h (n + 1)).IntertwiningMap (action h n) where
  toLinearMap := ((integral E).d (n + 1) n).hom.toIntLinearMap
  isIntertwining' g := by
    apply LinearMap.ext; intro x
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ((chainAction h g).comm (n + 1) n)) x

abbrev term (n : ℕ) := ModuleCat.of (A G) (action h n).asModule
def boundary (n : ℕ) : term h (n + 1) ⟶ term h n := ModuleCat.ofHom
  (IntertwiningMap.equivLinearMapAsModule (action h (n + 1)) (action h n) (bd h n))

private lemma bd_read (n : ℕ) (x : term h (n + 1)) :
    (action h n).asModuleEquiv (boundary h n x) = (integral E).d (n + 1) n
      ((action h (n + 1)).asModuleEquiv x) := by rfl

/-- **Skeletal chains as a complex over the integral group ring.** For a cellular action
on a Hausdorff CW space, the integral relative homology groups of consecutive skeleta form
a chain complex of left group-ring modules. The boundary is the ordinary cellular boundary,
now linear for the deck action as well as additive.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed p. 335, for the lifted
group-ring cellular chains. -/
abbrev deckChains : DeckComplex G := ChainComplex.of (term h) (boundary h) (fun n => by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  apply (action h n).asModuleEquiv.injective; change (action h n).asModuleEquiv
    (boundary h n (boundary h (n + 1) x)) = _
  rw [bd_read, bd_read, ← ConcreteCategory.comp_apply, d_comp_d]; exact (map_zero _).symm)

lemma deckChains_d (n : ℕ) (x : (deckChains h).X (n + 1)) : (action h n).asModuleEquiv
    ((deckChains h).d (n + 1) n x) =
      (integral E).d (n + 1) n ((action h (n + 1)).asModuleEquiv x) := by
  rw [show (deckChains h).d (n + 1) n = boundary h n from ChainComplex.of_d ..]; exact bd_read ..

lemma deckChains_smul (n : ℕ) (g : G) (x : (deckChains h).X n) :
    (action h n).asModuleEquiv (unitAt g • x) =
      (chainAction h g).f n ((action h n).asModuleEquiv x) := by
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]; rfl

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
variable [RelCWComplex.FiniteType (univ : Set X)] {p : E → X} (hp : IsQuotientCoveringMap p G)

abbrev Lifts (n : ℕ) := Σ i : CW.Label X n, CW.DiskLift p i

private def allLifts {n : ℕ} (a : ∀ i : CW.Label X n, CW.DiskLift p i) :
    CW.Label X n × G ≃ Lifts (p := p) n := (Equiv.sigmaEquivProd _ _).symm.trans
      (Equiv.sigmaCongrRight fun i => CW.liftEquiv hp (a i))

/-- **An equivariant integral cell basis gives a free group-ring basis.** Suppose the
relative integral skeletal group in degree $n$ has an integer basis indexed by all lifted
characteristic disks, and deck translations carry its marked generators to the generators
of the translated disks. Choosing one lift of each base cell then identifies the group-ring
module of skeletal chains with the free group-ring module on the base labels.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed p. 335, for the lifted
cellular chain modules. The conversion of an integer basis is derived here. -/
def diskBasis (n : ℕ) (a : ∀ i : CW.Label X n, CW.DiskLift p i)
    (B : Module.Basis (Lifts (p := p) n) ℤ ((integral E).X n))
    (equivariance : ∀ i g, (chainAction h g).f n (B ⟨i,a i⟩) = B ⟨i, CW.sheetLift hp (a i) g⟩) :
    (deckChains h).X n ≃ₗ[A G] Chains G (CW.Label X n) := by
  let T := (action h n).asModuleEquiv
  let F := Finsupp.lift (term h n) (A G) (CW.Label X n) fun i => T.symm (B ⟨i,a i⟩)
  let B' := B.reindex (allLifts hp a).symm
  let U := chainCoords.trans (B'.repr.symm.toAddEquiv.trans T.symm.toAddEquiv)
  have eq : F.toAddMonoidHom = U.toAddMonoidHom := by
    apply scalar_ext; intro i g
    change F (lifted i g) = T.symm (B'.repr.symm (chainCoords (lifted i g)))
    rw [chainCoords_lifted, B'.repr_symm_single, one_smul]
    change (Finsupp.lift _ _ _ _) (Finsupp.single i (unitAt g)) = _
    rw [Finsupp.lift_apply, Finsupp.sum_single_index (by simp)]
    change unitAt g • T.symm (B ⟨i,a i⟩) = T.symm (B' (i,g))
    rw [← Representation.asModuleEquiv_symm_map_rho]
    apply congrArg T.symm; rw [show B' (i,g) = B ⟨i,CW.liftEquiv hp (a i) g⟩ from
      B.reindex_apply ..]
    refine (equivariance i g).trans (congrArg (fun z => B ⟨i,z⟩) ?_)
    apply Subtype.ext; ext t; exact (CW.liftEquiv_apply hp (a i) g t).symm
  exact (LinearEquiv.ofBijective F (by change Function.Bijective F.toAddMonoidHom
                                       rw [eq]; exact U.bijective)).symm

/-- **Compact cellular cohomology compared on the skeletal chain complex of a cover.**
Let a quotient covering have a Hausdorff CW total space with cellular deck action and a
Hausdorff finite-type CW base. Given the integral cellular bases indexed by lifted disks
and their deck covariance, cohomology with regular coefficients is
isomorphic to compactly supported cellular cohomology upstairs. Here the boundary on the
chain modules comes from relative singular homology of consecutive upstairs skeleta.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Proposition 3H.5, printed pp. 334–335, for a finite CW base
and its universal cover. The version for quotient covers of finite-type Hausdorff CW bases,
with explicitly marked skeletal coordinates, is derived here. -/
def compactIso (a : ∀ n (i : CW.Label X n), CW.DiskLift p i)
    (B : ∀ n, Module.Basis (Lifts (p := p) n) ℤ ((integral E).X n))
    (cov : ∀ n i g, (chainAction h g).f n (B n ⟨i, a n i⟩) = B n ⟨i, CW.sheetLift hp (a n i) g⟩)
    (n : ℕ) : (equivariant (deckChains h)).homology n ≅
      (CW.compactComplex hp (deckChains h)
        (fun j => diskBasis h hp j (a j) (B j) (cov j)) a).homology n :=
  CW.compactCohomology hp (deckChains h) _ a n

end CoverCochains.Skeletal
