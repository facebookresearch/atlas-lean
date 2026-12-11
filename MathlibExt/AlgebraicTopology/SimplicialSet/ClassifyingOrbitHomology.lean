/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import MathlibExt.RepresentationTheory.Homological.TorsionDimension
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# The cyclic torsion obstruction in a simplicial classifying space

Quotient the homogeneous simplicial universal cover by simultaneous left translation.
Its integral simplicial chains compute ordinary group homology. In particular a nontrivial
finite cyclic group's orbit model is not homotopically dominated by a finite-dimensional
simplicial set.

## References

* Allen Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.B,
  Example 1B.7, p. 89, and §2.2, pp. 148–149, Proposition 2.45. Page numbers are those of
  that edition.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits MonoidalCategory Representation Rep Opposite
open scoped Simplicial MonoidAlgebra

namespace SSet

variable (G : Type) [Group G]

private abbrev V (n : SimplexCategoryᵒᵖ) := Fin (n.unop.len + 1) → G
private abbrev Q (n : SimplexCategoryᵒᵖ) := MulAction.orbitRel.Quotient G (V G n)

/-- **The homogeneous simplicial classifying space of a group.** For a group $G$, the
$n$-simplices of this model are $(n+1)$-tuples of group elements modulo simultaneous left
translation. Faces delete entries and degeneracies repeat them.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §1.B, Example 1B.7, p. 89, for the ordered tuples and their quotient in a
$\Delta$-complex. The simplicial-set model with degeneracies is derived here. -/
def classifyingOrbit : SSet.{0} where
  obj := Q G
  map f := ↾(Quotient.map' (fun x => x ∘ f.unop.toOrderHom) (fun _ _ ⟨g, hg⟩ =>
    ⟨g, congrArg (fun x => x ∘ f.unop.toOrderHom) hg⟩))
  map_id _ := by ext q; induction q using Quotient.inductionOn with | _ x => rfl
  map_comp _ _ := by ext q; induction q using Quotient.inductionOn with | _ x => rfl

-- A representative and its orbit relation, without exposing the implementation of the functor.
def classifyingOrbitSimplex {n : ℕ} (x : Fin (n + 1) → G) : (classifyingOrbit G) _⦋n⦌ := ⟦x⟧

/-- **When two tuples represent the same simplex in the homogeneous orbit model.** For a group
$G$, two $(n+1)$-tuples represent the same $n$-simplex precisely when one is obtained from
the other by multiplying every entry on the left by the same element of $G$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §1.B, Example 1B.7, p. 89, for the diagonal left action on ordered tuples.
Its formulation for this simplicial quotient is derived here. -/
theorem classifyingOrbitSimplex_eq_iff {n : ℕ} (x y : Fin (n + 1) → G) :
    classifyingOrbitSimplex G x = classifyingOrbitSimplex G y ↔ ∃ g : G, ∀ i, g * y i = x i := by
  change (⟦x⟧ : Q G (op ⦋n⦌)) = ⟦y⟧ ↔ _
  rw [Quotient.eq]
  exact ⟨fun ⟨g, h⟩ => ⟨g, congr_fun h⟩, fun ⟨g, h⟩ => ⟨g, funext h⟩⟩

theorem classifyingOrbitSimplex_face {n : ℕ} (x : Fin (n + 2) → G) (i : Fin (n + 2)) :
    (classifyingOrbit G).δ i (classifyingOrbitSimplex G x) =
      classifyingOrbitSimplex G (x ∘ i.succAbove) := by
  unfold classifyingOrbitSimplex classifyingOrbit
  rfl

theorem classifyingOrbitSimplex_degeneracy {n : ℕ} (x : Fin (n + 1) → G) (i : Fin (n + 1)) :
    (classifyingOrbit G).σ i (classifyingOrbitSimplex G x) =
      classifyingOrbitSimplex G (x ∘ i.predAbove) := by
  unfold classifyingOrbitSimplex classifyingOrbit
  rfl

private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev EG := classifyingSpaceUniversalCover G ⋙ Rep.linearization ℤ G
private abbrev coeff (n : SimplexCategoryᵒᵖ) :=
  Representation.linearize ℤ G (Action.ofMulAction G (V G n))
private abbrev M (n : SimplexCategoryᵒᵖ) := (coeff G n).Coinvariants
private abbrev F (n : SimplexCategoryᵒᵖ) := ∐ (fun _ : Q G n => Z)
private abbrev basisElt {n : SimplexCategoryᵒᵖ} (x : V G n) : M G n :=
  Coinvariants.mk _ (MonoidAlgebra.single x (1 : ℤ))

private lemma act_single {n : SimplexCategoryᵒᵖ} (g : G) (x : V G n) :
    coeff G n g (.single x 1) = .single (g • x) 1 :=
  Representation.linearize_single (k := ℤ) (X := Action.ofMulAction G (V G n)) g x

private def orbElt {n : SimplexCategoryᵒᵖ} : Q G n → M G n :=
  Quotient.lift (basisElt G (n := n)) (fun (x y : V G n) (h : MulAction.orbitRel G _ x y) => by
    obtain ⟨g, rfl⟩ := h
    exact (congrArg (Coinvariants.mk (coeff G n)) (act_single G g y).symm).trans
      (Coinvariants.mk_self_apply (coeff G n) g (.single y 1)))

private def toCoin (n : SimplexCategoryᵒᵖ) : F G n ⟶ ModuleCat.of ℤ (M G n) :=
  Sigma.desc fun q => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ (orbElt G q))

private lemma toCoin_leg {n : SimplexCategoryᵒᵖ} (q : Q G n) :
    Sigma.ι (fun _ : Q G n => Z) q ≫ toCoin G n =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ (orbElt G q)) := Sigma.ι_comp_desc _ _

private abbrev leg {n : SimplexCategoryᵒᵖ} (x : V G n) : F G n :=
  Sigma.ι (fun _ : Q G n => Z) ⟦x⟧ (1 : ℤ)

private def toOrbAux (n : SimplexCategoryᵒᵖ) : ℤ[V G n] →ₗ[ℤ] F G n :=
  Finsupp.linearCombination ℤ (leg G) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

private lemma toOrb_single {n : SimplexCategoryᵒᵖ} (x : V G n) :
    toOrbAux G n (.single x 1) = leg G x := by
  change Finsupp.linearCombination ℤ (leg G) (Finsupp.single x 1) = leg G x
  exact (Finsupp.linearCombination_single ℤ _ _).trans
    (@one_smul ℤ (F G n) _ (F G n).isModule.toMulAction _)

private def fromCoin (n : SimplexCategoryᵒᵖ) : ModuleCat.of ℤ (M G n) ⟶ F G n :=
  ModuleCat.ofHom (Coinvariants.lift _ (toOrbAux G n) (fun g => by
    apply MonoidAlgebra.lhom_ext'; intro (x : V G n); apply LinearMap.ext_ring
    change toOrbAux G n (coeff G n g (.single x 1)) = toOrbAux G n (.single x 1)
    rw [act_single G g x,
      toOrb_single, toOrb_single]
    exact congrArg (fun q : Q G n => Sigma.ι (fun _ : Q G n => Z) q (1 : ℤ))
      MulAction.orbitRel.Quotient.quotient_smul_eq))

private lemma fromCoin_generator {n : SimplexCategoryᵒᵖ} (x : V G n) :
    fromCoin G n (basisElt G x) = leg G x := toOrb_single G x

private lemma toCoin_generator {n : SimplexCategoryᵒᵖ} (x : V G n) :
    toCoin G n (leg G x) = basisElt G x :=
  (ConcreteCategory.congr_hom (toCoin_leg G (⟦x⟧ : Q G n)) (1 : ℤ)).trans (one_smul ℤ _)

private def orbitIso (n : SimplexCategoryᵒᵖ) : F G n ≅ ModuleCat.of ℤ (M G n) where
  hom := toCoin G n
  inv := fromCoin G n
  hom_inv_id := by
    apply Sigma.hom_ext; intro q
    induction q using Quotient.inductionOn with | _ x =>
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    change fromCoin G n (toCoin G n (leg G x)) = leg G x
    exact (congrArg (fun a => fromCoin G n a) (toCoin_generator G x)).trans
      (fromCoin_generator G x)
  inv_hom_id := by
    apply ModuleCat.hom_ext; apply Coinvariants.hom_ext
    apply MonoidAlgebra.lhom_ext'; intro (x : V G n); apply LinearMap.ext_ring
    change toCoin G n (fromCoin G n (basisElt G x)) = basisElt G x
    erw [fromCoin_generator G x]
    exact toCoin_generator G x

private def simplicialIso : classifyingOrbit G ⋙ sigmaConst.obj Z ≅
    EG G ⋙ Rep.coinvariantsFunctor ℤ G := NatIso.ofComponents (orbitIso G) (by
  intro a b f
  apply Sigma.hom_ext; intro q
  induction q using Quotient.inductionOn with | _ x =>
  apply ModuleCat.hom_ext; apply LinearMap.ext_ring
  change toCoin G b (((sigmaConst.obj Z).map ((classifyingOrbit G).map f)) (leg G x)) =
    (Rep.coinvariantsFunctor ℤ G).map ((EG G).map f) (toCoin G a (leg G x))
  rw [toCoin_generator]
  change _ = Coinvariants.mk (coeff G b)
    (Representation.linearizeMap (k := ℤ) ((classifyingSpaceUniversalCover G).map f) (.single x 1))
  erw [Representation.linearizeMap_single (k := ℤ) ((classifyingSpaceUniversalCover G).map f) x 1]
  have leg' : Sigma.ι (fun _ : Q G a => Z) ⟦x⟧ ≫
      (sigmaConst.obj Z).map ((classifyingOrbit G).map f) =
      Sigma.ι (fun _ : Q G b => Z) ⟦x ∘ f.unop.toOrderHom⟧ := by
    erw [sigmaConst_obj_map, Sigma.ι_comp_map', Category.id_comp]; rfl
  rw [show (sigmaConst.obj Z).map ((classifyingOrbit G).map f) (leg G x) = _ from
    ConcreteCategory.congr_hom leg' (1 : ℤ)]
  exact toCoin_generator G _)

private def unitCoins : (Rep.coinvariantsTensor ℤ G).obj (Rep.trivial ℤ G ℤ) ≅
    Rep.coinvariantsFunctor ℤ G :=
  Functor.isoWhiskerRight (MonoidalCategory.leftUnitorNatIso (Rep ℤ G)) _ ≪≫ Functor.leftUnitor _

/-- **Orbit chains are the coinvariants of the homogeneous resolution.** For a group $G$,
the integral simplicial chain complex of the homogeneous orbit model is isomorphic to the
complex of coinvariants of the standard integral resolution. The summand for a tuple orbit
maps to the coinvariant class of a basis vector indexed by any representative of that orbit.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §1.B, Example 1B.7, p. 89, for the tuple quotient, and §2.2, p. 148, for
group homology via a classifying space. This chain isomorphism is derived here. -/
def classifyingOrbitChainIso : (classifyingOrbit G).chainComplex (ModuleCat.of ℤ ℤ) ≅
    ((Rep.coinvariantsFunctor ℤ G).mapHomologicalComplex _).obj (Rep.standardComplex ℤ G) :=
  (alternatingFaceMapComplex (ModuleCat ℤ)).mapIso (simplicialIso G) ≪≫
    ((alternatingFaceMapComplexCompMapHomologicalComplexIso (Rep.coinvariantsFunctor ℤ G)).app
      (EG G)).symm

theorem classifyingOrbitChainIso_generator {n : ℕ} (x : Fin (n + 1) → G) :
    (classifyingOrbitChainIso G).hom.f n
      ((classifyingOrbit G).ιChainComplex (R := ModuleCat.of ℤ ℤ) (classifyingOrbitSimplex G x) 1) =
        Coinvariants.mk _ (MonoidAlgebra.single x (1 : ℤ)) := by
  change toCoin G (op ⦋n⦌) (leg G x) = basisElt G x
  exact toCoin_generator G (n := op ⦋n⦌) x

/-- **Homology of the homogeneous simplicial classifying space is group homology.** For a
group $G$, simplicial homology of its homogeneous orbit simplicial set with integral coefficients
is isomorphic in every degree to group homology of $G$ with trivial integer coefficients.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 148, for the identification of group homology with the homology of a
classifying space. The chain comparison for the simplicial orbit model is derived here. -/
def classifyingOrbitHomologyIso (n : ℕ) : (classifyingOrbit G).homology (ModuleCat.of ℤ ℤ) n ≅
    groupHomology (Rep.trivial ℤ G ℤ) n := by
  let S := Rep.standardResolution ℤ G
  let e := classifyingOrbitChainIso G ≪≫
    (NatIso.mapHomologicalComplex (unitCoins G) (ComplexShape.down ℕ)).symm.app S.complex
  exact (HomologicalComplex.homologyFunctor _ _ n).mapIso e ≪≫ (groupHomologyIso _ n S).symm

/-- **Odd integral homology of the finite cyclic orbit model.** Let $G$ be cyclic of
finite order $m$. The integral simplicial homology in degree $2j+1$ of the homogeneous
orbit simplicial set of $G$ is isomorphic to $\mathbb Z/m$ for each $j\ge0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 148, for odd-dimensional homology of a cyclic classifying space.
The computation on this particular simplicial-set model is derived here. -/
def classifyingOrbitCyclicOddIso [Finite G] [IsCyclic G] (j : ℕ) :
    (classifyingOrbit G).homology (ModuleCat.of ℤ ℤ) (2 * j + 1) ≅
      ModuleCat.of ℤ (ZMod (Nat.card G)) := by
  let _ := Fintype.ofFinite G
  let _ : CommGroup G := IsCyclic.commGroup
  let s := (IsCyclic.exists_generator (α := G)).choose
  exact classifyingOrbitHomologyIso G _ ≪≫
    Rep.FiniteCyclicGroup.integralHomologyOddIso s IsCyclic.exists_generator.choose_spec j ≪≫
    eqToIso (congrArg (fun m => ModuleCat.of ℤ (ZMod m)) Nat.card_eq_fintype_card.symm)

/-- **The finite cyclic orbit model has zero positive even integral homology.** For a finite
cyclic group $G$, the simplicial homology of its homogeneous orbit model with trivial integer
coefficients vanishes in every positive even degree. This does not include degree zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 148, for the positive even homology of a finite cyclic group. The
calculation on the simplicial orbit model is derived here. -/
theorem isZero_classifyingOrbitCyclicEven [Finite G] [IsCyclic G] (j : ℕ) :
    IsZero ((classifyingOrbit G).homology (ModuleCat.of ℤ ℤ) (2 * (j + 1))) := by
  let _ : CommGroup G := IsCyclic.commGroup
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := G)
  exact (Rep.FiniteCyclicGroup.isZero_integralHomologyEven s hs j).of_iso
    (classifyingOrbitHomologyIso G _)

/-- **No finite-dimensional simplicial domination for a nontrivial finite cyclic group.**
Let $G$ be a nontrivial finite cyclic group and $X$ a simplicial set whose nondegenerate
simplices have bounded dimension. For maps from the homogeneous orbit simplicial set of $G$
to $X$ and back, their composite cannot be simplicially homotopic to the identity there.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Proposition 2.45, p. 149, for the obstruction to a finite-dimensional
CW classifying space using a finite cyclic subgroup. The simplicial domination obstruction
for the homogeneous orbit model is derived here. -/
theorem not_dominated_classifyingOrbit [Finite G] [IsCyclic G] [Nontrivial G]
    (X : SSet.{0}) (d : ℕ) [X.HasDimensionLT d]
    (i : classifyingOrbit G ⟶ X) (r : X ⟶ classifyingOrbit G) :
    ¬ Nonempty (SSet.Homotopy (i ≫ r) (𝟙 _)) := by
  rintro ⟨h⟩
  let n := 2 * d + 1
  have z := X.isZero_homology_of_hasDimensionLT Z n d (by dsimp [n]; omega)
  have e := h.congr_homologyMap Z n
  rw [SSet.homologyMap_comp, SSet.homologyMap_id, z.eq_zero_of_src (SSet.homologyMap r Z n),
    comp_zero] at e
  have hz := (IsZero.iff_id_eq_zero _).mpr e.symm
  have hs := ModuleCat.subsingleton_of_isZero (hz.of_iso (classifyingOrbitCyclicOddIso G d).symm)
  let _ := Fintype.ofFinite G
  have hc : 1 < Nat.card G := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  exact hc.ne' (ZMod.subsingleton_iff.mp hs)

end SSet
