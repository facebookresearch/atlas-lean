/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.CommonBaseCones.Caps
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomologyCoproducts
public import MathlibExt.AlgebraicTopology.SingularHomology.Excision.Excision

/-! # The reduced homology of finitely many cones on one base -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology TopCat Set Function HomologicalComplex
namespace CommonBaseCones
variable (X : TopCat.{0}) (d : ℕ) (R : AddCommGrpCat.{0}) (n : ℕ)

private def coreIso [Nonempty X] :
    reducedSingularHomology AddCommGrpCat.{0} R (n + 1) (TopCat.of (book X d)) ≅
      (relativeSingularHomologyFunctor AddCommGrpCat.{0} R (n + 1)).obj
        (TopPair.ofSubset (X := TopCat.of (book X d)) (core X d)) := by
  let P := TopPair.ofSubset (X := TopCat.of (book X d)) (core X d)
  let S := (singularPairShortComplexFunctor AddCommGrpCat.{0} R).obj P
  let e := singularPairShortComplex_shortExact AddCommGrpCat.{0} R P
  have : ContractibleSpace P.snd := core_contractible X d
  have hz : IsZero (S.X₁.homology (n + 1)) := isZero_singularHomology_of_contractible
    AddCommGrpCat.{0} R (n + 1) (Nat.succ_ne_zero n) P.snd
  have mono_f : Mono (homologyMap S.f n) := by
    change Mono (((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).map P.map)
    let a := singularHomologyAugmentation.{0, 0, 1} AddCommGrpCat.{0} R n
    have hu : Mono (a.app P.snd) := inferInstanceAs
      (Mono ((singularHomologyAugmentation AddCommGrpCat.{0} R n).app P.snd))
    have e₀ := a.naturality P.map
    exact mono_of_mono_fac (show ((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).map P.map ≫
      a.app P.fst = a.app P.snd from e₀.trans (Category.comp_id _))
  have mono_g : Mono (homologyMap S.g (n + 1)) :=
    (e.homology_exact₂ (n + 1)).mono_g_iff.mpr (hz.eq_of_src _ _)
  have delta : e.δ (n + 1) n (by simp) = 0 :=
    (e.homology_exact₁ (n + 1) n (by simp)).mono_g_iff.mp mono_f
  have epi_g : Epi (homologyMap S.g (n + 1)) :=
    (e.homology_exact₃ (n + 1) n (by simp)).epi_f_iff.mpr delta
  have := isIso_of_mono_of_epi (homologyMap S.g (n + 1))
  let h := reducedSingularHomologyFunctorIso AddCommGrpCat.{0} R (n + 1) (Nat.succ_ne_zero n)
  exact h.app _ ≪≫ asIso (homologyMap S.g (n + 1))

private def oneCap [Nonempty X] :
    (relativeSingularHomologyFunctor AddCommGrpCat.{0} R (n + 1)).obj
      (TopPair.excisionSource (cone X) (coneLowerSet X) (coneUpperSet X)) ≅
        reducedSingularHomology AddCommGrpCat.{0} R n X := by
  let C := TopPair.excisionTarget (cone X) (coneLowerSet X)
  have : ContractibleSpace C.fst := cone_contractible X
  let e := coneBaseToLowerHomotopyEquiv X
  exact excisionHomologyIso (cone X) (coneLowerSet X) (coneUpperSet X) R
    (coneHeightCoverFunctor.obj X).interior_cover (n + 1) ≪≫
    relativeSingularHomologyReducedIsoOfContractibleAmbient AddCommGrpCat.{0} R C n ≪≫
    reducedSingularHomologyMapIso AddCommGrpCat.{0} n (TopCat.ofHom e.invFun) (TopCat.ofHom e.toFun)
      e.right_inv.some e.left_inv.some R

/-- **Each nonreference cone contributes one shifted copy of the reduced homology of the base.**
Glue $d+1$ cones on a nonempty space $X$ along their common base, leaving their apices distinct.
Choose one cone as reference. For $n\ge0$ and any abelian coefficient group $R$, reduced homology
of the union in degree $n+1$ is the direct sum of $d$ copies of $\widetilde H_n(X;R)$, one for
each nonreference cone.
For one cone the sum is empty; for two it recovers the suspension groups.

Source: The finite-cone computation is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 20, p. 132, for integral homology. The version for abelian coefficients is derived
here using the coefficient theory of §2.2, p. 153. -/
def homology [Nonempty X] :
    reducedSingularHomology AddCommGrpCat.{0} R (n + 1) (TopCat.of (book X d)) ≅
      ∐ fun _ : Fin d => reducedSingularHomology AddCommGrpCat.{0} R n X := by
  let H := relativeSingularHomologyFunctor AddCommGrpCat.{0} R (n + 1)
  let Q := TopPair.excisionSource (cone X) (coneLowerSet X) (coneUpperSet X)
  exact coreIso X d R n ≪≫
    (excisionHomologyIso (TopCat.of (book X d)) (core X d) (caps X d) R (cover X d) (n + 1)).symm ≪≫
    H.mapIso (capPairIso X d).symm ≪≫
    (relativeSingularHomologySigmaIso (fun _ : Fin d => Q) R (n + 1)).symm ≪≫
    Sigma.mapIso (fun _ : Fin d => oneCap X R n)

def fromPage [Nonempty X] (i : Fin d) : reducedSingularHomology AddCommGrpCat.{0} R n X ⟶
    reducedSingularHomology AddCommGrpCat.{0} R (n + 1) (TopCat.of (book X d)) :=
  let H := relativeSingularHomologyFunctor AddCommGrpCat.{0} R (n + 1)
  (oneCap X R n).inv ≫ H.map (capLeg X d i) ≫
    H.map (excisionTopPairHom (TopCat.of (book X d)) (core X d) (caps X d)) ≫ (coreIso X d R n).inv

/-- **Cap classes from the individual cones mark the direct-sum coordinates.**
In a union of $d+1$ cones on a nonempty $X$ with all bases identified, distinguish one
reference cone. For $n\ge0$ and any abelian coefficient group $R$, a class in
$\widetilde H_n(X;R)$ gives a class in degree
$n+1$ of each nonreference cap relative to its equatorial collar: use the inverse of the
cone boundary isomorphism and excision. Include that cap into the book relative to the
reference cone and its collars, then use the inverse of the absolute-to-relative comparison.
In the direct sum, the resulting class has the original value in that page's summand and
zero in every other summand.

Source: Derived here for the finite-cone computation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 20, p. 132. -/
@[reassoc] lemma fromPage_homology [Nonempty X] (i : Fin d) :
    fromPage X d R n i ≫ (homology X d R n).hom =
      Sigma.ι (fun _ : Fin d => reducedSingularHomology AddCommGrpCat.{0} R n X) i := by
  let H := relativeSingularHomologyFunctor AddCommGrpCat.{0} R (n + 1)
  let Q := TopPair.excisionSource (cone X) (coneLowerSet X) (coneUpperSet X)
  let E := excisionHomologyIso (TopCat.of (book X d)) (core X d) (caps X d) R (cover X d) (n + 1)
  apply (cancel_mono (homology X d R n).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change _ = Sigma.ι (fun _ : Fin d => reducedSingularHomology AddCommGrpCat.{0} R n X) i ≫
    (Limits.Sigma.map (fun _ : Fin d => (oneCap X R n).inv)) ≫
    (relativeSingularHomologySigmaIso (fun _ : Fin d => Q) R (n + 1)).hom ≫
    H.map (capPairIso X d).hom ≫ E.hom ≫ (coreIso X d R n).inv
  rw [Limits.Sigma.ι_map_assoc]
  rw [relativeSingularHomologySigmaIso_hom_ι_assoc (fun _ : Fin d => Q) R (n + 1) i]
  rw [← H.map_comp_assoc, capPairIso_ι]; rfl

/-- **The book on a nonempty base has vanishing reduced zeroth homology.**
Glue one or more cones on a nonempty space along their common base, leaving their apices
distinct. The resulting space has trivial reduced zeroth homology with any abelian coefficient
group, even when the base has more than one path component.

Source: Derived here for the integral problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 20, p. 132, with the general coefficient theory of §2.2, p. 153. -/
lemma reduced_zero [Nonempty X] : IsZero (reducedSingularHomology AddCommGrpCat.{0} R 0
    (TopCat.of (book X d))) := by
  have : PathConnectedSpace (TopCat.of (book X d)) := pathConnected X d
  exact isZero_reducedSingularHomologyZero_of_pathConnectedSpace AddCommGrpCat.{0} R _

end CommonBaseCones
