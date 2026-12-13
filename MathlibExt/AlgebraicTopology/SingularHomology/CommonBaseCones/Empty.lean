/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.CommonBaseCones.Book
public import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
import MathlibExt.Topology.Sphere.StandardCover

/-! # The empty-base convention for a finite family of cones -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits TopCat AlgebraicTopology
namespace CommonBaseCones
variable (X : TopCat.{0}) (d : ℕ) (R : AddCommGrpCat.{0})

private def kernelFold :
    kernel (Sigma.desc fun _ : Option (Fin d) => 𝟙 R) ≅ ∐ fun _ : Fin d => R := by
  let A := fun _ : Option (Fin d) => R
  let B := fun _ : Fin d => R
  let fold : (∐ A) ⟶ R := Sigma.desc fun _ => 𝟙 R
  let forgetRef : (∐ A) ⟶ ∐ B := Sigma.desc fun j => j.elim 0 (Sigma.ι B)
  let diff : (∐ B) ⟶ ∐ A := Sigma.desc fun i => Sigma.ι A (some i) - Sigma.ι A none
  have zero : diff ≫ fold = 0 := by
    apply Sigma.hom_ext; intro i; simp [diff, fold, Preadditive.sub_comp]
  have left : diff ≫ forgetRef = 𝟙 _ := by
    apply Sigma.hom_ext; intro i; simp [diff, forgetRef, Preadditive.sub_comp]
  have right : forgetRef ≫ diff = 𝟙 _ - fold ≫ Sigma.ι A none := by
    apply Sigma.hom_ext; intro j
    cases j <;> simp [forgetRef, diff, fold, Preadditive.comp_sub, A, B]
  exact { hom := kernel.ι fold ≫ forgetRef
          inv := kernel.lift fold diff zero
          hom_inv_id := by
            apply (cancel_mono (kernel.ι fold)).mp
            simp only [Category.assoc, kernel.lift_ι, Category.id_comp, right, Preadditive.comp_sub,
              Category.comp_id, kernel.condition_assoc, zero_comp, sub_zero]
          inv_hom_id := by rw [← Category.assoc, kernel.lift_ι, left] }

/-- **With empty base the only possible reduced homology is in degree zero.**
When each of $d+1$ cones on the empty space consists of its own apex, their union is a
discrete space with $d+1$ points. Its reduced zeroth homology with coefficients $R$ is
$d$ copies of $R$: omit the reference coefficient from a tuple whose sum is zero.
All its positive-degree homology groups vanish.

Source: Derived here for the empty-base convention in the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §2.1, Exercise 20, p. 132, using the degree-zero augmentation on pp. 109–110. -/
def empty_zero [IsEmpty X] : reducedSingularHomology AddCommGrpCat.{0} R 0
    (TopCat.of (book X d)) ≅ ∐ fun _ : Fin d => R := by
  let Y := TopCat.of (Fin (d + 1))
  let e : ZerothHomotopy Y ≃ Option (Fin d) :=
    (zerothHomotopyDiscreteEquiv (X := Fin (d + 1))).trans (Fintype.equivOfCardEq (by simp))
  let reindex : (∐ fun _ : ZerothHomotopy Y => R) ≅ (∐ fun _ : Option (Fin d) => R) :=
    Limits.Sigma.whiskerEquiv e (fun _ => Iso.refl R)
  let fold := Sigma.desc fun _ : Option (Fin d) => 𝟙 R
  have leg : reindex.hom ≫ fold = Sigma.desc (fun _ : ZerothHomotopy Y => 𝟙 R) := by
    apply Sigma.hom_ext; intro i
    simp [reindex, Limits.Sigma.whiskerEquiv, fold]
  let grp := Y.singularHomology₀Iso R ≪≫ reindex
  have sq : Y.singularHomology₀ε R ≫ (Iso.refl R).hom = grp.hom ≫ fold := by
    rw [show grp.hom = (Y.singularHomology₀Iso R).hom ≫ reindex.hom from rfl,
      Category.assoc, leg, Y.singularHomology₀Iso_sigma_desc_id, Iso.refl_hom, Category.comp_id]
  exact (reducedSingularHomologyFunctor AddCommGrpCat.{0} R 0).mapIso
      (isoOfHomeo (X := Y) (Y := TopCat.of (book X d)) (emptyBase X d)).symm ≪≫
    reducedSingularHomologyZeroCanonicalKernelIso AddCommGrpCat.{0} R Y ≪≫
    kernel.mapIso _ fold grp (Iso.refl R) sq ≪≫ kernelFold d R

lemma empty_positive [IsEmpty X] (n : ℕ) : IsZero (reducedSingularHomology AddCommGrpCat.{0}
    R (n + 1) (TopCat.of (book X d))) := by
  let Y := TopCat.of (Fin (d + 1))
  let H := reducedSingularHomologyFunctor AddCommGrpCat.{0} R (n + 1)
  have : TotallyDisconnectedSpace Y := inferInstanceAs (TotallyDisconnectedSpace (Fin (d + 1)))
  have h := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0}
    (n + 1) R Y (Nat.succ_ne_zero _)
  exact h.of_iso (H.mapIso (isoOfHomeo (X := Y) (Y := TopCat.of (book X d)) (emptyBase X d)).symm ≪≫
    (reducedSingularHomologyFunctorIso AddCommGrpCat.{0} R (n + 1) (Nat.succ_ne_zero _)).app Y)

end CommonBaseCones
