/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.LinearAlgebra.Basis.Defs
import MathlibExt.Topology.Sphere.StandardCover

/-!
# The first homology of the real line relative to its rational points

The relative boundary identifies this group with the augmentation kernel on the rational
points. Omitting the coefficient at zero gives free coordinates indexed by nonzero rationals.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  Exercise 18, p. 132. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits AddCommGrpCat

namespace AlgebraicTopology

/-- **The real line relative to the rational points.** The pair $(\mathbb R,\mathbb Q)$ uses
the usual embedding of the rationals into the real line, with the subspace topology.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Exercise 18, p. 132. -/
@[expose] def realRationalPair : TopPair :=
  TopPair.of (TopCat.ofHom (X := TopCat.of ℚ) (Y := TopCat.of ℝ)
    ⟨(↑), Rat.isEmbedding_coe_real.continuous⟩) Rat.isEmbedding_coe_real

private abbrev Z := of ℤ
private abbrev I := ZerothHomotopy ℚ
private abbrev J := {q : ℚ // q ≠ 0}
private abbrev F := of (J →₀ ℤ)
private abbrev summand (i : I) := Sigma.ι (fun _ : I => Z) i
private abbrev fold := Sigma.desc (fun _ : I => 𝟙 Z)

private def omitZero : (∐ fun _ : I => Z) ⟶ F := Sigma.desc fun i =>
  if h : (zerothHomotopyDiscreteEquiv i : ℚ) = 0 then 0 else
    ofHom (Finsupp.singleAddHom ⟨zerothHomotopyDiscreteEquiv i, h⟩)

private def difference : F ⟶ ∐ fun _ : I => Z := ofHom <| Finsupp.liftAddHom fun q : J =>
  ((summand (.mk q.val)) - (summand (.mk (0 : ℚ)))).hom

private lemma single_difference (q : J) :
    ofHom (Finsupp.singleAddHom q) ≫ difference = summand (.mk q.val) - summand (.mk (0 : ℚ)) := by
  apply AddCommGrpCat.hom_ext
  exact AddMonoidHom.ext fun z => Finsupp.liftAddHom_apply_single _ q z

private lemma singles_ext {B : AddCommGrpCat.{0}} (f g : F ⟶ B)
    (h : ∀ q : J, ofHom (Finsupp.singleAddHom q) ≫ f = ofHom (Finsupp.singleAddHom q) ≫ g) :
    f = g := hom_ext (Finsupp.addHom_ext fun q z => ConcreteCategory.congr_hom (h q) z)

private lemma summand_omit (q : ℚ) : summand (.mk q) ≫ omitZero =
    if h : q = 0 then 0 else ofHom (Finsupp.singleAddHom (⟨q, h⟩ : J)) := by
  rw [omitZero, Sigma.ι_comp_desc]
  rfl

private lemma difference_fold : difference ≫ fold = 0 := by
  apply singles_ext
  intro q
  rw [← Category.assoc, single_difference, Preadditive.sub_comp]
  simp [summand, fold]

private lemma difference_omit : difference ≫ omitZero = 𝟙 F := by
  apply singles_ext
  intro q
  rw [← Category.assoc, single_difference, Preadditive.sub_comp, summand_omit, summand_omit]
  simp [q.property]

private lemma omit_difference : omitZero ≫ difference = 𝟙 _ - fold ≫ summand (.mk (0 : ℚ)) := by
  apply Sigma.hom_ext
  intro i
  obtain ⟨q, rfl⟩ := ZerothHomotopy.mk_surjective i
  rw [← Category.assoc, summand_omit, Preadditive.comp_sub, Category.comp_id]
  rw [show summand (.mk q) ≫ fold ≫ summand (.mk (0 : ℚ)) = summand (.mk (0 : ℚ)) by
    simp [summand, fold]]
  split_ifs with h
  · subst q; simp
  · exact single_difference ⟨q, h⟩

private def foldKernelIso : kernel fold ≅ F where
  hom := kernel.ι fold ≫ omitZero
  inv := kernel.lift fold difference difference_fold
  hom_inv_id := by
    apply (cancel_mono (kernel.ι fold)).mp
    simp only [Category.assoc, kernel.lift_ι, Category.id_comp, omit_difference,
      Preadditive.comp_sub, Category.comp_id, kernel.condition_assoc, zero_comp, sub_zero]
  inv_hom_id := by rw [← Category.assoc, kernel.lift_ι, difference_omit]

private abbrev QSpace := TopCat.of ℚ

private def boundaryIso : (relativeSingularHomologyFunctor _ Z 1).obj realRationalPair ≅
    kernel fold := by
  have : ContractibleSpace realRationalPair.fst := inferInstanceAs (ContractibleSpace ℝ)
  exact relativeSingularHomologyReducedIsoOfContractibleAmbient _ Z realRationalPair 0 ≪≫
    reducedSingularHomologyZeroCanonicalKernelIso _ Z QSpace ≪≫
    kernel.mapIso _ fold (QSpace.singularHomology₀Iso Z) (Iso.refl Z)
      (by simpa only [Iso.refl_hom, Category.comp_id] using
        (QSpace.singularHomology₀Iso_sigma_desc_id Z).symm)

private lemma boundaryIso_hom_ι : boundaryIso.hom ≫ kernel.ι fold =
    (relativeSingularBoundary _ Z 0).app realRationalPair ≫
      (QSpace.singularHomology₀Iso Z).hom := by
  have : ContractibleSpace realRationalPair.fst := inferInstanceAs (ContractibleSpace ℝ)
  let a := relativeSingularHomologyReducedIsoOfContractibleAmbient _ Z realRationalPair 0
  let b := reducedSingularHomologyZeroCanonicalKernelIso _ Z QSpace
  let c := QSpace.singularHomology₀Iso Z
  have hw : QSpace.singularHomology₀ε Z ≫ (Iso.refl Z).hom = c.hom ≫ fold :=
    (Category.comp_id _).trans (QSpace.singularHomology₀Iso_sigma_desc_id Z).symm
  let d := kernel.mapIso _ fold c (Iso.refl Z) hw
  have hd : d.hom ≫ kernel.ι fold = kernel.ι (QSpace.singularHomology₀ε Z) ≫ c.hom :=
    kernel.lift_ι _ _ _
  have hb : b.hom ≫ kernel.ι (QSpace.singularHomology₀ε Z) ≫ c.hom =
      (reducedSingularHomologyι _ Z 0).app QSpace ≫ c.hom :=
    reducedSingularHomologyZeroCanonicalKernelIso_hom_ι_assoc _ Z QSpace c.hom
  change (a.hom ≫ b.hom ≫ d.hom) ≫ kernel.ι fold = _
  calc _ = a.hom ≫ b.hom ≫ d.hom ≫ kernel.ι fold :=
         (Category.assoc a.hom (b.hom ≫ d.hom) _).trans
           (congrArg (a.hom ≫ ·) (Category.assoc b.hom d.hom _))
       _ = a.hom ≫ (reducedSingularHomologyι _ Z 0).app QSpace ≫ c.hom :=
         congrArg (a.hom ≫ ·) ((congrArg (b.hom ≫ ·) hd).trans hb)
       _ = _ := relativeSingularHomologyReducedIsoOfContractibleAmbient_hom_ι_assoc
         _ Z realRationalPair 0 c.hom

/-- **A basis for the first homology of the real line relative to the rationals.**
The group $H_1(\mathbb R,\mathbb Q;\mathbb Z)$ has an integral basis indexed by the
nonzero rational numbers.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Exercise 18, p. 132, for the freeness and basis problem. -/
def realRationalRelativeH1Basis : Module.Basis {q : ℚ // q ≠ 0} ℤ
    (((relativeSingularHomologyFunctor _ (of ℤ) 1).obj realRationalPair) : Type) :=
  .ofRepr (boundaryIso ≪≫ foldKernelIso).addCommGroupIsoToAddEquiv.toIntLinearEquiv

/-- **Boundaries of the rationally indexed basis.** For each nonzero rational number $q$, the
boundary of the corresponding basis vector of $H_1(\mathbb R,\mathbb Q;\mathbb Z)$ in
$H_0(\mathbb Q;\mathbb Z)$ has coefficient $1$ at $q$, coefficient $-1$ at zero, and no
other nonzero coefficients.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Exercise 18, p. 132, for the problem of finding a basis.
The boundary formula is derived here. -/
theorem realRationalRelativeH1Basis_boundary (q : {r : ℚ // r ≠ 0}) :
    ((TopCat.of ℚ).singularHomology₀Iso (of ℤ)).hom
        (((relativeSingularBoundary _ (of ℤ) 0).app realRationalPair)
          (realRationalRelativeH1Basis q)) =
      Sigma.ι (fun _ : ZerothHomotopy ℚ => of ℤ) (.mk q.val) (1 : ℤ) -
        Sigma.ι (fun _ : ZerothHomotopy ℚ => of ℤ) (.mk (0 : ℚ)) (1 : ℤ) := by
  have h : (boundaryIso ≪≫ foldKernelIso).inv ≫ (relativeSingularBoundary _ Z 0).app
      realRationalPair ≫ (QSpace.singularHomology₀Iso Z).hom = difference := by
    rw [← boundaryIso_hom_ι, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
    exact kernel.lift_ι _ _ _
  let v : F := Finsupp.single q (1 : ℤ)
  have hq : realRationalRelativeH1Basis q = (boundaryIso ≪≫ foldKernelIso).inv v := rfl
  rw [hq]
  change ((QSpace.singularHomology₀Iso Z).hom
    (((relativeSingularBoundary _ Z 0).app realRationalPair)
      ((boundaryIso ≪≫ foldKernelIso).inv v))) = _
  have h₁ := ConcreteCategory.congr_hom h v
  have h₂ := ConcreteCategory.congr_hom (single_difference q) (1 : ℤ)
  exact h₁.trans h₂

end AlgebraicTopology
