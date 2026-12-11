/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.HomologyZero
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import MathlibExt.AlgebraicTopology.LinearChains

/-!
# Path components and vanishing of relative homology in degrees zero and one

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  Exercise 16(a,b), p. 132; §2.2, p. 153. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace AlgebraicTopology

universe u

section Coordinates

variable (G : AddCommGrpCat.{u})

/-- **Zeroth relative homology is indexed by path components missed by the subspace.**
Let $A$ be a subspace of $X$ and let $G$ be an abelian group. The group $H_0(X,A;G)$ is
isomorphic to the direct sum of one copy of $G$ for each path component of $X$ disjoint from $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Propositions 2.6–2.7, pp. 109–110 and Exercise 16(a), p. 132, and
§2.2, p. 153, for homology with coefficients. The direct sum formula is derived here. -/
def relativeH0ComponentsIso {X : TopCat.{u}} (A : Set X) :
    let P := TopPair.ofSubset A
    let π := TopCat.zerothHomotopyMap P.map
    (relativeSingularHomologyFunctor _ G 0).obj P ≅
      ∐ (fun _ : {k : ZerothHomotopy X // k ∉ Set.range π} => G) := by
  intro P k
  let S := (singularPairShortComplexFunctor _ G).obj P
  have se := singularPairShortComplex_shortExact _ G P
  have := se.epi_g
  have h := se.homology_exact₂ 0
  have : Epi (homologyMap S.g 0) := epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp)
  let f := homologyMap S.f 0
  let g := (sigmaConst.obj G).map (TypeCat.ofHom k)
  exact (h.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel f)) ≪≫
    cokernel.mapIso f g (P.snd.singularHomology₀Iso G) (X.singularHomology₀Iso G)
      (TopCat.singularHomologyMap_comp_singularHomology₀Iso_hom P.map G) ≪≫
    (cokernelIsCokernel g).coconePointUniqueUpToIso (isColimitSigmaConstCokernelCofork G k)

open scoped Classical in
lemma relativeH0ComponentsIso_point {X : TopCat.{u}} (A : Set X) (x : X) :
    let P := TopPair.ofSubset A
    let k := ZerothHomotopy.mk x
    let π := TopCat.zerothHomotopyMap P.map
    pointHomologyClass G X x ≫ singularHomologyPairQuotientMap _ G P 0 ≫
        (relativeH0ComponentsIso G A).hom =
      if h : k ∈ Set.range π then 0 else Sigma.ι (fun _ : {j // j ∉ Set.range π} => G) ⟨k, h⟩ := by
  intro P k π
  let S := (singularPairShortComplexFunctor _ G).obj P
  have se := singularPairShortComplex_shortExact _ G P
  have := se.epi_g
  have : Epi (homologyMap S.g 0) := epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp)
  let f := homologyMap S.f 0
  let g := (sigmaConst.obj G).map (TypeCat.ofHom π)
  let l := (se.homology_exact₂ 0).gIsCokernel
  let u := l.coconePointUniqueUpToIso (cokernelIsCokernel f)
  let v := (cokernelIsCokernel g).coconePointUniqueUpToIso (isColimitSigmaConstCokernelCofork G π)
  have hu : homologyMap S.g 0 ≫ u.hom = cokernel.π f :=
    IsColimit.comp_coconePointUniqueUpToIso_hom l _ WalkingParallelPair.one
  have hv : cokernel.π g ≫ v.hom = (sigmaConstCokernelCofork G π).π :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _
      (isColimitSigmaConstCokernelCofork G π) WalkingParallelPair.one
  change (Sigma.ι (fun _ : ZerothHomotopy X => G) k ≫ (X.singularHomology₀Iso G).inv) ≫
    homologyMap S.g 0 ≫ u.hom ≫ (cokernel.mapIso f g _ _ _).hom ≫ v.hom = _
  erw [← Category.assoc (homologyMap S.g 0) u.hom, hu]
  dsimp only [cokernel.mapIso_hom, cokernel.map]
  erw [cokernel.π_desc_assoc, Category.assoc (X.singularHomology₀Iso G).hom, hv,
    Category.assoc (Sigma.ι _ k) (X.singularHomology₀Iso G).inv, Iso.inv_hom_id_assoc]
  by_cases h : k ∈ Set.range π
  · rw [dite_eq_left h]
    obtain ⟨a, ha⟩ := h
    exact ha ▸ ι_sigmaConstCokernelCofork_π_eq_zero G π a
  · rw [dite_eq_right h]
    exact ι_sigmaConstCokernelCofork_π G π k h

end Coordinates

variable (G : AddCommGrpCat.{u}) [Nontrivial G]

-- Reading a component at one index separates distinct injections of a nonzero coefficient.
private theorem componentFunctor_faithful : (sigmaConst.{u}.obj G).Faithful where
  map_injective {I J} {f g} h := by
    classical
    ext i
    by_contra hn
    have e := congrArg (fun k => Sigma.ι (fun _ : I => G) i ≫ k) h
    rw [sigmaConst_map_ι, sigmaConst_map_ι] at e
    have e' := congrArg (fun k => k ≫ Sigma.π (fun _ : J => G) (f i)) e
    rw [Sigma.ι_π_eq_id] at e'
    have hzero := e'.trans (Sigma.ι_π_of_ne (fun _ : J => G) (show g i ≠ f i from Ne.symm hn))
    obtain ⟨x, hx⟩ := exists_ne (0 : G)
    exact hx (ConcreteCategory.congr_hom hzero x)

private lemma zeroHomology_mono_iff {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Mono (((singularHomologyFunctor _ 0).obj G).map f) ↔
      Function.Injective (TopCat.zerothHomotopyMap f) := by
  have := componentFunctor_faithful G
  let e := ((Functor.mapArrowFunctor _ _).mapIso
    (TopCat.singularHomology₀NatIso G)).app (Arrow.mk f)
  exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff e).trans
    (((sigmaConst.obj G).mono_map_iff_mono (TypeCat.ofHom (TopCat.zerothHomotopyMap f))).trans
      (CategoryTheory.ofHom_mono_iff_injective _))

/-- **Vanishing of the zeroth relative homology group.** Let $X$ be a space, $A\subseteq X$ a
subspace, and $G$ a nonzero abelian group. Then $H_0(X,A;G)=0$ if and only if every path
component of $X$ contains a point of $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Exercise 16(a), p. 132, for integral coefficients. The nonzero coefficient
group version is derived here using the coefficient convention of §2.2, p. 153. -/
theorem isZero_relativeH0_iff {X : TopCat.{u}} (A : Set X) :
    IsZero ((relativeSingularHomologyFunctor _ G 0).obj (TopPair.ofSubset A)) ↔
      ∀ x : X, ∃ a : A, Joined (a : X) x := by
  let P := TopPair.ofSubset A
  let π := TopCat.zerothHomotopyMap P.map
  let M := {k : ZerothHomotopy X // k ∉ Set.range π}
  let e := relativeH0ComponentsIso G A
  constructor
  · intro hz x
    by_contra! h
    have hx : ZerothHomotopy.mk x ∉ Set.range π := by
      rintro ⟨c, hc⟩
      obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective c
      exact h a (Quotient.exact hc)
    let k : M := ⟨.mk x, hx⟩
    have hg := IsZero.of_mono (Sigma.ι (fun _ : M => G) k) (hz.of_iso e.symm)
    exact not_subsingleton G (AddCommGrpCat.subsingleton_of_isZero hg)
  · intro h
    have : IsEmpty M := ⟨fun ⟨k, hk⟩ => by
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective k
      obtain ⟨a, ha⟩ := h x
      exact hk ⟨.mk a, Quotient.sound ha⟩⟩
    exact (isZero_sigmaConst_of_isEmpty AddCommGrpCat.{u} G M).of_iso e

/-- **Vanishing of the first relative homology group.** Let $A$ be a subspace of $X$ and $G$ a
nonzero abelian group. Then $H_1(X,A;G)=0$ if and only if $H_1(A;G)\to H_1(X;G)$ induced by
inclusion is surjective and any two points of $A$ joined by a path in $X$ are joined by a path
in $A$. Thus distinct path components of $A$ must lie in distinct path components of $X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Exercise 16(b), p. 132, for integral coefficients. The nonzero coefficient
group version is derived here using the coefficient convention of §2.2, p. 153. -/
theorem isZero_relativeH1_iff {X : TopCat.{u}} (A : Set X) :
    let P := TopPair.ofSubset A
    IsZero ((relativeSingularHomologyFunctor _ G 1).obj P) ↔
      Function.Surjective (((singularHomologyFunctor _ 1).obj G).map P.map) ∧
        ∀ a b : A, Joined (a : X) (b : X) → Joined a b := by
  intro P
  let S := (singularPairShortComplexFunctor _ G).obj P
  have se := singularPairShortComplex_shortExact _ G P
  have eq : IsZero (S.X₃.homology 1) ↔ Epi (homologyMap S.f 1) ∧ Mono (homologyMap S.f 0) :=
    (se.homology_exact₃ 1 0 (by simp)).isZero_X₂_iff.trans
      (and_congr (se.homology_exact₂ 1).epi_f_iff.symm
        (se.homology_exact₁ 1 0 (by simp)).mono_g_iff.symm)
  refine eq.trans (and_congr (AddCommGrpCat.epi_iff_surjective _)
    ((zeroHomology_mono_iff G P.map).trans ?_))
  constructor
  · intro hi a b hab
    exact Quotient.exact (hi (a₁ := .mk a) (a₂ := .mk b) (Quotient.sound hab))
  · intro h a b e
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact Quotient.sound (h x y (Quotient.exact e))

end AlgebraicTopology
