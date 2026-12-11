/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveLinearComparison
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Torsion and the dimension of classifying resolutions

A finite cyclic subgroup supplies one induced integral coefficient module detecting homology
in every odd degree, and one coinduced module detecting cohomology in every positive even
degree. The resulting obstruction concerns actual projective resolutions and projective
dimension, without assuming the ambient group is finite or commutative.

## References

* Allen Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  pp. 148–149, Proposition 2.45. The page numbers refer to this edition.
-/

public noncomputable section

open CategoryTheory Limits Rep HomologicalComplex

namespace Rep.FiniteCyclicGroup

variable {S : Type} [CommGroup S] [Fintype S] (s : S)

private abbrev A := Rep.trivial ℤ S ℤ
private abbrev Row := normHomCompSub (A (S := S)) s
private abbrev Swapped := subCompNormHom (A (S := S)) s

private lemma row_g : (Row s).g = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change x - x = 0; exact sub_self x

private lemma row_f (x : ℤ) : (Row s).f x = Fintype.card S * x := by
  change (Representation.norm (Representation.trivial ℤ S ℤ)) x = _
  simp [Representation.norm]

private def rowIso : (Row s).homology ≅ ModuleCat.of ℤ (ZMod (Fintype.card S)) := by
  refine (Row s).asIsoHomologyι (row_g s) ≪≫ (Row s).moduleCatOpcyclesIso ≪≫
    (Submodule.quotEquivOfEq _ (Ideal.span {(Fintype.card S : ℤ)}) ?_).toModuleIso ≪≫
      (Int.quotientSpanNatEquivZMod (Fintype.card S)).toAddEquiv.toIntLinearEquiv.toModuleIso
  ext x
  change (∃ y : ℤ, (Row s).f y = x) ↔ _
  rw [Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm.trans (row_f s y)⟩,
    fun ⟨y, hy⟩ => ⟨y, (row_f s y).trans hy.symm⟩⟩

private lemma swapZero : IsZero (Swapped s).homology := by
  have : Mono (Swapped s).g := (ModuleCat.mono_iff_injective _).mpr (fun x y h => by
    change (Row s).f x = (Row s).f y at h
    have e := ((row_f s x).symm.trans h).trans (row_f s y)
    exact mul_left_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card S ≠ 0)) e)
  exact ((Swapped s).exact_iff_isZero_homology).mp
    (((Swapped s).exact_iff_mono (row_g s)).mpr inferInstance)

variable (hs : ∀ x, x ∈ Subgroup.zpowers s)

/-- **Odd integral homology of a finite cyclic group.** For a finite cyclic group of order
$m$ with a chosen generator, its homology with trivial integer coefficients in every
positive odd degree is isomorphic to $\mathbb Z/m$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 148, for the integral homology of the finite cyclic group. -/
def integralHomologyOddIso (j : ℕ) : groupHomology (Rep.trivial ℤ S ℤ) (2 * j + 1) ≅
    ModuleCat.of ℤ (ZMod (Fintype.card S)) :=
  groupHomologyIsoOdd _ s hs _ ⟨j, rfl⟩ ≪≫ rowIso s

omit [Fintype S] in
include s hs in
/-- **Positive even integral homology of a finite cyclic group vanishes.** If $G$ is a finite
cyclic group, its group homology with trivial integer coefficients is zero in degrees
$2,4,6,\ldots$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 148, for the integral homology of finite cyclic groups. -/
theorem isZero_integralHomologyEven [Finite S] (j : ℕ) :
    IsZero (groupHomology (Rep.trivial ℤ S ℤ) (2 * (j + 1))) := by
  let _ := Fintype.ofFinite S
  have : NeZero (2 * (j + 1)) := ⟨by omega⟩
  exact (swapZero s).of_iso (groupHomologyIsoEven _ s hs _ ⟨j + 1, by omega⟩)

private def evenCohomologyIso (j : ℕ) : groupCohomology (A (S := S)) (2 * (j + 1)) ≅
    ModuleCat.of ℤ (ZMod (Fintype.card S)) := by
  have : NeZero (2 * (j + 1)) := ⟨by omega⟩
  exact groupCohomologyIsoEven _ s hs _ ⟨j + 1, by omega⟩ ≪≫ rowIso s

end Rep.FiniteCyclicGroup

namespace groupHomology

variable {G : Type} [Group G] (g : G)

private abbrev S := Subgroup.zpowers g
private abbrev gen : S g := ⟨g, Subgroup.mem_zpowers g⟩

private lemma generates (x : S g) : x ∈ Subgroup.zpowers (gen g) := by
  obtain ⟨m, hm⟩ := x.property
  exact ⟨m, Subtype.ext hm⟩

/-- **A cyclic subgroup detects torsion in odd group homology.** Let $g$ have finite order
$m$ in a group $G$. For the integral module induced from the trivial integer representation
of $\langle g\rangle$, its group homology over $G$ is $\mathbb Z/m$ in every positive odd
degree. The same coefficient module works in all those degrees.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, pp. 148–149, for the homology of a finite cyclic group and its use
in Proposition 2.45. The induced-coefficient formulation for the ambient group is derived here. -/
def inducedCyclicHomologyIso (hg : IsOfFinOrder g) (j : ℕ) :
    groupHomology (Rep.ind (Subgroup.zpowers g).subtype (Rep.trivial ℤ (Subgroup.zpowers g) ℤ))
      (2 * j + 1) ≅ ModuleCat.of ℤ (ZMod (orderOf g)) := by
  let _ : Fintype (S g) := Fintype.ofEquiv _ (finEquivZPowers hg)
  have card : Fintype.card (S g) = orderOf g := (Nat.card_eq_fintype_card.symm.trans
    (Nat.card_zpowers g))
  let _ : CommGroup (S g) := IsCyclic.commGroup
  exact indIso (S g) (Rep.trivial ℤ (S g) ℤ) (2 * j + 1) ≪≫
    Rep.FiniteCyclicGroup.integralHomologyOddIso (gen g) (generates g) j ≪≫
    eqToIso (congrArg (fun m => ModuleCat.of ℤ (ZMod m)) card)

/-- **Torsion forbids a bounded integral projective resolution of the trivial representation.**
If $G$ has an element different from the identity of finite order, every projective resolution
of the trivial integer representation has a nonzero term in every positive odd degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Proposition 2.45, p. 149, for the finite-dimensional classifying-space
obstruction via odd cyclic homology. The projective-resolution statement is derived here. -/
theorem not_isZero_odd_resolution (hg : IsOfFinOrder g) (hne : g ≠ 1)
    (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (j : ℕ) :
    ¬ IsZero (P.complex.X (2 * j + 1)) := by
  let A := Rep.ind (S g).subtype (Rep.trivial ℤ (S g) ℤ)
  intro hz
  have ht := Functor.map_isZero ((Rep.coinvariantsTensor ℤ G).obj A) hz
  have hH := (exactAt_iff_isZero_homology ..).mp
    (show (P.complex.coinvariantsTensorObj A).ExactAt (2 * j + 1) from .of_isZero ht)
  have h := hH.of_iso (groupHomologyIso A _ P)
  have hs := ModuleCat.subsingleton_of_isZero (h.of_iso (inducedCyclicHomologyIso g hg j).symm)
  exact hne (orderOf_eq_one_iff.mp (ZMod.subsingleton_iff.mp hs))

end groupHomology

namespace groupCohomology

variable {G : Type} [Group G] (g : G)

/-- **Positive even cohomology with coefficients coinduced from a finite cyclic subgroup.**
Let $g$ have finite order $m$ in a group $G$. Coinduce the trivial integer representation of
the subgroup generated by $g$ to $G$. The cohomology of $G$ with these coefficients in each
positive even degree is isomorphic to $\mathbb Z/m$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, pp. 148–149, for the cyclic subgroup and the homological obstruction in
Proposition 2.45. The coinduced cohomological witness is derived here. -/
def coinducedCyclicCohomologyIso (hg : IsOfFinOrder g) (j : ℕ) :
    groupCohomology (Rep.coind.{0, 0, 0, 0} (Subgroup.zpowers g).subtype
      (Rep.trivial ℤ (Subgroup.zpowers g) ℤ)) (2 * (j + 1)) ≅
        ModuleCat.of ℤ (ZMod (orderOf g)) := by
  let S := Subgroup.zpowers g
  let _ : Fintype S := Fintype.ofEquiv _ (finEquivZPowers hg)
  let _ : CommGroup S := IsCyclic.commGroup
  let a := groupHomology.gen g
  have card : Fintype.card S = orderOf g := Nat.card_eq_fintype_card.symm.trans (Nat.card_zpowers g)
  exact coindIso (S := S) (Rep.trivial ℤ S ℤ) (2 * (j + 1)) ≪≫
    Rep.FiniteCyclicGroup.evenCohomologyIso a (groupHomology.generates g) j ≪≫
    eqToIso (congrArg (fun m => ModuleCat.of ℤ (ZMod m)) card)

/-- **Torsion forces infinite integral cohomological dimension.** If a group $G$ contains
a nonidentity element of finite order, the trivial integer representation of $G$ has infinite
projective dimension in the category of integral representations of $G$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Proposition 2.45, p. 149, for torsion-freeness when a group has a
finite-dimensional CW classifying space. The projective-dimension obstruction is derived here. -/
theorem projectiveDimension_trivial_eq_top (hg : IsOfFinOrder g) (hne : g ≠ 1) :
    projectiveDimension (Rep.trivial ℤ G ℤ) = ⊤ := by
  classical
  by_contra h
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff _).mp h
  let A := Rep.coind.{0, 0, 0, 0} (Subgroup.zpowers g).subtype
    (Rep.trivial ℤ (Subgroup.zpowers g) ℤ)
  let i := 2 * (n + 1)
  have : HasExt.{0} (Rep.{0} ℤ G) := hasExt_of_enoughProjectives _
  let e := groupCohomologyIsoExt A i ≪≫ (Rep.barResolution ℤ G).isoFirstVariableLinearExt ℤ i A
  have hi : n + 1 ≤ i := by dsimp [i]; omega
  have := HasProjectiveDimensionLT.subsingleton (Rep.trivial ℤ G ℤ) (n + 1) i hi A
  have : Subsingleton (groupCohomology A i) := e.toLinearEquiv.toEquiv.subsingleton
  have hz := ModuleCat.isZero_of_subsingleton (groupCohomology A i)
  have hs := ModuleCat.subsingleton_of_isZero (hz.of_iso (coinducedCyclicCohomologyIso g hg n).symm)
  exact hne (orderOf_eq_one_iff.mp (ZMod.subsingleton_iff.mp hs))

/-- **Finite integral cohomological dimension implies torsion-freeness.** If the trivial
integer representation of a group $G$ has finite projective dimension in its category of
integral representations, the identity is the only element of $G$ of finite order.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Proposition 2.45, p. 149, for the finite-dimensional CW hypothesis. The
formulation using the projective dimension of the trivial representation is derived here. -/
theorem torsionFree_of_finiteProjectiveDimension
    (h : projectiveDimension (Rep.trivial ℤ G ℤ) ≠ ⊤) : IsMulTorsionFree G :=
  isMulTorsionFree_iff_not_isOfFinOrder.mpr (fun {a} hne ha =>
    h (projectiveDimension_trivial_eq_top a ha hne))

end groupCohomology
