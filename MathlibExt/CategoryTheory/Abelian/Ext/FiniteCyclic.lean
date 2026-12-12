/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectivePresentation
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# The Ext term of a finite cyclic group

The cohomological universal coefficient theorem involves the first Ext group with the
preceding homology group in its first argument. For a cyclic summand of positive order $n$,
this term is the coefficient group modulo its subgroup of $n$-fold multiples.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1,
  Theorem 3.2 and the cyclic Ext computation following it, pp. 195–196.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace AddCommGrpCat

universe w

private abbrev presentation (n : ℕ) : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (ofHom (nsmulAddMonoidHom (α := ℤ) n)) (ofHom (Int.castAddHom (ZMod n))) (by
    apply int_hom_ext
    change ((n • (1 : ℤ) : ℤ) : ZMod n) = 0
    simp)

private lemma presentation_exact (n : ℕ) (hn : 0 < n) : (presentation n).ShortExact where
  exact := ShortComplex.ab_exact_iff_range_eq_ker.mpr
    ((Int.range_nsmulAddMonoidHom n).trans (ZMod.ker_intCastAddHom n).symm)
  mono_f := (mono_iff_injective _).mpr fun a b hab => by
    change n • (a : ℤ) = n • (b : ℤ) at hab
    simpa only [nsmul_eq_mul, mul_right_inj' (Int.natCast_ne_zero.mpr hn.ne')] using hab
  epi_g := (epi_iff_surjective _).mpr ZMod.intCast_surjective

variable [HasExt.{w} AddCommGrpCat.{0}]

private abbrev fromOne (G : AddCommGrpCat.{0}) : G ≃+ (of ℤ ⟶ G) :=
  (zmultiplesAddHom G).trans (homAddEquiv (M := of ℤ) (N := G)).symm

private def cyclicClass (n : ℕ) (hn : 0 < n) (G : AddCommGrpCat.{0}) :
    G →+ Ext.{w} (of (ZMod n)) G 1 :=
  ((presentation_exact n hn).extClass.precomp G (add_zero 1)).comp
    ((fromOne G).trans Ext.addEquiv₀.symm).toAddMonoidHom

private lemma cyclicClass_surjective (n : ℕ) (hn : 0 < n) (G : AddCommGrpCat.{0}) :
    Function.Surjective (cyclicClass n hn G) := by
  let S := presentation n
  have : Projective S.X₂ := by
    change Projective ((forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (ModuleCat.of ℤ ℤ))
    infer_instance
  have hep := (presentation_exact n hn).extPresentationSequence_epi G
  exact ((epi_iff_surjective _).mp hep).comp ((fromOne G).trans Ext.addEquiv₀.symm).surjective

private lemma cyclicClass_ker (n : ℕ) (hn : 0 < n) (G : AddCommGrpCat.{0}) :
    (cyclicClass n hn G).ker = (nsmulAddMonoidHom (α := G) n).range := by
  ext x
  change (presentation_exact n hn).extClass.comp (Ext.mk₀ (asHom x)) (add_zero 1) = 0 ↔ _
  rw [(presentation_exact n hn).extClass_comp_mk₀_eq_zero_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f (1 : ℤ), ?_⟩
    have h := ConcreteCategory.congr_hom hf (1 : ℤ)
    change f (n • (1 : ℤ)) = (1 : ℤ) • x at h
    change n • f (1 : ℤ) = x
    simpa only [map_nsmul, one_zsmul] using h
  · rintro ⟨y, rfl⟩
    refine ⟨asHom y, int_hom_ext _ _ ?_⟩
    change ((n • (1 : ℤ)) : ℤ) • y = (1 : ℤ) • (n • y)
    simp

/-- **The first Ext group of a finite cyclic group.** For a positive integer $n$ and an
abelian group $G$, the group $\operatorname{Ext}^1_{\mathbb Z}(\mathbb Z/n,G)$ is isomorphic
to $G/nG$, where $nG$ is the subgroup of $n$-fold multiples.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, following Theorem 3.2, pp. 195–196. -/
def extOneZModEquivQuotient (n : ℕ) (hn : 0 < n) (G : AddCommGrpCat.{0}) :
    Ext.{w} (of (ZMod n)) G 1 ≃+ G ⧸ (nsmulAddMonoidHom (α := G) n).range :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (cyclicClass_surjective n hn G)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (cyclicClass_ker n hn G))

/-- **Changing coefficients in the cyclic Ext calculation.** Let $n>0$ be an integer and let
$b:G\to H$ be a homomorphism of abelian groups. The induced map from
$\operatorname{Ext}^1(\mathbb Z/n,G)$ to $\operatorname{Ext}^1(\mathbb Z/n,H)$ sends the
class corresponding to $x+nG$ to the class corresponding to $b(x)+nH$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 195–196, for the cyclic quotient calculation. -/
lemma extOneZModEquivQuotient_naturality (n : ℕ) (hn : 0 < n) {G H : AddCommGrpCat.{0}}
    (b : G ⟶ H) (x : G) :
    ((extOneZModEquivQuotient n hn G).symm (QuotientAddGroup.mk x)).comp (Ext.mk₀ b) (add_zero 1) =
      (extOneZModEquivQuotient n hn H).symm (QuotientAddGroup.mk (b x)) := by
  change ((presentation_exact n hn).extClass.comp (Ext.mk₀ (asHom x)) (add_zero 1)).comp
    (Ext.mk₀ b) (add_zero 1) =
      (presentation_exact n hn).extClass.comp (Ext.mk₀ (asHom (b x))) (add_zero 1)
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  have h : asHom x ≫ b = asHom (b x) := by
    apply int_hom_ext
    change b ((1 : ℤ) • x) = (1 : ℤ) • b x
    simp
  rw [h]

end AddCommGrpCat
