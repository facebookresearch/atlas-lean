/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomCochainComplex
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomology
import MathlibExt.Algebra.Homology.ZeroDifferential
import Mathlib.Algebra.Category.Grp.EpiMono

/-! # Evaluation of Hom cochains on a split chain complex -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite HomologicalComplex
namespace HomologicalComplex.Splitting

variable {K L : ChainComplex AddCommGrpCat.{0} ℕ} (s : Splitting K) (G : AddCommGrpCat.{0})

private lemma dual_zero (n j : ℕ) :
    ((homCochainComplexFunctor AddCommGrpCat G).obj (op (homologyZeroComplex K))).d n j = 0 := by
  ext f; change (homologyZeroComplex K).d j n ≫ f = 0; rw [homologyZeroComplex_d, zero_comp]

/-- **On a split chain complex cohomology evaluates isomorphically on homology.**
Let $K$ be a split nonnegative chain complex of abelian groups, and let $G$ be an abelian
group. Evaluation gives an isomorphism from $H^n(\operatorname{Hom}(K,G))$ to
$\operatorname{Hom}(H_n(K),G)$. On a cocycle and a cycle it evaluates the former on the
latter. The splitting is used to prove bijectivity, not to alter that pairing.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.1, pp. 191–192, for the evaluation map. The split-complex
comparison here is derived for the sphere-map problem posed as an exercise in §3.1,
Exercise 9, p. 205. -/
def homEvaluation (n : ℕ) :
    ((homCochainComplexFunctor AddCommGrpCat G).obj (op K)).homology n ≅
      AddCommGrpCat.of (K.homology n ⟶ G) :=
  ((s.homotopyEquivHomology.mapHomCochainComplex G).toHomologyIso n).symm ≪≫
    zeroDifferentialHomologyIso _ n (dual_zero G)

lemma homEvaluation_cycle (n : ℕ)
    (a : ((homCochainComplexFunctor AddCommGrpCat G).obj (op K)).cycles n) (b : K.cycles n) :
    (s.homEvaluation G n).hom
        (((homCochainComplexFunctor AddCommGrpCat G).obj (op K)).homologyπ n a) (K.homologyπ n b) =
      (show K.X n ⟶ G from ((homCochainComplexFunctor AddCommGrpCat G).obj (op K)).iCycles n a)
        (K.iCycles n b) := by
  let C := (homCochainComplexFunctor AddCommGrpCat G).obj (op K)
  let D := (homCochainComplexFunctor AddCommGrpCat G).obj (op (homologyZeroComplex K))
  let F := (homCochainComplexFunctor AddCommGrpCat G).map s.homologyInclusion.op
  let φ : K.X n ⟶ G := C.iCycles n a
  have named : C.homologyπ n ≫ (s.homEvaluation G n).hom = C.iCycles n ≫ F.f n := by
    change C.homologyπ n ≫ homologyMap F n ≫ (zeroDifferentialHomologyIso D n _).hom = _
    rw [← Category.assoc, homologyπ_naturality, Category.assoc,
      ZeroDifferential.projection_homologyIso, cyclesMap_i]
  have ev := ConcreteCategory.congr_hom named a
  change (s.homEvaluation G n).hom (C.homologyπ n a) = s.homologyInclusionComponent n ≫ φ at ev
  rw [ev]
  let j := (ComplexShape.down ℕ).prev n
  have hφ : K.d j n ≫ φ = 0 := ConcreteCategory.congr_hom (C.iCycles_d n j) a
  have kill : prevD n s.normalize.hom ≫ φ = 0 := by
    change (_ ≫ K.d j n) ≫ φ = 0; rw [Category.assoc, hφ, comp_zero]
  have eq : K.homologyπ n ≫ s.homologyInclusionComponent n ≫ φ = K.iCycles n ≫ φ := by
    rw [s.homologyπ_homologyInclusionComponent_assoc, Preadditive.sub_comp, Category.id_comp,
      kill, sub_zero]
  exact ConcreteCategory.congr_hom eq b

lemma homEvaluation_naturality (t : Splitting L) (f : K ⟶ L) (n : ℕ)
    (a : ((homCochainComplexFunctor AddCommGrpCat G).obj (op L)).homology n) (b : K.homology n) :
    (s.homEvaluation G n).hom
        (homologyMap ((homCochainComplexFunctor AddCommGrpCat G).map f.op) n a) b =
      (t.homEvaluation G n).hom a (homologyMap f n b) := by
  let C := (homCochainComplexFunctor AddCommGrpCat G).obj (op L)
  let D := (homCochainComplexFunctor AddCommGrpCat G).obj (op K)
  let F := (homCochainComplexFunctor AddCommGrpCat G).map f.op
  obtain ⟨x, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance a
  obtain ⟨y, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance b
  have c := ConcreteCategory.congr_hom (homologyπ_naturality F n) x
  have h := ConcreteCategory.congr_hom (homologyπ_naturality f n) y
  change homologyMap F n (C.homologyπ n x) = D.homologyπ n (cyclesMap F n x) at c
  change homologyMap f n (K.homologyπ n y) = L.homologyπ n (cyclesMap f n y) at h
  rw [c, h, s.homEvaluation_cycle, t.homEvaluation_cycle]
  have e := ConcreteCategory.congr_hom (cyclesMap_i F n) x
  have v := ConcreteCategory.congr_hom (cyclesMap_i f n) y
  change D.iCycles n (cyclesMap F n x) = f.f n ≫ (show L.X n ⟶ G from C.iCycles n x) at e
  change L.iCycles n (cyclesMap f n y) = f.f n (K.iCycles n y) at v
  rw [e, v]; rfl

end HomologicalComplex.Splitting
