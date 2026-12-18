/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Grading
public import MathlibExt.Analysis.CStarAlgebra.Multiplier.Outer
import Mathlib.Tactic.FinCases

/-!
# Computed multiplier and corona gradings

The degree-one automorphisms are the actual transports along the coefficient
grading. The finite discrete grading is constructed by ofInvolution.
No general norm-continuous action on all multipliers is inferred from a
point-norm continuous action of an arbitrary topological group.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open scoped CStarAlgebra MultiplierAlgebra

namespace CStarGrading

universe uB
variable {B : Type uB} [NonUnitalCStarAlgebra B]
attribute [local instance] outerMultiplierCStarAlgebra

private theorem grading_degree_cases (n : ZMod 2) : n = 0 ∨ n = 1 := by
  fin_cases n
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem grading_generator_trans (γ : CStarGrading B) :
    γ.generatorAut.trans γ.generatorAut = StarAlgEquiv.refl ℂ B := by
  ext b
  exact γ.generator_apply_generator b

/-- The actual transported multiplier automorphism is involutive. -/
private theorem multiplier_generator_involutive (γ : CStarGrading B) :
    Function.Involutive (DoubleCentralizer.congr γ.generatorAut) := by
  intro T
  have h := DoubleCentralizer.congr_trans γ.generatorAut γ.generatorAut
  rw [grading_generator_trans, DoubleCentralizer.congr_refl] at h
  exact (congrArg (fun e => e T) h).symm

/-- **Grading of a multiplier algebra.** Let `B` be a nonunital complex C*-algebra with grading `γ`, let
`M(B)` be its multiplier algebra, and let `M(B)/B` be the outer multiplier algebra. Transport of
both multiplier centralizer actions by each coefficient automorphism `γ(n)` gives a `ℤ/2ℤ` grading
on `M(B)`. -/
@[no_expose] def multiplier (γ : CStarGrading B) : CStarGrading 𝓜(ℂ, B) :=
  ofInvolution (DoubleCentralizer.congr γ.generatorAut)
    (multiplier_generator_involutive γ)

@[simp]
theorem multiplier_generatorAut (γ : CStarGrading B) :
    (multiplier γ).generatorAut = DoubleCentralizer.congr γ.generatorAut := by
  rw [multiplier]
  exact ofInvolution_generatorAut _ _

/-- Let `γ`, `δ` be `ℤ/2ℤ`-gradings of nonunital complex C*-algebras `B`, `C`, and let `F` map star
automorphisms of `B` to those of `C`, sending the identity to the identity. If the generator of `δ`
is `F` of the generator of `γ`, then `δ(n) = F (γ(n))` for every degree `n : ZMod 2`. -/
private theorem aut_eq_of_generatorAut {C : Type*} [NonUnitalCStarAlgebra C]
    (δ : CStarGrading C) (γ : CStarGrading B) (F : (B ≃⋆ₐ[ℂ] B) → (C ≃⋆ₐ[ℂ] C))
    (hF : F (StarAlgEquiv.refl ℂ B) = StarAlgEquiv.refl ℂ C)
    (hgen : δ.generatorAut = F γ.generatorAut) (n : ZMod 2) :
    PointNormCStarAddAction.aut δ n = F (PointNormCStarAddAction.aut γ n) := by
  rcases grading_degree_cases n with rfl | rfl
  · have hzero : PointNormCStarAddAction.aut γ 0 = StarAlgEquiv.refl ℂ B :=
      StarAlgEquiv.ext (PointNormCStarAddAction.apply_zero γ)
    rw [hzero, hF]
    exact StarAlgEquiv.ext (PointNormCStarAddAction.apply_zero δ)
  · change δ.generatorAut = F γ.generatorAut
    exact hgen

/-- **Degree automorphism of a multiplier grading.** Let `B` be a nonunital complex C*-algebra with
grading `γ`, let `M(B)` be its multiplier algebra, and let `M(B)/B` be the outer multiplier algebra.
For every degree `n`, the multiplier grading automorphism is the centralizer transport induced by
the coefficient star automorphism `γ(n)`. -/
theorem multiplier_aut_eq_congr (γ : CStarGrading B) (n : ZMod 2) :
    PointNormCStarAddAction.aut (multiplier γ) n =
      DoubleCentralizer.congr (PointNormCStarAddAction.aut γ n) := by
  exact aut_eq_of_generatorAut (multiplier γ) γ DoubleCentralizer.congr
    DoubleCentralizer.congr_refl (multiplier_generatorAut γ) n

@[simp]
theorem multiplier_coeHom (γ : CStarGrading B) (n : ZMod 2) (b : B) :
    PointNormCStarAddAction.aut (multiplier γ) n
        (DoubleCentralizer.coeHom (𝕜 := ℂ) b) =
      DoubleCentralizer.coeHom (𝕜 := ℂ) (PointNormCStarAddAction.aut γ n b) := by
  rw [multiplier_aut_eq_congr, DoubleCentralizer.congr_coeHom]

@[simp]
theorem multiplier_apply_fst (γ : CStarGrading B) (n : ZMod 2)
    (T : 𝓜(ℂ, B)) (b : B) :
    (PointNormCStarAddAction.aut (multiplier γ) n T).fst b =
      PointNormCStarAddAction.aut γ n
        (T.fst ((PointNormCStarAddAction.aut γ n).symm b)) := by
  rw [multiplier_aut_eq_congr, DoubleCentralizer.congr_apply_fst]

@[simp]
theorem multiplier_apply_snd (γ : CStarGrading B) (n : ZMod 2)
    (T : 𝓜(ℂ, B)) (b : B) :
    (PointNormCStarAddAction.aut (multiplier γ) n T).snd b =
      PointNormCStarAddAction.aut γ n
        (T.snd ((PointNormCStarAddAction.aut γ n).symm b)) := by
  rw [multiplier_aut_eq_congr, DoubleCentralizer.congr_apply_snd]

/-- **Strict continuity of multiplier grading automorphisms.** Let `B` be a nonunital complex C*-algebra
with grading `γ`, let `M(B)` be its multiplier algebra, and let `M(B)/B` be the outer multiplier
algebra. For every degree `n`, the induced automorphism of `M(B)` is continuous for the strict
topology generated by the left and right coefficient seminorms. -/
theorem multiplier_strictContinuous (γ : CStarGrading B) (n : ZMod 2) :
    @Continuous 𝓜(ℂ, B) 𝓜(ℂ, B)
      (DoubleCentralizer.strictTopology B) (DoubleCentralizer.strictTopology B)
      (PointNormCStarAddAction.aut (multiplier γ) n) := by
  rw [multiplier_aut_eq_congr]
  exact DoubleCentralizer.strictContinuous_congr _

private theorem outer_generator_involutive (γ : CStarGrading B) :
    Function.Involutive (DoubleCentralizer.outerCongr γ.generatorAut) := by
  intro q
  have h := DoubleCentralizer.outerCongr_trans γ.generatorAut γ.generatorAut
  rw [grading_generator_trans, DoubleCentralizer.outerCongr_refl] at h
  exact (congrArg (fun e => e q) h).symm

/-- **Grading of the outer multiplier algebra.** Let `B` be a nonunital complex C*-algebra with grading
`γ`, let `M(B)` be its multiplier algebra, and let `M(B)/B` be the outer multiplier algebra. The
multiplier grading preserves the embedded coefficient ideal and descends to a `ℤ/2ℤ` grading of
`M(B)/B`. -/
@[no_expose] def outerMultiplier (γ : CStarGrading B) : CStarGrading (OuterMultiplier B) :=
  ofInvolution (DoubleCentralizer.outerCongr γ.generatorAut)
    (outer_generator_involutive γ)

@[simp]
theorem outerMultiplier_generatorAut (γ : CStarGrading B) :
    (outerMultiplier γ).generatorAut = DoubleCentralizer.outerCongr γ.generatorAut := by
  rw [outerMultiplier]
  exact ofInvolution_generatorAut _ _

theorem outerMultiplier_aut_eq_outerCongr (γ : CStarGrading B) (n : ZMod 2) :
    PointNormCStarAddAction.aut (outerMultiplier γ) n =
      DoubleCentralizer.outerCongr (PointNormCStarAddAction.aut γ n) := by
  exact aut_eq_of_generatorAut (outerMultiplier γ) γ DoubleCentralizer.outerCongr
    DoubleCentralizer.outerCongr_refl (outerMultiplier_generatorAut γ) n

/-- **Equivariance of the outer quotient projection.** Let `B` be a nonunital complex C*-algebra with
grading `γ`, let `M(B)` be its multiplier algebra, and let `M(B)/B` be the outer multiplier algebra.
For every degree `n` and `T ∈ M(B)`, grading its quotient class equals taking the quotient class of
its graded multiplier. -/
@[simp]
theorem outerMultiplier_outerQuotientMap (γ : CStarGrading B) (n : ZMod 2)
    (T : 𝓜(ℂ, B)) :
    PointNormCStarAddAction.aut (outerMultiplier γ) n (outerQuotientMap T) =
      outerQuotientMap (PointNormCStarAddAction.aut (multiplier γ) n T) := by
  rw [outerMultiplier_aut_eq_outerCongr, multiplier_aut_eq_congr]
  exact DoubleCentralizer.outerCongr_outerQuotientMap _ T

/-- **Graded outer multiplier projection.** Let `B` be a nonunital complex C*-algebra with grading `γ`,
let `M(B)` be its multiplier algebra, and let `M(B)/B` be the outer multiplier algebra. The
canonical quotient projection `M(B) → M(B)/B` is an equivariant nonunital complex star homomorphism
for the induced gradings. -/
def outerQuotientHom (γ : CStarGrading B) :
    Hom (multiplier γ) (outerMultiplier γ) where
  toNonUnitalStarAlgHom := (outerQuotientMap (A := B)).toNonUnitalStarAlgHom
  equivariant' := by
    intro n T
    change outerQuotientMap (PointNormCStarAddAction.aut (multiplier γ) n.toAdd T) =
      PointNormCStarAddAction.aut (outerMultiplier γ) n.toAdd (outerQuotientMap T)
    exact (outerMultiplier_outerQuotientMap γ n.toAdd T).symm

@[simp]
theorem outerQuotientHom_apply (γ : CStarGrading B) (T : 𝓜(ℂ, B)) :
    outerQuotientHom γ T = outerQuotientMap T := rfl

end CStarGrading
