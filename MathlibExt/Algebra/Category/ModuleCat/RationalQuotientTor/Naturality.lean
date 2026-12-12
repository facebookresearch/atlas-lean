/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RationalQuotientTor.Boundary
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ZeroNaturality
import Mathlib.Tactic

/-!
# Naturality in the variable abelian group
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.LeftDerivedDelta HomologicalComplex
namespace ModuleCat.RationalQuotientTor

private lemma change_functor {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasProjectiveResolutions C] {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ) :
    (NatTrans.leftDerived α (n + 1)).app S.X₃ ≫ LDdelta G n S hS =
      LDdelta F n S hS ≫ (NatTrans.leftDerived α n).app S.X₁ := by
  let H := LDhorseshoe S hS
  let K := ShortComplex.mk H.i H.p H.zero
  let φ := K.mapNatTrans (NatTrans.mapHomologicalComplex α (.down ℕ))
  have hd := HomologySequence.δ_naturality φ (H.mapped_shortExact F) (H.mapped_shortExact G)
    (n + 1) n rfl
  rw [ProjectiveResolution.leftDerived_app_eq α (projectiveResolution S.X₃),
    ProjectiveResolution.leftDerived_app_eq α (projectiveResolution S.X₁),
    LDdelta_eq F n S hS (H.mapped_shortExact F), LDdelta_eq G n S hS (H.mapped_shortExact G)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  dsimp only [φ, ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₃] at hd
  let a := ((projectiveResolution S.X₃).isoLeftDerivedObj F (n + 1)).hom
  let b := ((projectiveResolution S.X₁).isoLeftDerivedObj G n).inv
  have hn := congrArg (fun t => a ≫ t ≫ b) hd.symm
  simp only [Category.assoc] at hn
  exact hn

lemma boundary_natural {A B : ModuleCat.{0} ℤ} (f : A ⟶ B) :
    ((Tor (ModuleCat.{0} ℤ) 1).map f).app (ModuleCat.of ℤ (AddCircle (1 : ℚ))) ≫ boundary B =
      boundary A ≫ f := by
  let α := (tensoringLeft (ModuleCat.{0} ℤ)).map f
  have hd := change_functor α coefficientRow coefficient_exact 0
  have hz :=
    NatTrans.congr_app (NatTrans.fromLeftDerivedZero_naturality_functor α) coefficientRow.X₁
  let Z := ModuleCat.of ℤ ℤ
  change (NatTrans.leftDerived α 0).app Z ≫ (rightZero B Z).hom = (rightZero A Z).hom ≫ f ▷ Z at hz
  have s₁ := CommSq.mk hd
  have s₂ := CommSq.mk hz
  have s₃ := CommSq.mk (rightUnitor_naturality f)
  exact (s₁.vert_comp (s₂.vert_comp s₃)).w

/-- **The rational quotient Tor comparison sends an induced class to its mapped torsion element.**
For a homomorphism $f:A\to B$, the torsion element corresponding to the image of a first Tor
class is $f$ of the original torsion element. The coefficient group is fixed at
$\mathbb Q/\mathbb Z$; the map on Tor changes the first argument.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 2, printed p. 267, for the isomorphism. This naturality formula is derived here. -/
lemma map_torsion {A B : ModuleCat.{0} ℤ} (f : A ⟶ B) (x) :
    (torsionEquiv B
      (((Tor (ModuleCat.{0} ℤ) 1).map f).app (ModuleCat.of ℤ (AddCircle (1 : ℚ))) x)).val =
      f (torsionEquiv A x).val := by
  rw [torsionEquiv_val, torsionEquiv_val]; exact ConcreteCategory.congr_hom (boundary_natural f) x

end ModuleCat.RationalQuotientTor
