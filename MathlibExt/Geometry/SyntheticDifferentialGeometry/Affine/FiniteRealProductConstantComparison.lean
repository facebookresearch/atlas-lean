/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.FiniteRealProductShape

/-!
# Comparing constant indices with the affine representable of a real product

A choice of index defines a point by evaluation at that coordinate, followed by the scalar
map into the test algebra. At a nontrivial test algebra, distinct indices give distinct
points. For a finite index type with at least two elements, all points arise from indices
exactly when the test algebra has no nontrivial idempotents.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat

namespace SyntheticDifferentialGeometry.Affine

universe w

private abbrev productAlgebra (I : Type) := CommAlgCat.of ℝ (I → ℝ)
private abbrev representedProduct (I : Type) : Presheaf.{w} :=
  uliftYoneda.{w}.obj (op (productAlgebra I))

public section

/-- The comparison from constant indices to the actual Yoneda presheaf of the product
algebra evaluates at the chosen coordinate and includes real scalars into the test algebra. -/
def finiteRealProductConstantComparison (I : Type) :
    (Functor.const Locusᵒᵖ).obj (ULift.{w} I : Type w) ⟶
      uliftYoneda.{w}.obj (op (CommAlgCat.of ℝ (I → ℝ))) where
  app U := TypeCat.ofHom fun i ↦ ULift.up (CommAlgCat.ofHom
    ((Algebra.ofId ℝ U.unop.unop).comp (Pi.evalAlgHom ℝ (fun _ : I ↦ ℝ) i.down))).op
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro i
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    exact ((f.unop.unop).hom.commutes (a i.down)).symm

/-- The actual component sends a coordinate `i` to the test algebra map taking `a` to
its `i`-th entry, viewed as a scalar in the test algebra. -/
theorem finiteRealProductConstantComparison_app_apply (I : Type) (A : CommAlgCat.{0} ℝ)
    (i : I) (a : I → ℝ) :
    ((finiteRealProductConstantComparison.{w} I).app (op (op A))
      (ULift.up i)).down.unop a = algebraMap ℝ A (a i) := by
  unfold finiteRealProductConstantComparison
  rfl

end

private theorem constantComparison_single {I : Type} [DecidableEq I]
    (A : CommAlgCat.{0} ℝ) (i j : I) :
    ((finiteRealProductConstantComparison.{w} I).app (op (op A))
      (ULift.up i)).down.unop (Pi.single j 1) = if i = j then 1 else 0 := by
  rw [finiteRealProductConstantComparison_app_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp only [Pi.single_eq_of_ne h, map_zero, ite_eq_right h]

private theorem twoCoordinateFamily {I : Type} [Fintype I] [DecidableEq I]
    {A : CommAlgCat.{0} ℝ} {e : A} (he : IsIdempotentElem e) {p q : I} (hpq : p ≠ q) :
    CompleteOrthogonalIdempotents
      (fun i ↦ (if i = p then e else 0) + (if i = q then 1 - e else 0)) := by
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  constructor
  · intro i j hij
    by_cases hip : i = p
    · subst i
      by_cases hjq : j = q
      · subst j
        simp [hpq, Ne.symm hpq, he.mul_one_sub_self]
      · simp [hpq, Ne.symm hij, hjq]
    · by_cases hiq : i = q
      · subst i
        by_cases hjp : j = p
        · subst j
          simp [hpq, Ne.symm hpq, he.one_sub_mul_self]
        · simp [hip, hjp, Ne.symm hij]
      · simp [hip, hiq]
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    abel

public section

/-- For at least two indices and a nontrivial test algebra, the actual constant comparison is
bijective at that stage exactly when every idempotent in the test algebra is zero or one. -/
theorem finiteRealProductConstantComparison_bijective_iff (I : Type) [Finite I] [Nontrivial I]
    (A : CommAlgCat.{0} ℝ) [Nontrivial A] :
    Function.Bijective ((finiteRealProductConstantComparison.{w} I).app (op (op A))) ↔
      ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  classical
  let := Fintype.ofFinite I
  let equivalence := finiteRealProductPointEquiv I A
  let readAt (j : I) (x : (representedProduct.{w} I).obj (op (op A))) : A :=
    x.down.unop (Pi.single j 1)
  constructor
  · intro h e he
    obtain ⟨p, q, hpq⟩ := exists_pair_ne I
    let family : {f : I → A // CompleteOrthogonalIdempotents f} :=
      ⟨fun i ↦ (if i = p then e else 0) + (if i = q then 1 - e else 0),
        twoCoordinateFamily he hpq⟩
    let point := equivalence.symm family
    obtain ⟨i, hi⟩ := h.2 (ULift.up point.op)
    have hval : point (Pi.single p 1) = e := by
      have hf := congrArg (fun g : {f : I → A // CompleteOrthogonalIdempotents f} ↦ g.1 p)
        (equivalence.apply_symm_apply family)
      change (finiteRealProductPointEquiv I A point).1 p = _ at hf
      rw [finiteRealProductPointEquiv_apply] at hf
      exact hf.trans (by simp [family, hpq])
    have hread := congrArg (readAt p) hi
    change ((finiteRealProductConstantComparison.{w} I).app (op (op A))
      (ULift.up i.down)).down.unop (Pi.single p 1) = point (Pi.single p 1) at hread
    rw [constantComparison_single, hval] at hread
    by_cases hip : i.down = p
    · exact Or.inr (by simpa only [ite_eq_left hip] using hread.symm)
    · exact Or.inl (by simpa only [ite_eq_right hip] using hread.symm)
  · intro h
    constructor
    · intro i j hij
      apply ULift.ext
      by_contra hne
      have hr := congrArg (readAt i.down) hij
      change ((finiteRealProductConstantComparison.{w} I).app (op (op A))
          (ULift.up i.down)).down.unop (Pi.single i.down 1) =
        ((finiteRealProductConstantComparison.{w} I).app (op (op A))
          (ULift.up j.down)).down.unop (Pi.single i.down 1) at hr
      rw [constantComparison_single, constantComparison_single,
        ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at hr
      exact one_ne_zero hr
    · intro point
      let family := equivalence point.down.unop
      have hex : ∃ i, family.1 i = 1 := by
        by_contra! hn
        have hz (i : I) : family.1 i = 0 := (h _ (family.2.idem i)).resolve_right (hn i)
        exact zero_ne_one (by simpa only [hz, Finset.sum_const_zero] using family.2.complete)
      obtain ⟨i, hi⟩ := hex
      refine ⟨ULift.up i, ?_⟩
      apply ULift.ext
      apply Quiver.Hom.unop_inj
      apply equivalence.injective
      apply Subtype.ext
      funext j
      change (finiteRealProductPointEquiv I A _).1 j = (finiteRealProductPointEquiv I A _).1 j
      rw [finiteRealProductPointEquiv_apply, finiteRealProductPointEquiv_apply,
        constantComparison_single]
      refine (show (if i = j then 1 else 0) = family.1 j from ?_).trans
        (finiteRealProductPointEquiv_apply point.down.unop j)
      by_cases hij : i = j
      · subst j
        exact (ite_eq_left rfl).trans hi.symm
      · have hz : family.1 i * family.1 j = 0 := family.2.ortho hij
        rw [hi, one_mul] at hz
        exact (ite_eq_right hij).trans hz.symm

end

end SyntheticDifferentialGeometry.Affine
