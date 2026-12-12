/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open Cardinal Set
open scoped Cardinal

private lemma rightBranch (W : WeierstrassCurve ℝ) :
    ∃ M : ℝ, ∀ x > M, ∃ y : ℝ, W.toAffine.Equation x y := by
  refine ⟨1 + |W.a₂| + |W.a₄| + |W.a₆|, fun x hx ↦ ?_⟩
  have h1 : 1 ≤ x := by linarith [abs_nonneg W.a₂, abs_nonneg W.a₄, abs_nonneg W.a₆]
  have h2 : x ≤ x^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ x) (sub_nonneg.mpr h1)]
  have b : |W.a₄| + |W.a₆| ≤ x + W.a₂ := by linarith [neg_abs_le W.a₂]
  let r := x^3 + W.a₂*x^2 + W.a₄*x + W.a₆
  have hr : 0 ≤ r := by
    dsimp [r]; nlinarith [mul_nonneg (sub_nonneg.mpr b) (sq_nonneg x),
      mul_nonneg (abs_nonneg W.a₄) (sub_nonneg.mpr h2),
      mul_nonneg (abs_nonneg W.a₆) (by linarith : 0 ≤ x^2-1),
      mul_nonneg (by linarith [neg_abs_le W.a₄] : 0 ≤ W.a₄+|W.a₄|) (by linarith : 0 ≤ x),
      neg_abs_le W.a₆]
  let v := W.a₁*x + W.a₃
  refine ⟨(Real.sqrt (v^2+4*r)-v)/2,(W.toAffine.equation_iff ..).mpr ?_⟩
  have H := Real.sq_sqrt (by positivity : 0 ≤ v^2+4*r); dsimp only [v,r] at H ⊢
  change ((Real.sqrt _ - _)/2)^2 + W.a₁*x*((Real.sqrt _ - _)/2) +
    W.a₃*((Real.sqrt _ - _)/2) = _; linear_combination H / 4

private lemma realSize (W : WeierstrassCurve ℝ) [_realSizeElliptic : W.IsElliptic] :
    #(W.toAffine.Point) = 𝔠 := by
  obtain ⟨M,H⟩ := rightBranch W
  let f (x : Set.Ioi M) := W.toAffine.pointEquiv.symm
    (some ⟨(x.val,(H x.val x.property).choose),(H x.val x.property).choose_spec⟩)
  have inj : Function.Injective f := by
    intro a b eq; have e := W.toAffine.pointEquiv.symm.injective eq
    exact Subtype.ext (congrArg Prod.fst (congrArg Subtype.val (Option.some.inj e)))
  apply le_antisymm _ ((mk_Ioi_real M) ▸ mk_le_of_injective inj)
  rw [mk_congr W.toAffine.pointEquiv]; change #(Option _) ≤ 𝔠
  rw [mk_option]; calc _ ≤ #(ℝ × ℝ) + 1 := add_le_add (mk_subtype_le _) le_rfl
                       _ = 𝔠 := by
                         simp [mk_prod,mk_real,continuum_mul_self,add_one_eq aleph0_lt_continuum.le]

/-- **Countable subgroups of a real elliptic curve have continuum index.**
A real elliptic curve has continuum many real points, including its point at infinity. Modulo
any countable subgroup there are still continuum many cosets. In particular the point group
is not finitely generated.

Source: posed as an exercise in William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §6.6, Exercise 6.5, p. 146, with solution on p. 153,
<https://wstein.org/ent/ent.pdf#page=153>. Stein asks for failure of finite generation and
argues using an uncountable set of abscissas. The exact cardinalities are derived here. -/
public theorem real_elliptic_points_mod_countable_subgroup (W : WeierstrassCurve ℝ)
    [_realQuotientElliptic : W.IsElliptic] :
    #(W.toAffine.Point) = 𝔠 ∧
    (∀ H : AddSubgroup W.toAffine.Point, Countable H → #(W.toAffine.Point ⧸ H) = 𝔠) ∧
    ¬ AddGroup.FG W.toAffine.Point := by
  have card := realSize W
  refine ⟨card,?_,?_⟩
  · intro H h; have eq := mk_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s:=H))
    rw [mk_prod,lift_id,lift_id,card] at eq
    have low : #(W.toAffine.Point ⧸ H) ≤ 𝔠 := mk_quotient_le.trans_eq card
    apply low.antisymm; by_contra! lt
    have mx := mul_le_max (#(W.toAffine.Point ⧸ H)) (#H)
    rw [← eq] at mx
    exact (not_lt_of_ge mx) (max_lt (max_lt lt (mk_le_aleph0.trans_lt aleph0_lt_continuum))
      aleph0_lt_continuum)
  · intro fg
    obtain ⟨α,fin,f,sur⟩ := AddGroup.fg_iff_exists_freeAddGroup_hom_surjective_finite.mp fg
    have words : Countable (FreeAddGroup α) := by
      change Countable (Quot _); infer_instance
    have h : Countable W.toAffine.Point := Function.Surjective.countable sur
    exact aleph0_lt_continuum.not_ge (card ▸ mk_le_aleph0 (α:=W.toAffine.Point))

end MetaMathlibExt
