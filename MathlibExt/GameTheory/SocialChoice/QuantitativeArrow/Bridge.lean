/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.Arrow
public import MathlibExt.GameTheory.SocialChoice.QuantitativeArrow.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Preorder.Finite

/-!
# Pairwise constitutions and social welfare functions

The ranking of a finite strict total order gives a change of coordinates for
voter profiles and transitive outcomes. It preserves independence of irrelevant
alternatives.
-/

namespace MathlibExt.GameTheory.SocialChoice.QuantitativeArrow

open MathlibExt.Order (StrictTotalOrder)

private def rankingToOrder {k : ℕ} (r : Ranking k) : StrictTotalOrder (Fin k) where
  lt a b := r a < r b
  irrefl a := lt_irrefl (r a)
  trans := lt_trans
  total h := lt_or_gt_of_ne (fun e => h (r.injective e))

private noncomputable def orderToRanking {k : ℕ} (o : StrictTotalOrder (Fin k)) : Ranking k := by
  classical
  let olinear := linearOrderOfSTO o.lt
  let e := @Fintype.orderIsoFinOfCardEq (Fin k) olinear inferInstance k (Fintype.card_fin k)
  exact e.toEquiv.symm

private theorem orderToRanking_lt_iff {k : ℕ} (o : StrictTotalOrder (Fin k)) (a b : Fin k) :
    orderToRanking o a < orderToRanking o b ↔ o.lt a b := by
  classical
  let olinear := linearOrderOfSTO o.lt
  let e := @Fintype.orderIsoFinOfCardEq (Fin k) olinear inferInstance k (Fintype.card_fin k)
  change e.toEquiv.symm a < e.toEquiv.symm b ↔ _
  have h : o.lt (e.toEquiv (e.toEquiv.symm a)) (e.toEquiv (e.toEquiv.symm b)) ↔
      e.toEquiv.symm a < e.toEquiv.symm b :=
    @OrderIso.lt_iff_lt (Fin k) (Fin k) inferInstance olinear.toPreorder e _ _
  simpa only [Equiv.apply_symm_apply] using h.symm

/-- A permutation of rank positions determines a strict total order, and each strict total
order has a unique increasing enumeration by rank. -/
public noncomputable def rankingEquivStrictTotalOrder (k : ℕ) :
    Ranking k ≃ StrictTotalOrder (Fin k) where
  toFun := rankingToOrder
  invFun := orderToRanking
  left_inv r := by
    have h : StrictMono (fun x => orderToRanking (rankingToOrder r) (r.symm x)) := by
      intro a b hab
      apply (orderToRanking_lt_iff ..).mpr
      change r (r.symm a) < r (r.symm b)
      simpa only [Equiv.apply_symm_apply] using hab
    apply Equiv.ext
    intro a
    simpa only [Equiv.symm_apply_apply] using h.apply_eq (x := r a)
  right_inv o := by
    apply StrictTotalOrder.ext
    funext a b
    exact propext (orderToRanking_lt_iff o a b)

/-- The order associated with a ranking compares rank positions. -/
public theorem rankingEquivStrictTotalOrder_apply_lt_iff {k : ℕ}
    (r : Ranking k) (a b : Fin k) :
    (rankingEquivStrictTotalOrder k r).lt a b ↔ r a < r b :=
  Iff.rfl

/-- Ranking positions in a strict total order preserves and reflects preference. -/
public theorem rankingEquivStrictTotalOrder_symm_apply_lt_iff {k : ℕ}
    (o : StrictTotalOrder (Fin k)) (a b : Fin k) :
    (rankingEquivStrictTotalOrder k).symm o a < (rankingEquivStrictTotalOrder k).symm o b ↔
      o.lt a b :=
  orderToRanking_lt_iff o a b

private theorem reverse_lt_iff_not_lt {k : ℕ} (o : StrictTotalOrder (Fin k))
    {a b : Fin k} (hne : a ≠ b) : o.lt b a ↔ ¬ o.lt a b :=
  ⟨fun hba hab => o.irrefl a (o.trans hab hba), (o.total hne).resolve_left⟩

private theorem lt_iff_of_pair_lt_iff {k : ℕ} (o o' : StrictTotalOrder (Fin k))
    (h : ∀ p : AlternativePair k, o.lt p.val.1 p.val.2 ↔ o'.lt p.val.1 p.val.2)
    (a b : Fin k) : o.lt a b ↔ o'.lt a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact h ⟨(a, b), hab⟩
  · exact ⟨fun ha => (o.irrefl a ha).elim, fun ha => (o'.irrefl a ha).elim⟩
  · rw [reverse_lt_iff_not_lt o (ne_of_lt hba), reverse_lt_iff_not_lt o' (ne_of_lt hba)]
    exact (h ⟨(b, a), hba⟩).not

private theorem rankingOutcome_injective {k : ℕ} : Function.Injective (@rankingOutcome k) := by
  intro r s hrs
  apply (rankingEquivStrictTotalOrder k).injective
  apply StrictTotalOrder.ext
  funext a b
  apply propext
  apply lt_iff_of_pair_lt_iff
  intro p
  exact decide_eq_decide.mp (congrFun hrs p)

private noncomputable def transitiveOutcomeEquiv (k : ℕ) :
    {o : SocialOutcome k // TransitiveOutcome o} ≃ StrictTotalOrder (Fin k) :=
  (Equiv.ofBijective (fun r => (⟨rankingOutcome r, ⟨r, rfl⟩⟩ :
    {o : SocialOutcome k // TransitiveOutcome o})) (by
    constructor
    · intro r s h
      exact rankingOutcome_injective (congrArg Subtype.val h)
    · intro o
      obtain ⟨r, hr⟩ := o.property
      exact ⟨r, Subtype.ext hr.symm⟩)).symm.trans (rankingEquivStrictTotalOrder k)

/-- Transitive pairwise constitutions on finite profiles correspond to Arrow social welfare
functions. Voters and the social outcome use the same ranking convention. -/
public noncomputable def transitiveConstitutionEquivSocialWelfareFunction (k n : ℕ) :
    {F : Constitution k n // TransitiveConstitution F} ≃
      ArrowWanted.SocialWelfareFunction (Fin k) (Fin n) where
  toFun F x :=
    (transitiveOutcomeEquiv k)
      ⟨F.1 (fun i => (rankingEquivStrictTotalOrder k).symm (x i)), F.2 _⟩
  invFun W :=
    ⟨fun x => ((transitiveOutcomeEquiv k).symm
      (W (fun i => rankingEquivStrictTotalOrder k (x i)))).1,
      fun x => ((transitiveOutcomeEquiv k).symm
        (W (fun i => rankingEquivStrictTotalOrder k (x i)))).2⟩
  left_inv F := by
    apply Subtype.ext
    funext x
    change ((transitiveOutcomeEquiv k).symm ((transitiveOutcomeEquiv k)
      ⟨F.1 (fun i => (rankingEquivStrictTotalOrder k).symm (rankingEquivStrictTotalOrder k (x i))),
        F.2 _⟩)).1 = F.1 x
    simp only [Equiv.symm_apply_apply]
  right_inv W := by
    funext x
    change (transitiveOutcomeEquiv k)
      ((transitiveOutcomeEquiv k).symm
        (W (fun i => rankingEquivStrictTotalOrder k ((rankingEquivStrictTotalOrder k).symm (x i))))) =
          W x
    simp only [Equiv.apply_symm_apply]

/-- The comparison of a converted social welfare function is true exactly when the
social order prefers the first alternative to the second. -/
@[simp]
public theorem transitiveConstitutionEquivSocialWelfareFunction_symm_apply_eq_true_iff
    {k n : ℕ}
    (W : ArrowWanted.SocialWelfareFunction (Fin k) (Fin n)) (x : Profile k n)
    (p : AlternativePair k) :
    ((transitiveConstitutionEquivSocialWelfareFunction k n).symm W).1 x p = true ↔
      (W (fun i => rankingEquivStrictTotalOrder k (x i))).lt p.val.1 p.val.2 := by
  change rankingOutcome ((rankingEquivStrictTotalOrder k).symm
    (W (fun i => rankingEquivStrictTotalOrder k (x i)))) p = true ↔ _
  rw [rankingOutcome, decide_eq_true_eq, rankingEquivStrictTotalOrder_symm_apply_lt_iff]

/-- The social order of a converted constitution prefers the first alternative to the second
exactly when the constitution's comparison at the corresponding ranking profile is true. -/
@[simp]
public theorem transitiveConstitutionEquivSocialWelfareFunction_apply_lt_iff {k n : ℕ}
    (F : {F : Constitution k n // TransitiveConstitution F})
    (x : ArrowWanted.Profile (Fin k) (Fin n)) (p : AlternativePair k) :
    (transitiveConstitutionEquivSocialWelfareFunction k n F x).lt p.val.1 p.val.2 ↔
      F.1 (fun i => (rankingEquivStrictTotalOrder k).symm (x i)) p = true := by
  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
    (transitiveConstitutionEquivSocialWelfareFunction_symm_apply_eq_true_iff
      (transitiveConstitutionEquivSocialWelfareFunction k n F)
      (fun i => (rankingEquivStrictTotalOrder k).symm (x i)) p).symm

private theorem iia_symm_iff {k n : ℕ} (W : ArrowWanted.SocialWelfareFunction (Fin k) (Fin n)) :
    IndependentOfIrrelevantAlternatives
      ((transitiveConstitutionEquivSocialWelfareFunction k n).symm W).1 ↔ ArrowWanted.IsIIA W := by
  constructor
  · intro h x y a b hxy
    have hOrdered (u v : Fin k) (huv : u < v)
        (hvote : ∀ i, (x i).lt u v ↔ (y i).lt u v) :
        (W x).lt u v ↔ (W y).lt u v := by
      let p : AlternativePair k := ⟨(u, v), huv⟩
      let rx : Profile k n := fun i => (rankingEquivStrictTotalOrder k).symm (x i)
      let ry : Profile k n := fun i => (rankingEquivStrictTotalOrder k).symm (y i)
      have heq := h p rx ry (fun i => decide_eq_decide.mpr
        ((rankingEquivStrictTotalOrder_symm_apply_lt_iff (x i) u v).trans
          ((hvote i).trans (rankingEquivStrictTotalOrder_symm_apply_lt_iff (y i) u v).symm)))
      have hx := transitiveConstitutionEquivSocialWelfareFunction_symm_apply_eq_true_iff W rx p
      have hy := transitiveConstitutionEquivSocialWelfareFunction_symm_apply_eq_true_iff W ry p
      rw [heq] at hx
      simpa only [rx, ry, Equiv.apply_symm_apply] using hx.symm.trans hy
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hOrdered a b hab hxy
    · exact ⟨fun ha => ((W x).irrefl a ha).elim, fun ha => ((W y).irrefl a ha).elim⟩
    · have hvote (i : Fin n) : (x i).lt b a ↔ (y i).lt b a := by
        exact (reverse_lt_iff_not_lt (x i) (ne_of_gt hba)).trans
          ((hxy i).not.trans (reverse_lt_iff_not_lt (y i) (ne_of_gt hba)).symm)
      exact (reverse_lt_iff_not_lt (W x) (ne_of_lt hba)).trans
        ((hOrdered b a hba hvote).not.trans (reverse_lt_iff_not_lt (W y) (ne_of_lt hba)).symm)
  · intro h p x y hxy
    apply Bool.eq_iff_iff.mpr
    simp only [transitiveConstitutionEquivSocialWelfareFunction_symm_apply_eq_true_iff]
    apply h
    intro i
    exact decide_eq_decide.mp (hxy i)

/-- The finite change of coordinates preserves and reflects Arrow's IIA predicate. -/
public theorem independentOfIrrelevantAlternatives_iff_isIIA {k n : ℕ}
    (F : {F : Constitution k n // TransitiveConstitution F}) :
    IndependentOfIrrelevantAlternatives F.1 ↔
      ArrowWanted.IsIIA (transitiveConstitutionEquivSocialWelfareFunction k n F) := by
  simpa only [Equiv.symm_apply_apply] using
    iia_symm_iff (transitiveConstitutionEquivSocialWelfareFunction k n F)

end MathlibExt.GameTheory.SocialChoice.QuantitativeArrow
