/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.ParallelMaps.Collar
import Mathlib.Tactic

/-!
# Coordinates on the open cylinder and its two collars
-/

@[expose] public noncomputable section
open Set Topology
open scoped unitInterval
namespace HomotopyCoequalizer
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y))

abbrev meet := (U f g ∩ V f g : Set (Space f g))
def chart : (J × X) ≃ₜ (V f g) := (inside_open f g).isEmbedding.toHomeomorph

def mid : J := ⟨⟨1/2, by norm_num⟩, by change 0 < (1/2 : ℝ) ∧ (1/2 : ℝ) < 1; norm_num⟩
def early : J := ⟨⟨1/4, by norm_num⟩, by change 0 < (1/4 : ℝ) ∧ (1/4 : ℝ) < 1; norm_num⟩
def late : J := ⟨⟨3/4, by norm_num⟩, by change 0 < (3/4 : ℝ) ∧ (3/4 : ℝ) < 1; norm_num⟩

private lemma bounds (t v s : I) : min t v ≤ Icc.convexComb t v s ∧
    Icc.convexComb t v s ≤ max t v := by
  rcases le_total t v with h | h
  · simpa [min_eq_left h, max_eq_right h] using ⟨Icc.le_convexComb h s, Icc.convexComb_le h s⟩
  · have lo := Icc.le_convexComb h (unitInterval.symm s)
    have hi := Icc.convexComb_le h (unitInterval.symm s)
    rw [Icc.convexComb_symm] at lo hi
    rw [min_eq_right h, max_eq_left h]; exact ⟨lo,hi⟩

private def blend (s : I) (t v : J) : J :=
  ⟨Icc.convexComb t.val v.val s,
    lt_of_lt_of_le (lt_min t.2.1 v.2.1) (bounds _ _ _).1,
    lt_of_le_of_lt (bounds _ _ _).2 (max_lt t.2.2 v.2.2)⟩

private lemma blend_cts {A : Type*} [TopologicalSpace A] {s : A → I} {t v : A → J}
    (hs : Continuous s) (ht : Continuous t) (hv : Continuous v) :
    Continuous (fun a => blend (s a) (t a) (v a)) :=
  (Icc.continuous_convexComb_prod.comp ((continuous_subtype_val.comp ht).prodMk
    ((continuous_subtype_val.comp hv).prodMk hs))).subtype_mk _

private def projectEquiv : ContinuousMap.HomotopyEquiv (J × X) X where
  toFun := ⟨Prod.snd, continuous_snd⟩
  invFun := ⟨fun x => (mid,x), continuous_const.prodMk continuous_id⟩
  left_inv := ⟨{ toFun := fun z => (blend z.1 mid z.2.1, z.2.2)
                 continuous_toFun := (blend_cts continuous_fst continuous_const
                   continuous_snd.fst).prodMk continuous_snd.snd
                 map_zero_left := fun _ => Prod.ext (Subtype.ext (Icc.convexComb_zero ..)) rfl
                 map_one_left := fun _ => Prod.ext (Subtype.ext (Icc.convexComb_one ..)) rfl }⟩
  right_inv := ContinuousMap.Homotopic.refl _

@[no_expose] def tubeEquiv : ContinuousMap.HomotopyEquiv (V f g) X :=
  (chart f g).symm.toHomotopyEquiv.trans projectEquiv

lemma tube_read (w : V f g) : (tubeEquiv f g).toFun w = ((chart f g).symm w).2 := by
  rw [tubeEquiv]; rfl

private def toV : C(meet f g,V f g) := ⟨fun q => ⟨q.val,q.property.2⟩,
  continuous_subtype_val.subtype_mk _⟩
abbrev coords (q : meet f g) := (chart f g).symm ⟨q.val,q.property.2⟩
private lemma coords_cts : Continuous (coords f g) :=
  (chart f g).symm.continuous.comp (toV f g).continuous
lemma coords_val (q : meet f g) : inside f g (coords f g q) = q.val :=
  congrArg Subtype.val ((chart f g).apply_symm_apply (toV f g q))
lemma coords_wing (q : meet f g) : wing (coords f g q).1.val := by
  have h := q.property.1; rwa [← coords_val f g q] at h

private def time (q : meet f g) : ℝ := (coords f g q).1.val
private lemma time_cts : Continuous (time f g) := continuous_subtype_val.comp
  (continuous_subtype_val.comp (coords_cts f g).fst)
private lemma no_mid (q : meet f g) : time f g q ≠ 1/2 := by
  have h := coords_wing f g q
  change time f g q < 1/3 ∨ 2/3 < time f g q at h; rcases h <;> linarith

@[no_expose] def tag : C(meet f g,X ⊕ X) where
  toFun q := if time f g q ≤ 1/2 then Sum.inl (coords f g q).2 else Sum.inr (coords f g q).2
  continuous_toFun := (continuous_inl.comp (coords_cts f g).snd).if_le
    (continuous_inr.comp (coords_cts f g).snd) (time_cts f g) continuous_const
    (fun q h => (no_mid f g q h).elim)

def pick (t : J) (ht : wing t.val) : C(X,meet f g) where
  toFun x := ⟨inside f g (t,x),ht,⟨(t,x),rfl⟩⟩
  continuous_toFun :=
    ((inside f g).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

def low := pick f g early (Or.inl (by norm_num [early]))
def high := pick f g late (Or.inr (by norm_num [late]))
lemma coords_low (x : X) : coords f g (low f g x) = (early,x) := (chart f g).symm_apply_apply _
lemma coords_high (x : X) : coords f g (high f g x) = (late,x) := (chart f g).symm_apply_apply _

private def mark : C(X ⊕ X,meet f g) :=
  ⟨Sum.elim (low f g) (high f g), (low f g).continuous.sumElim (high f g).continuous⟩

private def chosen (q : meet f g) : J := if time f g q ≤ 1/2 then early else late
private lemma chosen_cts : Continuous (chosen f g) := continuous_const.if_le continuous_const
  (time_cts f g) continuous_const (fun q h => (no_mid f g q h).elim)

private lemma blend_wing (s : I) (q : meet f g) :
    wing (blend s (chosen f g q) (coords f g q).1).val := by
  have hb := bounds (chosen f g q).val (coords f g q).1.val s
  have h := coords_wing f g q; change time f g q < 1/3 ∨ 2/3 < time f g q at h
  have hu : ((blend s (chosen f g q) (coords f g q).1).val : ℝ) ≤
      max ((chosen f g q).val : ℝ) (time f g q) := hb.2
  have hd : min ((chosen f g q).val : ℝ) (time f g q) ≤
      ((blend s (chosen f g q) (coords f g q).1).val : ℝ) := hb.1
  rcases h with hl | hr
  · apply Or.inl; apply lt_of_le_of_lt hu; apply max_lt
    · simp only [chosen, ite_eq_left (by linarith : time f g q ≤ 1/2)]; norm_num [early]
    · exact hl
  · apply Or.inr; apply lt_of_lt_of_le _ hd; apply lt_min
    · simp only [chosen, ite_eq_right (by linarith : ¬time f g q ≤ 1/2)]; norm_num [late]
    · exact hr

private def interp (s : I) (q : meet f g) : meet f g :=
  let v := (blend s (chosen f g q) (coords f g q).1, (coords f g q).2)
  ⟨inside f g v,blend_wing f g s q,⟨v,rfl⟩⟩

/-- **The open collar intersection has the homotopy type of two copies of the source.** The
intersection of the open cylinder with the two endpoint collars is homotopy equivalent to
the disjoint union of two copies of $X$. The inverse puts the first copy at time one quarter
and the second at time three quarters. No connectedness of $X$ is needed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed p. 151, for the two ordered ends.
The open-overlap model and its marked slices are derived here. -/
@[no_expose] def overlapEquiv : ContinuousMap.HomotopyEquiv (meet f g) (X ⊕ X) where
  toFun := tag f g
  invFun := mark f g
  right_inv := by
    have h : (tag f g).comp (mark f g) = ContinuousMap.id (X ⊕ X) := by
      ext (x | x) : 1
      · change (if time f g (low f g x) ≤ 1/2 then Sum.inl (coords f g (low f g x)).2
          else Sum.inr (coords f g (low f g x)).2) = Sum.inl x
        norm_num [time,coords_low,early]
      · change (if time f g (high f g x) ≤ 1/2 then Sum.inl (coords f g (high f g x)).2
          else Sum.inr (coords f g (high f g x)).2) = Sum.inr x
        norm_num [time,coords_high,late]
    exact h.symm ▸ ContinuousMap.Homotopic.refl _
  left_inv := by
    constructor; refine { toFun := fun z => interp f g z.1 z.2, continuous_toFun := ?_,
                          map_zero_left := ?_, map_one_left := ?_ }
    · apply Continuous.subtype_mk; apply (inside f g).continuous.comp
      exact (blend_cts continuous_fst ((chosen_cts f g).comp continuous_snd)
        ((coords_cts f g).fst.comp continuous_snd)).prodMk
          ((coords_cts f g).snd.comp continuous_snd)
    · intro q; apply Subtype.ext
      change inside f g (_,_) = (mark f g (tag f g q)).val
      have ht : blend 0 (chosen f g q) (coords f g q).1 = chosen f g q :=
        Subtype.ext (Icc.convexComb_zero ..)
      rw [ht]; by_cases h : time f g q ≤ 1/2 <;>
        simp only [mark, tag, chosen, ContinuousMap.coe_mk, h, ↓reduceIte, Sum.elim_inl,
          Sum.elim_inr] <;> rfl
    · intro q; apply Subtype.ext
      change inside f g (_,_) = q.val
      have ht : blend 1 (chosen f g q) (coords f g q).1 = (coords f g q).1 :=
        Subtype.ext (Icc.convexComb_one ..)
      rw [ht]; exact coords_val f g q

lemma overlap_inv_low (x : X) : (overlapEquiv f g).invFun (Sum.inl x) = low f g x := by
  rw [overlapEquiv]; rfl
lemma overlap_inv_high (x : X) : (overlapEquiv f g).invFun (Sum.inr x) = high f g x := by
  rw [overlapEquiv]; rfl

end HomotopyCoequalizer
