/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LeibnizInterlacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cross products need not alternate with their sum -/

open MetaMathlibExt

namespace LeibnizCounterexample
open Polynomial

private noncomputable def quad (r : ℝ) : ℝ[X] := (X - C (-r)) * (X - C r)
private lemma monicQ (r : ℝ) : (quad r).Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
private lemma degreeQ (r : ℝ) : (quad r).natDegree = 2 := by
  rw [quad, natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero]
  simp
private lemma rootsQ (r : ℝ) : (quad r).roots = ([-r, r] : List ℝ) := by
  rw [quad, roots_mul ((monicQ r).ne_zero), roots_X_sub_C, roots_X_sub_C]; rfl
private lemma realQ (r : ℝ) : HasOnlyRealRoots (quad r) := by
  refine ⟨(monicQ _).ne_zero, ?_⟩; rw [degreeQ, rootsQ]; rfl
private lemma realX : HasOnlyRealRoots (X : ℝ[X]) := ⟨X_ne_zero, by simp⟩
private lemma inter (r : ℝ) (hr : 0 ≤ r) : RealInterlaces X (quad r) := by
  refine ⟨X_ne_zero, (monicQ r).ne_zero, by rw [natDegree_X, degreeQ], [0], [-r, r],
    by simp, (rootsQ r).symm, by simp, by rw [degreeQ]; rfl, by simp,
    by simp; linarith, ?_⟩
  simpa [ListInterlaces] using hr

private lemma rootsTriple (r : ℝ) : (quad r * X).roots = (([-r, 0, r] : List ℝ) : Multiset ℝ) := by
  rw [roots_mul (mul_ne_zero (monicQ _).ne_zero X_ne_zero), rootsQ, roots_X]
  change (([-r, r, 0] : List ℝ) : Multiset ℝ) = _
  exact Multiset.coe_eq_coe.mpr (List.Perm.cons _ (List.Perm.swap _ _ []))

private lemma sorted_eq {l t : List ℝ} {p : ℝ[X]} (hl : (l : Multiset ℝ) = p.roots)
    (ht : p.roots = (t : Multiset ℝ)) (hs : l.Pairwise (· ≤ ·)) (hs' : t.Pairwise (· ≤ ·)) :
    l = t :=
  List.Perm.eq_of_pairwise' hs hs' (Multiset.coe_eq_coe.mp (hl.trans ht))

private noncomputable abbrev S := quad 7 * X + X * quad 1
private lemma rootsS : S.roots = (([-5, 0, 5] : List ℝ) : Multiset ℝ) := by
  have e : S = C 2 * (quad 5 * X) := by simp only [S, quad, map_neg, map_ofNat, map_one]; ring
  rw [e, roots_C_mul _ (by norm_num : (2 : ℝ) ≠ 0), rootsTriple]

private lemma not_alt (r : ℝ) (hr : 0 ≤ r) (h : r ≠ 5) : ¬ RealAlternates S (quad r * X) := by
  rintro ⟨_, _, _, l, t, hl, ht, _, _, hs, hs', alt⟩
  obtain rfl : l = [-5, 0, 5] := sorted_eq hl rootsS hs (by norm_num)
  obtain rfl : t = [-r, 0, r] := sorted_eq ht (rootsTriple r) hs' (by simp; linarith)
  rcases alt with h₁ | h₂ <;> simp only [ListAlternates] at * <;>
    rcases ‹_ ∧ _ ∧ _› with ⟨ha, _, _, _, hb⟩ <;> exact h (by linarith)

private lemma disjoint_roots : ∀ x : ℝ, ¬((quad 7).IsRoot x ∧ (quad 1).IsRoot x) := by
  rintro x ⟨hf, hg⟩
  simp [quad, IsRoot.def] at hf hg
  rcases hf with h | h <;> rcases hg with e | e <;> linarith

-- The two input pairs interlace, but both equal-degree comparisons fail.
private theorem witness : 0 < (quad 7).leadingCoeff ∧ 0 < (X : ℝ[X]).leadingCoeff ∧
    0 < (quad 1).leadingCoeff ∧ HasOnlyRealRoots (quad 7) ∧ HasOnlyRealRoots X ∧
    HasOnlyRealRoots (quad 1) ∧ (∀ x : ℝ, ¬((quad 7).IsRoot x ∧ (quad 1).IsRoot x)) ∧
    RealInterlaces X (quad 7) ∧ RealInterlaces X (quad 1) ∧ ¬ RealAlternates S (quad 7 * X) ∧
    ¬ RealAlternates S (X * quad 1) := by
  exact ⟨by rw [(monicQ 7).leadingCoeff]; norm_num, by simp,
    by rw [(monicQ 1).leadingCoeff]; norm_num, realQ _, realX, realQ _, disjoint_roots,
    inter 7 (by norm_num), inter 1 (by norm_num), not_alt 7 (by norm_num) (by norm_num),
    by rw [mul_comm X]; exact not_alt 1 (by norm_num) (by norm_num)⟩

-- Express the failure with the two quadratics in expanded form as well.
example :
    let f := (X : ℝ[X]) ^ 2 - 49
    let g := (X : ℝ[X]) ^ 2 - 1
    let s := f * X + X * g
    ¬ RealAlternates s (f * X) ∧ ¬ RealAlternates s (X * g) := by
  have e7 : quad 7 = X ^ 2 - 49 := by simp only [quad, map_neg, map_ofNat]; ring
  have e1 : quad 1 = X ^ 2 - 1 := by simp only [quad, map_neg, map_one]; ring
  simpa only [S, e7, e1] using witness.2.2.2.2.2.2.2.2.2

-- In the very same example, the sum still fits between the two degree-difference pairs.
example : RealInterlaces (X * X) S ∧ RealInterlaces S (quad 7 * quad 1) ∧ HasOnlyRealRoots S := by
  obtain ⟨hf, hx, hg, hfr, hxr, hgr, hco, hif, hig, _, _⟩ := witness
  exact leibniz_rule_interlacing _ _ _ _ hf hx hg hx hfr hxr hgr hxr hco hif hig

end LeibnizCounterexample
