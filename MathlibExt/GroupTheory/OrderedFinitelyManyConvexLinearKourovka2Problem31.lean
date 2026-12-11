/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# Ordered groups with finitely many convex subgroups need not be linear

A central extension of the additive group of integer polynomials has a bi-invariant total order,
lexicographic in the evaluation of the polynomial part at a transcendental real number (a Liouville
number) and then the central coordinate. Every convex subgroup is trivial, the central subgroup,
or the whole group. An infinite family has partners that commute with
all other family members but not their own, obstructing faithful finite-dimensional matrix
representations over every field.

## Main results

* [`MathlibExt.GroupTheory.OrderedFinitelyManyConvexLinearKourovka2Problem31Wanted.orderableFinitelyManyConvexIsLinear`](https://arxiv.org/abs/1401.0300v49):
  the universal proposition from Kourovka Problem 2.31.
* [`MathlibExt.GroupTheory.OrderedFinitelyManyConvexLinearKourovka2Problem31Wanted.orderableFinitelyManyConvexIsLinear_refuted`](https://arxiv.org/abs/1401.0300v49):
  the universal proposition is false.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.31 (V. M.
Kopytov). UnsolvedMath record UM-00700106 (`KOU-2.31`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

An ordering of a group is a strict total order invariant under left and right multiplication; a
convex subgroup contains every element lying between two of its elements. "Represented by matrices
over a field" is an injective homomorphism into `GL (Fin n) K` for a field `K : Type`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderedFinitelyManyConvexLinearKourovka2Problem31Wanted

/-- Kourovka 2.31 (V. M. Kopytov): every group admitting an ordering (a strict total order invariant
under left and right multiplication) with only finitely many convex subgroups has a faithful
finite-dimensional linear representation over a field. -/
def orderableFinitelyManyConvexIsLinear : Prop :=
  ∀ (G : Type) [Group G],
    (∃ r : G → G → Prop, IsStrictTotalOrder G r ∧
      (∀ a b c : G, r b c → r (a * b) (a * c) ∧ r (b * a) (c * a)) ∧
      {H : Subgroup G | ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ g : G, r h₁ g → r g h₂ → g ∈ H}.Finite) →
    ∃ (K : Type) (_ : Field K) (n : ℕ) (f : G →* GL (Fin n) K), Function.Injective f

noncomputable section

private abbrev V := Polynomial ℤ

private def pairing (u v : V) : ℤ :=
  u.sum fun k a => if k % 2 = 0 then a * v.coeff (k + 1) else 0

@[simp] private lemma pairing_zero_right (u : V) : pairing u 0 = 0 := by
  simp [pairing, Polynomial.sum_def]

private lemma pairing_add_left (u v w : V) :
    pairing (u + v) w = pairing u w + pairing v w := by
  apply Polynomial.sum_add_index
  · intro i
    simp
  · intro i a b
    split_ifs <;> simp [add_mul]

private lemma pairing_add_right (u v w : V) :
    pairing u (v + w) = pairing u v + pairing u w := by
  unfold pairing
  have h (k : ℕ) (a : ℤ) :
      (if k % 2 = 0 then a * (v + w).coeff (k + 1) else 0) =
      (if k % 2 = 0 then a * v.coeff (k + 1) else 0) +
        (if k % 2 = 0 then a * w.coeff (k + 1) else 0) := by
    split_ifs <;> simp [mul_add]
  simp_rw [h]
  exact Polynomial.sum_add _ _ _

private lemma pairing_neg_left (u v : V) : pairing (-u) v = -pairing u v := by
  have h := pairing_add_left (-u) u v
  rw [neg_add_cancel, pairing, Polynomial.sum_zero_index] at h
  linarith

@[ext] private structure PairGroup where
  vec : V
  center : ℤ

private instance : Group PairGroup where
  one := ⟨0, 0⟩
  mul x y := ⟨x.vec + y.vec, x.center + y.center + pairing x.vec y.vec⟩
  inv x := ⟨-x.vec, -x.center + pairing x.vec x.vec⟩
  mul_assoc x y z := by
    apply PairGroup.ext
    · exact add_assoc ..
    · change x.center + y.center + pairing x.vec y.vec + z.center +
        pairing (x.vec + y.vec) z.vec =
        x.center + (y.center + z.center + pairing y.vec z.vec) + pairing x.vec (y.vec + z.vec)
      rw [pairing_add_left, pairing_add_right]
      abel
  one_mul x := PairGroup.ext (zero_add _) (by
    change 0 + x.center + pairing 0 x.vec = x.center
    simp [pairing])
  mul_one x := PairGroup.ext (add_zero _) (by
    change x.center + 0 + pairing x.vec 0 = x.center
    simp)
  inv_mul_cancel x := PairGroup.ext (neg_add_cancel _) (by
    change -x.center + pairing x.vec x.vec + x.center + pairing (-x.vec) x.vec = 0
    rw [pairing_neg_left]
    abel)

private def x (i : ℕ) : PairGroup := ⟨Polynomial.monomial (2 * i) 1, 0⟩
private def y (i : ℕ) : PairGroup := ⟨Polynomial.monomial (2 * i + 1) 1, 0⟩

private lemma pairing_xy (i j : ℕ) :
    pairing (x i).vec (y j).vec = if i = j then 1 else 0 := by
  classical
  simp [pairing, x, y, Polynomial.coeff_monomial, Finsupp.single_apply, eq_comm]

private lemma pairing_yx (i j : ℕ) : pairing (y i).vec (x j).vec = 0 := by
  simp [pairing, x, y]

private lemma commute_cross (i j : ℕ) (h : i ≠ j) : x i * y j = y j * x i := by
  apply PairGroup.ext
  · exact add_comm ..
  · change 0 + 0 + pairing (x i).vec (y j).vec =
      0 + 0 + pairing (y j).vec (x i).vec
    rw [pairing_xy, pairing_yx, ite_eq_right h]

private lemma not_commute (i : ℕ) : x i * y i ≠ y i * x i := by
  intro h
  have hc := congrArg PairGroup.center h
  change 0 + 0 + pairing (x i).vec (y i).vec =
      0 + 0 + pairing (y i).vec (x i).vec at hc
  simp [pairing_xy, pairing_yx] at hc

private def ev : V →+ ℝ := (Polynomial.aeval (liouvilleNumber 2)).toRingHom.toAddMonoidHom

private lemma ev_injective : Function.Injective ev :=
  transcendental_iff_injective.mp (transcendental_liouvilleNumber (by decide))

private instance : LinearOrder PairGroup :=
  LinearOrder.lift' (fun g : PairGroup => toLex (ev g.vec, g.center)) (by
    intro g h e
    exact PairGroup.ext (ev_injective (congrArg Prod.fst e)) (congrArg Prod.snd e))

private lemma lt_iff (g h : PairGroup) :
    g < h ↔ ev g.vec < ev h.vec ∨ g.vec = h.vec ∧ g.center < h.center := by
  change Prod.Lex _ _ (ev g.vec, g.center) (ev h.vec, h.center) ↔ _
  rw [Prod.lex_iff]
  simp only [ev_injective.eq_iff]

private lemma mul_lt_left (a b c : PairGroup) (h : b < c) : a * b < a * c := by
  rcases (lt_iff b c).mp h with h | ⟨e, h⟩
  · apply (lt_iff _ _).mpr
    exact Or.inl (by change ev (a.vec + b.vec) < ev (a.vec + c.vec); simp only [map_add]; linarith)
  · apply (lt_iff _ _).mpr
    exact Or.inr ⟨congrArg (a.vec + ·) e, by
      change a.center + b.center + pairing a.vec b.vec <
        a.center + c.center + pairing a.vec c.vec
      rw [e]
      linarith⟩

private lemma mul_lt_right (a b c : PairGroup) (h : b < c) : b * a < c * a := by
  rcases (lt_iff b c).mp h with h | ⟨e, h⟩
  · apply (lt_iff _ _).mpr
    exact Or.inl (by change ev (b.vec + a.vec) < ev (c.vec + a.vec); simp only [map_add]; linarith)
  · apply (lt_iff _ _).mpr
    exact Or.inr ⟨congrArg (· + a.vec) e, by
      change b.center + a.center + pairing b.vec a.vec <
        c.center + a.center + pairing c.vec a.vec
      rw [e]
      linarith⟩

private lemma not_linear (K : Type) [Field K] (n : ℕ)
    (f : PairGroup →* GL (Fin n) K) (hf : Function.Injective f) : False := by
  classical
  let A (i : ℕ) : Matrix (Fin n) (Fin n) K := f (x i)
  let B (i : ℕ) : Matrix (Fin n) (Fin n) K := f (y i)
  have cross (i j : ℕ) (h : i ≠ j) : A i * B j = B j * A i := by
    have hc := congrArg f (commute_cross i j h)
    exact congrArg (fun g : GL (Fin n) K => (g : Matrix (Fin n) (Fin n) K))
      (by simpa only [map_mul] using hc)
  have diagonal (i : ℕ) : A i * B i - B i * A i ≠ 0 := by
    intro h
    apply not_commute i
    apply hf
    apply Units.ext
    simpa only [map_mul, Units.val_mul, sub_eq_zero, A, B] using h
  have independent : LinearIndependent K A := by
    apply linearIndependent_iff'.mpr
    intro s c h j hj
    have hc := congrArg (fun M : Matrix (Fin n) (Fin n) K => M * B j - B j * M) h
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, zero_mul, mul_zero, sub_self] at hc
    have hs : (∑ i ∈ s, c i • (A i * B j - B j * A i)) =
        c j • (A j * B j - B j * A j) := by
      apply Finset.sum_eq_single j
      · intro i hi hij
        simp only [cross i j hij, sub_self, smul_zero]
      · exact fun h => False.elim (h hj)
    rw [hs] at hc
    exact (smul_eq_zero.mp hc).resolve_right (diagonal j)
  exact Module.Finite.not_linearIndependent_of_infinite A independent

private lemma vec_pow (g : PairGroup) (n : ℕ) : (g ^ n).vec = n • g.vec := by
  induction n with
  | zero => simp only [pow_zero, zero_nsmul]; rfl
  | succ n ih =>
    change (g ^ n).vec + g.vec = (n + 1) • g.vec
    rw [ih, add_nsmul, one_nsmul]

private lemma ev_pow (g : PairGroup) (n : ℕ) : ev (g ^ n).vec = n • ev g.vec := by
  rw [vec_pow, map_nsmul]

private lemma ev_inv (g : PairGroup) : ev g⁻¹.vec = -ev g.vec := by
  change ev (-g.vec) = -ev g.vec
  exact map_neg ev g.vec

private lemma center_pow (g : PairGroup) (h : g.vec = 0) (n : ℕ) :
    (g ^ n).center = n • g.center := by
  induction n with
  | zero => simp only [pow_zero, zero_nsmul]; rfl
  | succ n ih =>
    change (g ^ n).center + g.center + pairing (g ^ n).vec g.vec = (n + 1) • g.center
    rw [ih, h, pairing_zero_right, add_zero, add_nsmul, one_nsmul]

private def central : Subgroup PairGroup where
  carrier := {g | g.vec = 0}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change g.vec + h.vec = 0
    rw [hg, hh, zero_add]
  inv_mem' := by
    intro g h
    change -g.vec = 0
    rw [h, neg_zero]

private lemma convex_with_nonzero_vec (H : Subgroup PairGroup)
    (hc : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ g : PairGroup, h₁ < g → g < h₂ → g ∈ H)
    (a : PairGroup) (ha : a ∈ H) (hpos : 0 < ev a.vec) : H = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨n, hn⟩ := exists_lt_nsmul hpos (|ev g.vec|)
  apply hc (a ^ n)⁻¹ (H.inv_mem (H.pow_mem ha n)) (a ^ n) (H.pow_mem ha n) g
  · apply (lt_iff _ _).mpr
    left
    rw [ev_inv, ev_pow]
    linarith [neg_abs_le (ev g.vec)]
  · apply (lt_iff _ _).mpr
    left
    rw [ev_pow]
    exact lt_of_le_of_lt (le_abs_self _) hn

private lemma convex_with_nonzero_center (H : Subgroup PairGroup)
    (hc : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ g : PairGroup, h₁ < g → g < h₂ → g ∈ H)
    (hvec : ∀ g ∈ H, g.vec = 0) (a : PairGroup) (ha : a ∈ H)
    (hpos : 0 < a.center) : H = central := by
  apply le_antisymm
  · exact hvec
  · intro g hg
    change g.vec = 0 at hg
    have az := hvec a ha
    obtain ⟨n, hn⟩ := exists_lt_nsmul hpos (|g.center|)
    apply hc (a ^ n)⁻¹ (H.inv_mem (H.pow_mem ha n)) (a ^ n) (H.pow_mem ha n) g
    · apply (lt_iff _ _).mpr
      right
      refine ⟨by change -(a ^ n).vec = g.vec; rw [vec_pow, az, nsmul_zero, neg_zero, hg], ?_⟩
      change -(a ^ n).center + pairing (a ^ n).vec (a ^ n).vec < g.center
      rw [vec_pow, az, nsmul_zero, center_pow a az]
      simp only [pairing, Polynomial.sum_zero_index, add_zero]
      linarith [neg_abs_le g.center]
    · apply (lt_iff _ _).mpr
      right
      refine ⟨by rw [vec_pow, az, nsmul_zero, hg], ?_⟩
      rw [center_pow a az]
      exact lt_of_le_of_lt (le_abs_self _) hn

private lemma convex_cases (H : Subgroup PairGroup)
    (hc : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ g : PairGroup, h₁ < g → g < h₂ → g ∈ H) :
    H = ⊥ ∨ H = central ∨ H = ⊤ := by
  classical
  by_cases hv : ∃ a ∈ H, a.vec ≠ 0
  · obtain ⟨a, ha, hne⟩ := hv
    have he : ev a.vec ≠ 0 := by
      intro h
      apply hne
      apply ev_injective
      simpa only [map_zero] using h
    right
    right
    rcases lt_or_gt_of_ne he with hn | hp
    · apply convex_with_nonzero_vec H hc a⁻¹ (H.inv_mem ha)
      rw [ev_inv]
      linarith
    · exact convex_with_nonzero_vec H hc a ha hp
  · have hz : ∀ a ∈ H, a.vec = 0 := by
      intro a ha
      by_contra h
      exact hv ⟨a, ha, h⟩
    by_cases ht : ∃ a ∈ H, a ≠ 1
    · obtain ⟨a, ha, hne⟩ := ht
      have hn : a.center ≠ 0 := by
        intro h
        apply hne
        exact PairGroup.ext (hz a ha) h
      right
      left
      rcases lt_or_gt_of_ne hn with hn | hp
      · apply convex_with_nonzero_center H hc hz a⁻¹ (H.inv_mem ha)
        change 0 < -a.center + pairing a.vec a.vec
        rw [hz a ha]
        simp only [pairing, Polynomial.sum_zero_index, add_zero]
        linarith
      · exact convex_with_nonzero_center H hc hz a ha hp
    · left
      apply le_antisymm
      · intro a ha
        change a = 1
        by_contra h
        exact ht ⟨a, ha, h⟩
      · exact bot_le

private lemma finite_convex :
    {H : Subgroup PairGroup | ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ g : PairGroup,
      h₁ < g → g < h₂ → g ∈ H}.Finite := by
  apply Set.Finite.subset (show ({⊥, central, ⊤} : Set (Subgroup PairGroup)).Finite by simp)
  intro H hH
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using convex_cases H hH

/--
Resolved false: the Kourovka Archive answers 2.31 "No, not every", with a group of V. A. Churkin
(1969) that is orderable with finitely many convex subgroups but not residually finite, hence not
linear over a field. The statement only negates the universal claim. Source: E. I. Khukhro and
V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.31 (V. M. Kopytov); resolution:
V. A. Churkin (1969), Kourovka Archive, Problem 2.31: No, not every,
https://arxiv.org/abs/1401.0300v49.
-/
public theorem orderableFinitelyManyConvexIsLinear_refuted :
    ¬ orderableFinitelyManyConvexIsLinear := by
  intro h
  obtain ⟨K, inst, n, f, hf⟩ := h PairGroup
    ⟨(· < ·), inferInstance, fun a b c hbc =>
      ⟨mul_lt_left a b c hbc, mul_lt_right a b c hbc⟩, finite_convex⟩
  let := inst
  exact not_linear K n f hf

end

end MathlibExt.GroupTheory.OrderedFinitelyManyConvexLinearKourovka2Problem31Wanted
