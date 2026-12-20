/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A ping-pong lemma on the finite plane `ZMod p × ZMod p`

This is the combinatorial core of Burger's proof that the pair `(SL₂(ℤ) ⋉ ℤ², ℤ²)` has relative
property (T), transplanted to the finite plane. Write `X ξ, Y ξ ∈ ℤ` for the centered
representatives (`ZMod.valMinAbs`) of the coordinates of `ξ : ZMod p × ZMod p`, and call `ξ`
*near* the origin (`IsNearOrigin`) when `|4 X ξ| < p` and `|4 Y ξ| < p`. Near the origin the
transvections `planeTransvecFst (x, y) = (x + y, y)` and `planeTransvecSnd (x, y) = (x, y + x)`
act on the representatives as the integer matrices `[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]`,
and they play ping-pong with the cones `{X Y > 0}` and `{X Y < 0}`.

`sum_filter_ne_zero_le_of_almost_invariant`: if `b ≥ 0` satisfies
`∑ ξ, |b (T ξ) - b ξ| ≤ δ` for both transvections `T` and gives mass at most `η` to the points
that are not near the origin, then `∑_{ξ ≠ 0} b ξ ≤ 9 η + 10 δ`.

## References

* M. Burger, *Kazhdan constants for SL(3, ℤ)*, J. reine angew. Math. 413 (1991), 36–67
  (not read; unverified).
* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Cambridge University Press
  (2008), Section 4.2 (not read; unverified), where the relative property (T) of
  `(SL₂(ℤ) ⋉ ℤ², ℤ²)` gives a Kazhdan constant for `SLₙ(ℤ)`.
-/

namespace MathlibExt.GroupTheory.PropertyT

open Finset

/-- **Displacement under the inverse bijection.** For a finite set $\alpha$, a bijection
$T : \alpha \to \alpha$ and $b : \alpha \to \mathbb{R}$,

$$\sum_{\xi \in \alpha} \lvert b(T^{-1} \xi) - b(\xi) \rvert
= \sum_{\xi \in \alpha} \lvert b(T \xi) - b(\xi) \rvert.$$

This is a direct corollary of Mathlib's invariance of a finite sum under reindexing by a
bijection, applied with $\xi = T \eta$, together with
$\lvert x - y \rvert = \lvert y - x \rvert$. -/
-- Corollary of Mathlib's `Equiv.sum_comp`.
theorem sum_abs_comp_symm_sub {α : Type*} [Fintype α] (T : α ≃ α) (b : α → ℝ) :
    ∑ ξ, |b (T.symm ξ) - b ξ| = ∑ ξ, |b (T ξ) - b ξ| := by
  rw [← Equiv.sum_comp T]
  simp [abs_sub_comm]

variable {p : ℕ} [NeZero p]

/-- **Points near the origin of the plane over $\mathbb{Z}/p\mathbb{Z}$.** Let $p$ be a positive
integer and, for $a \in \mathbb{Z}/p\mathbb{Z}$, let $\tilde a$ be its centered representative,
the integer congruent to $a$ modulo $p$ with $-p < 2 \tilde a \le p$. A point
$\xi = (x, y) \in (\mathbb{Z}/p\mathbb{Z})^2$ is near the origin if $-p < 4 \tilde x < p$ and
$-p < 4 \tilde y < p$.

Source: defined here. -/
def IsNearOrigin (ξ : ZMod p × ZMod p) : Prop :=
  (-(p : ℤ) < 4 * ξ.1.valMinAbs ∧ 4 * ξ.1.valMinAbs < p) ∧
    (-(p : ℤ) < 4 * ξ.2.valMinAbs ∧ 4 * ξ.2.valMinAbs < p)

instance : DecidablePred (IsNearOrigin (p := p)) := fun _ => by unfold IsNearOrigin; infer_instance

/-- **Transvection of the plane fixing the first axis.** For a positive integer $p$, the bijection
$(x, y) \mapsto (x + y, y)$ of $(\mathbb{Z}/p\mathbb{Z})^2$, with inverse
$(x, y) \mapsto (x - y, y)$.

Source: defined here. -/
def planeTransvecFst : ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun ξ := (ξ.1 + ξ.2, ξ.2)
  invFun ξ := (ξ.1 - ξ.2, ξ.2)
  left_inv ξ := by simp
  right_inv ξ := by simp

/-- **Transvection of the plane fixing the second axis.** For a positive integer $p$, the bijection
$(x, y) \mapsto (x, y + x)$ of $(\mathbb{Z}/p\mathbb{Z})^2$, with inverse
$(x, y) \mapsto (x, y - x)$.

Source: defined here. -/
def planeTransvecSnd : ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun ξ := (ξ.1, ξ.2 + ξ.1)
  invFun ξ := (ξ.1, ξ.2 - ξ.1)
  left_inv ξ := by simp
  right_inv ξ := by simp

private theorem valMinAbs_add_of_small {x y : ZMod p} (hx : -(p : ℤ) < 4 * x.valMinAbs)
    (hx' : 4 * x.valMinAbs < p) (hy : -(p : ℤ) < 4 * y.valMinAbs) (hy' : 4 * y.valMinAbs < p) :
    (x + y).valMinAbs = x.valMinAbs + y.valMinAbs := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨by push_cast; simp, ?_, ?_⟩ <;> omega

private theorem valMinAbs_sub_of_small {x y : ZMod p} (hx : -(p : ℤ) < 4 * x.valMinAbs)
    (hx' : 4 * x.valMinAbs < p) (hy : -(p : ℤ) < 4 * y.valMinAbs) (hy' : 4 * y.valMinAbs < p) :
    (x - y).valMinAbs = x.valMinAbs - y.valMinAbs := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨by push_cast; simp, ?_, ?_⟩ <;> omega

/-- If an equivalence `T` maps `A` into `D`, then
$\sum_{A} b \le \sum_{D} b + \sum_\xi \lvert b(T\xi) - b(\xi) \rvert$ for `b ≥ 0`. -/
private theorem sum_le_of_mapsTo {α : Type*} [Fintype α] (b : α → ℝ) (hb : ∀ ξ, 0 ≤ b ξ) (T : α ≃ α)
    (A D : Finset α) (hAD : ∀ ξ ∈ A, T ξ ∈ D) :
    ∑ ξ ∈ A, b ξ ≤ ∑ ξ ∈ D, b ξ + ∑ ξ, |b (T ξ) - b ξ| := by
  have h1 : ∑ ξ ∈ A, b ξ ≤ ∑ ξ ∈ A, b (T ξ) + ∑ ξ ∈ A, |b (T ξ) - b ξ| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    have := neg_abs_le (b (T ξ) - b ξ)
    linarith
  have h2 : ∑ ξ ∈ A, b (T ξ) ≤ ∑ ξ ∈ D, b ξ := by
    have e : ∑ ξ ∈ A, b (T ξ) = ∑ ξ ∈ A.map T.toEmbedding, b ξ := (sum_map A T.toEmbedding b).symm
    rw [e]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun ξ _ _ => hb ξ
    intro ζ hζ
    obtain ⟨ξ, hξ, rfl⟩ := mem_map.mp hζ
    exact hAD ξ hξ
  have h3 : ∑ ξ ∈ A, |b (T ξ) - b ξ| ≤ ∑ ξ, |b (T ξ) - b ξ| :=
    sum_le_sum_of_subset_of_nonneg (subset_univ A) fun ξ _ _ => abs_nonneg _
  linarith

/-- **Ping-pong lemma on the plane over $\mathbb{Z}/p\mathbb{Z}$.** Let $p$ be a positive integer,
$T_1(x, y) = (x + y, y)$ and $T_2(x, y) = (x, y + x)$ on $P = (\mathbb{Z}/p\mathbb{Z})^2$, and call
$(x, y) \in P$ near the origin if $-p < 4 \tilde x < p$ and $-p < 4 \tilde y < p$, where
$\tilde a$ is the integer congruent to $a$ modulo $p$ with $-p < 2 \tilde a \le p$. Let
$b : P \to \mathbb{R}$ with $b \ge 0$, and $\delta, \eta \in \mathbb{R}$ such that
$\sum_{\xi \in P} \lvert b(T_l \xi) - b(\xi) \rvert \le \delta$ for $l = 1, 2$ and
$\sum b(\xi) \le \eta$ over the $\xi \in P$ not near the origin. Then

$$\sum_{\xi \in P,\ \xi \ne 0} b(\xi) \le 9 \eta + 10 \delta.$$ -/
theorem sum_filter_ne_zero_le_of_almost_invariant (b : ZMod p × ZMod p → ℝ)
    (hb : ∀ ξ, 0 ≤ b ξ) {δ η : ℝ}
    (h₁ : ∑ ξ : ZMod p × ZMod p, |b (planeTransvecFst ξ) - b ξ| ≤ δ)
    (h₂ : ∑ ξ : ZMod p × ZMod p, |b (planeTransvecSnd ξ) - b ξ| ≤ δ)
    (hfar : ∑ ξ ∈ univ.filter (fun ξ => ¬ IsNearOrigin ξ), b ξ ≤ η) :
    ∑ ξ ∈ univ.filter (· ≠ 0), b ξ ≤ 9 * η + 10 * δ := by
  classical
  set X : ZMod p × ZMod p → ℤ := fun ξ => ξ.1.valMinAbs
  set Y : ZMod p × ZMod p → ℤ := fun ξ => ξ.2.valMinAbs
  have h₁' : ∑ ξ, |b (planeTransvecFst.symm ξ) - b ξ| ≤ δ := by
    rw [sum_abs_comp_symm_sub]; exact h₁
  have h₂' : ∑ ξ, |b (planeTransvecSnd.symm ξ) - b ξ| ≤ δ := by
    rw [sum_abs_comp_symm_sub]; exact h₂
  -- the representatives of the images of a near point
  have hT₁ : ∀ ξ, IsNearOrigin ξ → X (planeTransvecFst ξ) = X ξ + Y ξ ∧
      Y (planeTransvecFst ξ) = Y ξ := fun ξ h =>
    ⟨valMinAbs_add_of_small h.1.1 h.1.2 h.2.1 h.2.2, rfl⟩
  have hT₂ : ∀ ξ, IsNearOrigin ξ → X (planeTransvecSnd ξ) = X ξ ∧
      Y (planeTransvecSnd ξ) = Y ξ + X ξ := fun ξ h =>
    ⟨rfl, valMinAbs_add_of_small h.2.1 h.2.2 h.1.1 h.1.2⟩
  have hT₁' : ∀ ξ, IsNearOrigin ξ → X (planeTransvecFst.symm ξ) = X ξ - Y ξ ∧
      Y (planeTransvecFst.symm ξ) = Y ξ := fun ξ h =>
    ⟨valMinAbs_sub_of_small h.1.1 h.1.2 h.2.1 h.2.2, rfl⟩
  have hT₂' : ∀ ξ, IsNearOrigin ξ → X (planeTransvecSnd.symm ξ) = X ξ ∧
      Y (planeTransvecSnd.symm ξ) = Y ξ - X ξ := fun ξ h =>
    ⟨rfl, valMinAbs_sub_of_small h.2.1 h.2.2 h.1.1 h.1.2⟩
  -- the sets
  set F := (univ : Finset (ZMod p × ZMod p)).filter (fun ξ => ¬ IsNearOrigin ξ)
  set C₁ := (univ : Finset (ZMod p × ZMod p)).filter (fun ξ => 0 < X ξ * Y ξ)
  set C₂ := (univ : Finset (ZMod p × ZMod p)).filter (fun ξ => X ξ * Y ξ < 0)
  -- splitting a set into its near and far parts
  have split : ∀ C : Finset (ZMod p × ZMod p),
      ∑ ξ ∈ C, b ξ ≤ ∑ ξ ∈ C.filter IsNearOrigin, b ξ + η := by
    intro C
    rw [← sum_filter_add_sum_filter_not C IsNearOrigin]
    have : ∑ ξ ∈ C.filter (fun ξ => ¬ IsNearOrigin ξ), b ξ ≤ ∑ ξ ∈ F, b ξ :=
      sum_le_sum_of_subset_of_nonneg (fun ξ hξ => by simp_all [F]) fun ξ _ _ => hb ξ
    linarith
  -- two disjoint parts of a cone
  have twoParts : ∀ (C D₁ D₂ : Finset (ZMod p × ZMod p)), D₁ ⊆ C → D₂ ⊆ C → Disjoint D₁ D₂ →
      ∑ ξ ∈ D₁, b ξ + ∑ ξ ∈ D₂, b ξ ≤ ∑ ξ ∈ C, b ξ := by
    intro C D₁ D₂ h1 h2 hd
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg (union_subset h1 h2) fun ξ _ _ => hb ξ
  -- the cone `X Y > 0`
  have hC₁ : ∑ ξ ∈ C₁, b ξ ≤ 2 * η + 2 * δ := by
    set D₁ := (univ : Finset (ZMod p × ZMod p)).filter (fun ξ => 0 < X ξ * Y ξ ∧ Y ξ ^ 2 < X ξ ^ 2)
    set D₂ := (univ : Finset (ZMod p × ZMod p)).filter (fun ξ => 0 < X ξ * Y ξ ∧ X ξ ^ 2 < Y ξ ^ 2)
    have a1 := sum_le_of_mapsTo b hb planeTransvecFst (C₁.filter IsNearOrigin) D₁ (by
      intro ξ hξ
      simp only [C₁, mem_filter, mem_univ, true_and] at hξ
      obtain ⟨e1, e2⟩ := hT₁ ξ hξ.2
      simp only [D₁, mem_filter, mem_univ, true_and, e1, e2]
      constructor <;> nlinarith [hξ.1, sq_nonneg (Y ξ)])
    have a2 := sum_le_of_mapsTo b hb planeTransvecSnd (C₁.filter IsNearOrigin) D₂ (by
      intro ξ hξ
      simp only [C₁, mem_filter, mem_univ, true_and] at hξ
      obtain ⟨e1, e2⟩ := hT₂ ξ hξ.2
      simp only [D₂, mem_filter, mem_univ, true_and, e1, e2]
      constructor <;> nlinarith [hξ.1, sq_nonneg (X ξ)])
    have a3 := twoParts C₁ D₁ D₂ (fun ξ hξ => by simp_all [D₁, C₁])
      (fun ξ hξ => by simp_all [D₂, C₁]) (by
        rw [Finset.disjoint_left]
        intro ξ h1 h2
        simp only [D₁, D₂, mem_filter, mem_univ, true_and] at h1 h2
        linarith [h1.2, h2.2])
    have a4 := split C₁
    linarith
  -- the cone `X Y < 0`
  have hC₂ : ∑ ξ ∈ C₂, b ξ ≤ 2 * η + 2 * δ := by
    set D₁ := (univ : Finset (ZMod p × ZMod p)).filter (fun ξ => X ξ * Y ξ < 0 ∧ Y ξ ^ 2 < X ξ ^ 2)
    set D₂ := (univ : Finset (ZMod p × ZMod p)).filter (fun ξ => X ξ * Y ξ < 0 ∧ X ξ ^ 2 < Y ξ ^ 2)
    have a1 := sum_le_of_mapsTo b hb planeTransvecFst.symm (C₂.filter IsNearOrigin) D₁ (by
      intro ξ hξ
      simp only [C₂, mem_filter, mem_univ, true_and] at hξ
      obtain ⟨e1, e2⟩ := hT₁' ξ hξ.2
      simp only [D₁, mem_filter, mem_univ, true_and, e1, e2]
      constructor <;> nlinarith [hξ.1, sq_nonneg (Y ξ)])
    have a2 := sum_le_of_mapsTo b hb planeTransvecSnd.symm (C₂.filter IsNearOrigin) D₂ (by
      intro ξ hξ
      simp only [C₂, mem_filter, mem_univ, true_and] at hξ
      obtain ⟨e1, e2⟩ := hT₂' ξ hξ.2
      simp only [D₂, mem_filter, mem_univ, true_and, e1, e2]
      constructor <;> nlinarith [hξ.1, sq_nonneg (X ξ)])
    have a3 := twoParts C₂ D₁ D₂ (fun ξ hξ => by simp_all [D₁, C₂])
      (fun ξ hξ => by simp_all [D₂, C₂]) (by
        rw [Finset.disjoint_left]
        intro ξ h1 h2
        simp only [D₁, D₂, mem_filter, mem_univ, true_and] at h1 h2
        linarith [h1.2, h2.2])
    have a4 := split C₂
    linarith
  -- the axes
  set AX := (univ : Finset (ZMod p × ZMod p)).filter (fun ξ => IsNearOrigin ξ ∧ Y ξ = 0 ∧ X ξ ≠ 0)
  set AY := (univ : Finset (ZMod p × ZMod p)).filter (fun ξ => IsNearOrigin ξ ∧ X ξ = 0 ∧ Y ξ ≠ 0)
  have hAX : ∑ ξ ∈ AX, b ξ ≤ 2 * η + 3 * δ := by
    have := sum_le_of_mapsTo b hb planeTransvecSnd AX C₁ (by
      intro ξ hξ
      simp only [AX, mem_filter, mem_univ, true_and] at hξ
      obtain ⟨e1, e2⟩ := hT₂ ξ hξ.1
      simp only [C₁, mem_filter, mem_univ, true_and, e1, e2, hξ.2.1, zero_add]
      exact mul_self_pos.mpr hξ.2.2)
    linarith
  have hAY : ∑ ξ ∈ AY, b ξ ≤ 2 * η + 3 * δ := by
    have := sum_le_of_mapsTo b hb planeTransvecFst AY C₁ (by
      intro ξ hξ
      simp only [AY, mem_filter, mem_univ, true_and] at hξ
      obtain ⟨e1, e2⟩ := hT₁ ξ hξ.1
      simp only [C₁, mem_filter, mem_univ, true_and, e1, e2, hξ.2.1, zero_add]
      exact mul_self_pos.mpr hξ.2.2)
    linarith
  -- covering the nonzero points
  have cover : ∑ ξ ∈ univ.filter (· ≠ 0), b ξ ≤
      ∑ ξ ∈ F, b ξ + ∑ ξ ∈ C₁, b ξ + ∑ ξ ∈ C₂, b ξ + ∑ ξ ∈ AX, b ξ + ∑ ξ ∈ AY, b ξ := by
    simp only [F, C₁, C₂, AX, AY, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    have h0 := hb ξ
    by_cases hξ : ξ = 0
    · simp only [hξ, ne_eq, not_true_eq_false, ↓reduceIte]
      split_ifs <;> linarith [hb 0]
    · simp only [ne_eq, hξ, not_false_eq_true, ↓reduceIte]
      have hXY : X ξ ≠ 0 ∨ Y ξ ≠ 0 := by
        by_contra hc
        obtain ⟨hx0, hy0⟩ := not_or.mp hc
        apply hξ
        have h1 : ξ.1 = 0 := (ZMod.valMinAbs_eq_zero _).mp (not_not.mp hx0)
        have h2 : ξ.2 = 0 := (ZMod.valMinAbs_eq_zero _).mp (not_not.mp hy0)
        exact Prod.ext h1 h2
      by_cases hN : IsNearOrigin ξ
      · rcases lt_trichotomy (X ξ * Y ξ) 0 with h | h | h
        · have : ¬ 0 < X ξ * Y ξ := by linarith
          simp only [hN, not_true_eq_false, ↓reduceIte, h, this]
          split_ifs <;> linarith
        · rcases mul_eq_zero.mp h with hx | hy
          · have hy : Y ξ ≠ 0 := hXY.resolve_left (not_not.mpr hx)
            simp only [hN, not_true_eq_false, ↓reduceIte, hx, hy, not_false_eq_true, and_self,
              true_and]
            split_ifs <;> linarith
          · have hx : X ξ ≠ 0 := hXY.resolve_right (not_not.mpr hy)
            simp only [hN, not_true_eq_false, ↓reduceIte, hx, hy, not_false_eq_true, and_self,
              true_and]
            split_ifs <;> linarith
        · have : ¬ X ξ * Y ξ < 0 := by linarith
          simp only [hN, not_true_eq_false, ↓reduceIte, h, this]
          split_ifs <;> linarith
      · simp only [hN, not_false_eq_true, ↓reduceIte]
        split_ifs <;> linarith
  linarith

end MathlibExt.GroupTheory.PropertyT

end
