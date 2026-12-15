/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PMatrixUnivalence
public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Global univalence of mappings with a P-matrix Jacobian (Gale-Nikaido, Theorems 3 and 4)

If `F : Ω → ℝ^n`, for `Ω` a product of order-connected sets of `ℝ` (in particular a product of
open, possibly unbounded intervals), is differentiable throughout `Ω` with a P-matrix Jacobian
at every point, then `F` is univalent (injective) on `Ω`: this is Gale and Nikaido's global
univalence theorem (Theorem 4, built on their nonlinear generalization of Theorem 1, Theorem 3).

Theorem 3 is proved for a closed box domain by strong induction on the dimension, following the
source's own argument: the set of points `x` in the box with `F x ≤ F a` and `x ≥ a` is closed,
`a` is isolated in it (an elementary differentiability argument), so a minimal point `x̄ ≠ a` in
that set minus `{a}` exists if the set is more than `{a}`; either `x̄` is strictly above `a` in
every coordinate (contradicting minimality via the Jacobian's P-matrix property and a corollary
of Theorem 1 applied there) or some coordinate of `x̄` equals `a`'s (reducing to one dimension
lower by freezing that coordinate, to which the induction hypothesis applies). Theorem 4 (the
full univalence statement) follows from Theorem 3 by a sign-flip reduction, uniformly over every
subset of coordinates to flip, with no case split needed. Theorem 3 and 4, proved for a closed
box, lift to a product of order-connected sets by squeezing any two comparable points into the
closed box between them (Gale-Nikaido's own remark 4.3, p. 86).

Jacobian matrices here are `MetaMathlibExt.jacobianMatrix` (`MathlibExt.Analysis.Calculus.
Jacobian`), not restated.

## Main results

* `eq_of_mulVec_le_of_le_of_Icc`: Theorem 3, for a closed box domain.
* `eq_of_eq_of_mem_Icc`: Theorem 4 (univalence), for a closed box domain.
* `eq_of_eq_of_mem_pi`: Theorem 4, lifted to a product of order-connected sets.

## References

* D. Gale and H. Nikaido, *The Jacobian matrix and global univalence of mappings*,
  Math. Ann. 159 (1965) 81–93, Theorem 2 (p. 83), Theorem 3 (p. 85), Theorem 4 and
  remark 4.3 (p. 86).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace MetaMathlibExt

-- The isolated-point step of Gale-Nikaido's Theorem 3 (p. 85): if `F` is differentiable at `a`
-- with a P-matrix Jacobian there, then for `x` close enough to `a` with `x ≠ a` and `x ≥ a`,
-- `F x` has some coordinate strictly greater than `F a`'s corresponding coordinate.
private theorem exists_pos_of_differentiableAt_jacobianMatrix_isPMatrix {n : ℕ} (hn : 0 < n)
    {F : (Fin n → ℝ) → Fin n → ℝ} {a : Fin n → ℝ}
    (hFa : DifferentiableAt ℝ F a) (hJ : IsPMatrix (jacobianMatrix F a)) :
    ∃ δ > 0, ∀ x : Fin n → ℝ, x ≠ a → ‖x - a‖ < δ → a ≤ x → ∃ i, F a i < F x i := by
  classical
  obtain ⟨lam, hlam_pos, hlam⟩ := hJ.exists_pos_forall_mem_simplex_le_sup_mulVec hn
  have hFa' : HasFDerivAt F (fderiv ℝ F a) a := hFa.hasFDerivAt
  have hlitO := hFa'.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlitO
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hlitO (show (0:ℝ) < lam / 2 by linarith))
  refine ⟨δ, hδ_pos, fun x hxne hxδ hxa => ?_⟩
  have hxa0 : ∀ i, 0 ≤ x i - a i := fun i => sub_nonneg.mpr (hxa i)
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i < x i := by
    by_contra hcon
    push Not at hcon
    exact hxne (funext (fun i => le_antisymm (hcon i) (hxa i)))
  set S : ℝ := ∑ i, (x i - a i) with hS_def
  have hS_pos : 0 < S := by
    have : x i₀ - a i₀ ≤ S := Finset.single_le_sum (fun j _ => hxa0 j) (Finset.mem_univ i₀)
    linarith [sub_pos.mpr hi₀]
  set y : Fin n → ℝ := fun i => (x i - a i) / S with hy_def
  have hy_nonneg : 0 ≤ y := fun i => div_nonneg (hxa0 i) hS_pos.le
  have hy_sum : ∑ i, y i = 1 := by
    have heq : ∑ i, y i = (∑ i, (x i - a i)) * S⁻¹ := by
      simp only [hy_def, div_eq_mul_inv]
      rw [Finset.sum_mul]
    rw [heq, ← hS_def, mul_inv_cancel₀ hS_pos.ne']
  obtain ⟨i, hi⟩ := hlam y hy_nonneg hy_sum
  have hmulvec_y : (jacobianMatrix F a).mulVec y i = (fderiv ℝ F a (x - a)) i / S := by
    have hy_eq : y = (1 / S) • (x - a) := by
      funext j
      simp [hy_def, Pi.smul_apply, Pi.sub_apply, div_eq_inv_mul]
    rw [hy_eq, Matrix.mulVec_smul, jacobianMatrix_mulVec_eq_fderiv F a hFa]
    simp only [Pi.smul_apply, smul_eq_mul, one_div]
    ring
  rw [hmulvec_y] at hi
  have hderiv_bound : lam * S ≤ fderiv ℝ F a (x - a) i := by
    rw [le_div_iff₀ hS_pos] at hi
    linarith
  have hxa_dist : dist x a < δ := by rwa [dist_eq_norm]
  have hrem_bound : ‖F x - F a - fderiv ℝ F a (x - a)‖ ≤ lam / 2 * ‖x - a‖ := hδ hxa_dist
  have hrem_i : |F x i - F a i - fderiv ℝ F a (x - a) i| ≤ lam / 2 * ‖x - a‖ := by
    have := norm_le_pi_norm (F x - F a - fderiv ℝ F a (x - a)) i
    simp only [Pi.sub_apply] at this
    calc |F x i - F a i - fderiv ℝ F a (x - a) i|
        = ‖F x i - F a i - fderiv ℝ F a (x - a) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖F x - F a - fderiv ℝ F a (x - a)‖ := this
      _ ≤ lam / 2 * ‖x - a‖ := hrem_bound
  have hSnorm : ‖x - a‖ ≤ S := by
    apply (pi_norm_le_iff_of_nonneg hS_pos.le).mpr
    intro j
    have hxaj : (x - a) j = x j - a j := rfl
    rw [hxaj, Real.norm_eq_abs, abs_of_nonneg (hxa0 j)]
    exact Finset.single_le_sum (fun k _ => hxa0 k) (Finset.mem_univ j)
  have hxane : x ≠ a := hxne
  have hnorm_pos : 0 < ‖x - a‖ := by
    rw [norm_pos_iff]
    intro hcontra
    exact hxane (by rwa [sub_eq_zero] at hcontra)
  refine ⟨i, ?_⟩
  have habs := abs_le.mp hrem_i
  nlinarith [habs.1, habs.2]

-- A nonempty closed set `X` bounded below by `a` (in the coordinatewise order on `Fin n → ℝ`)
-- has a minimal element: some `x̄ ∈ X` such that no other element of `X` lies below it. Used in
-- Gale-Nikaido's Theorem 3 for the set of non-trivial solutions, which can be unbounded above
-- when the ambient region is: this version minimizes the coordinate sum over the compact slice
-- `X ∩ [a, x₀]` for an arbitrary witness `x₀ ∈ X`, to handle a possibly unbounded `X`.
/-- **A closed set bounded below has a minimal point.** If $X \subseteq \mathbb{R}^n$ is
nonempty and closed and $a \le x$ coordinatewise for every $x \in X$, then some $\bar x \in X$ is
minimal: every $y \in X$ with $y \le \bar x$ equals $\bar x$.

Source: derived here; D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, proof of Theorem 3
(p. 85), use it for a compact set. -/
theorem exists_minimal_of_isClosed_of_forall_le {n : ℕ} {a : Fin n → ℝ} {X : Set (Fin n → ℝ)}
    (hX_closed : IsClosed X) (hX_le : ∀ x ∈ X, a ≤ x) (hX_ne : X.Nonempty) :
    ∃ xbar ∈ X, ∀ y ∈ X, y ≤ xbar → y = xbar := by
  classical
  obtain ⟨x0, hx0⟩ := hX_ne
  set box : Set (Fin n → ℝ) := Set.Icc a x0 with hbox_def
  have hbox_compact : IsCompact box := isCompact_Icc
  set Y : Set (Fin n → ℝ) := X ∩ box with hY_def
  have hY_closed : IsClosed Y := hX_closed.inter isClosed_Icc
  have hY_compact : IsCompact Y := hbox_compact.of_isClosed_subset hY_closed Set.inter_subset_right
  have hY_ne : Y.Nonempty := ⟨x0, hx0, Set.mem_Icc.mpr ⟨hX_le x0 hx0, le_refl x0⟩⟩
  have hsum_cont : Continuous (fun x : Fin n → ℝ => ∑ i, x i) := by
    have heq : (fun x : Fin n → ℝ => ∑ i, x i) =
        (fun v : Fin n → ℝ => ∑ i, v i) ∘ (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := rfl
    have : Continuous (fun v : Fin n → ℝ => ∑ i, v i) :=
      continuous_finsetSum _ (fun i _ => continuous_apply i)
    exact this
  obtain ⟨xbar, hxbar_mem, hxbar_min⟩ := hY_compact.exists_isMinOn hY_ne hsum_cont.continuousOn
  refine ⟨xbar, hxbar_mem.1, ?_⟩
  intro y hy hyle
  have hxbar_box : xbar ∈ box := hxbar_mem.2
  have hy_box : y ∈ box := Set.mem_Icc.mpr ⟨hX_le y hy, hyle.trans (Set.mem_Icc.mp hxbar_box).2⟩
  have hy_Y : y ∈ Y := ⟨hy, hy_box⟩
  have hsum_le : ∑ i, y i ≤ ∑ i, xbar i := Finset.sum_le_sum (fun i _ => hyle i)
  have hsum_ge : ∑ i, xbar i ≤ ∑ i, y i := hxbar_min hy_Y
  have hsum_eq : ∑ i, y i = ∑ i, xbar i := le_antisymm hsum_le hsum_ge
  funext i
  by_contra hne
  have hlt : y i < xbar i := lt_of_le_of_ne (hyle i) hne
  have hstrict : ∑ j, y j < ∑ j, xbar j :=
    Finset.sum_lt_sum (fun j _ => hyle j) ⟨i, Finset.mem_univ i, hlt⟩
  linarith

-- Case 1 of Gale-Nikaido's Theorem 3 minimal-element argument (p. 85): if `x̄` is strictly
-- above `a`, `F` is differentiable at `x̄` with a P-matrix Jacobian there, and `x̄` lies in an
-- open set `Ω`, then there is `x` with `a < x` strictly, `x ≤ x̄`, `x ≠ x̄`, `x ∈ Ω` and
-- `F x ≤ F x̄`, via their vector `u < 0` with `J(x̄) u < 0` from Corollary 2.
private theorem exists_le_lt_of_forall_lt {n : ℕ} (hn : 0 < n) {F : (Fin n → ℝ) → Fin n → ℝ}
    {xbar a : Fin n → ℝ} {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hxbar_mem : xbar ∈ Ω)
    (hxbar_gt : ∀ i, a i < xbar i)
    (hFxbar : DifferentiableAt ℝ F xbar) (hJ : IsPMatrix (jacobianMatrix F xbar)) :
    ∃ x, (∀ i, a i < x i) ∧ x ≤ xbar ∧ x ≠ xbar ∧ x ∈ Ω ∧ F x ≤ F xbar := by
  classical
  obtain ⟨v, hv_pos, hJv_pos⟩ := hJ.exists_pos_mulVec_pos hn
  set u : Fin n → ℝ := -v with hu_def
  have hu_neg : ∀ i, u i < 0 := fun i => by simp only [hu_def, Pi.neg_apply]; linarith [hv_pos i]
  have hu_ne : u ≠ 0 := by
    intro h
    have h0 := congrFun h (⟨0, hn⟩ : Fin n)
    have h1 := hu_neg (⟨0, hn⟩ : Fin n)
    simp_all
  have hJu_neg : ∀ i, (jacobianMatrix F xbar).mulVec u i < 0 := by
    intro i
    have heq : (jacobianMatrix F xbar).mulVec u = -(jacobianMatrix F xbar).mulVec v := by
      rw [hu_def, Matrix.mulVec_neg]
    rw [heq]
    simpa using hJv_pos i
  have hNE : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  set m : ℝ := Finset.univ.inf' hNE (fun i => -(jacobianMatrix F xbar).mulVec u i) with hm_def
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hNE).mpr (fun i _ => by linarith [hJu_neg i])
  have hJu_le : ∀ i, (jacobianMatrix F xbar).mulVec u i ≤ -m := by
    intro i
    have := Finset.inf'_le (fun i => -(jacobianMatrix F xbar).mulVec u i) (Finset.mem_univ i)
    linarith
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  set delta1 : ℝ := Finset.univ.inf' hNE (fun i => (xbar i - a i) / (-u i)) with hdelta1_def
  have hdelta1_pos : 0 < delta1 :=
    (Finset.lt_inf'_iff hNE).mpr
      (fun i _ => div_pos (by linarith [hxbar_gt i]) (by linarith [hu_neg i]))
  obtain ⟨eps2, heps2_pos, heps2⟩ := Metric.isOpen_iff.mp hΩ_open xbar hxbar_mem
  set delta2 : ℝ := eps2 / (2 * ‖u‖) with hdelta2_def
  have hdelta2_pos : 0 < delta2 := div_pos heps2_pos (by positivity)
  have hFxbar' : HasFDerivAt F (fderiv ℝ F xbar) xbar := hFxbar.hasFDerivAt
  have hlitO := hFxbar'.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlitO
  obtain ⟨eps3, heps3_pos, heps3⟩ :=
    Metric.eventually_nhds_iff.mp (hlitO (show (0:ℝ) < m / (4 * ‖u‖) by positivity))
  set delta3 : ℝ := eps3 / (2 * ‖u‖) with hdelta3_def
  have hdelta3_pos : 0 < delta3 := div_pos heps3_pos (by positivity)
  set lam : ℝ := min delta1 (min delta2 delta3) / 2 with hlam_def
  have hlam_pos : 0 < lam := by positivity
  have hlam_le1 : lam < delta1 := by
    have : lam ≤ delta1 / 2 := by
      rw [hlam_def]
      exact div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (le_refl delta1)) (by norm_num)
    linarith
  have hlam_le2 : lam < delta2 := by
    have h1 : min delta1 (min delta2 delta3) ≤ delta2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have : lam ≤ delta2 / 2 := by rw [hlam_def]; linarith [h1]
    linarith
  have hlam_le3 : lam < delta3 := by
    have h1 : min delta1 (min delta2 delta3) ≤ delta3 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have : lam ≤ delta3 / 2 := by rw [hlam_def]; linarith [h1]
    linarith
  set x : Fin n → ℝ := xbar + lam • u with hx_def
  have hxu : x - xbar = lam • u := by rw [hx_def]; ring
  refine ⟨x, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1 : lam < (xbar i - a i) / (-u i) :=
      lt_of_lt_of_le hlam_le1 (Finset.inf'_le _ (Finset.mem_univ i))
    have h2 : lam * (-u i) < xbar i - a i := by
      rw [lt_div_iff₀ (by linarith [hu_neg i])] at h1
      linarith
    show a i < xbar i + lam * u i
    linarith
  · intro i
    show xbar i + lam * u i ≤ xbar i
    nlinarith [hu_neg i]
  · intro hcontra
    have := congrFun hcontra (⟨0, hn⟩ : Fin n)
    simp only [hx_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    nlinarith [hu_neg (⟨0, hn⟩ : Fin n)]
  · apply heps2
    rw [Metric.mem_ball, dist_eq_norm, hxu, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
    calc lam * ‖u‖ < delta2 * ‖u‖ := by nlinarith [hu_norm_pos]
      _ = eps2 / 2 := by rw [hdelta2_def]; field_simp
      _ < eps2 := by linarith
  · have hdist : dist x xbar < eps3 := by
      rw [dist_eq_norm, hxu, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      calc lam * ‖u‖ < delta3 * ‖u‖ := by nlinarith [hu_norm_pos]
        _ = eps3 / 2 := by rw [hdelta3_def]; field_simp
        _ < eps3 := by linarith
    have hrem := heps3 hdist
    rw [hxu, map_smul] at hrem
    have hrem' : ‖F x - F xbar - lam • fderiv ℝ F xbar u‖ ≤ m / (4 * ‖u‖) * (lam * ‖u‖) := by
      have hnormeq : ‖lam • u‖ = lam * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      rwa [hnormeq] at hrem
    intro i
    have hrem_i : |F x i - F xbar i - lam * (fderiv ℝ F xbar u) i| ≤
        m / (4 * ‖u‖) * (lam * ‖u‖) := by
      have hbound := norm_le_pi_norm (F x - F xbar - lam • fderiv ℝ F xbar u) i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hbound
      calc |F x i - F xbar i - lam * (fderiv ℝ F xbar u) i|
          = ‖F x i - F xbar i - lam * (fderiv ℝ F xbar u) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖F x - F xbar - lam • fderiv ℝ F xbar u‖ := hbound
        _ ≤ m / (4 * ‖u‖) * (lam * ‖u‖) := hrem'
    have hJacu : (fderiv ℝ F xbar u) i = (jacobianMatrix F xbar).mulVec u i := by
      rw [jacobianMatrix_mulVec_eq_fderiv F xbar hFxbar]
    rw [hJacu] at hrem_i
    have habs := abs_le.mp hrem_i
    show F x i ≤ F xbar i
    have heq2 : m / (4 * ‖u‖) * (lam * ‖u‖) = m * lam / 4 := by field_simp
    rw [heq2] at habs
    nlinarith [habs.2, hJu_le i]

-- The linear map `z ↦ k.insertNth 0 z`, inserting a zero at position `k` and `z` elsewhere.
private def insertNthZeroLinear {n' : ℕ} (k : Fin (n' + 1)) :
    (Fin n' → ℝ) →ₗ[ℝ] Fin (n' + 1) → ℝ where
  toFun z := k.insertNth 0 z
  map_add' z w := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove k i with heq | ⟨i', hi'⟩
    · subst heq; simp [Fin.insertNth_apply_same]
    · subst hi'; simp [Fin.insertNth_apply_succAbove]
  map_smul' c z := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove k i with heq | ⟨i', hi'⟩
    · subst heq; simp [Fin.insertNth_apply_same]
    · subst hi'; simp [Fin.insertNth_apply_succAbove]

-- Case 2 setup of Gale-Nikaido's Theorem 3 (p. 85-86): "By a simple identical renumbering...
-- we may assume the first component `ξ₁` of `x̄` equals `α₁`... define a new mapping
-- `F̂ : Ω̂ → Rⁿ⁻¹`... the Jacobian matrix of this new mapping is again a P-matrix." Freezing one
-- coordinate `k` of a differentiable map `F` at the corresponding coordinate of `a` gives a
-- differentiable map one dimension down, whose Jacobian at the restricted point is the
-- principal submatrix of `F`'s own Jacobian on the remaining coordinates.
private theorem differentiableAt_and_jacobianMatrix_insertNth {n' : ℕ} (k : Fin (n' + 1))
    {F : (Fin (n' + 1) → ℝ) → Fin (n' + 1) → ℝ} {a : Fin (n' + 1) → ℝ}
    (hFa : DifferentiableAt ℝ F a) :
    DifferentiableAt ℝ (fun z : Fin n' → ℝ => (fun i => F (k.insertNth (a k) z) (k.succAbove i)))
        (fun i => a (k.succAbove i)) ∧
    jacobianMatrix (fun z : Fin n' → ℝ => (fun i => F (k.insertNth (a k) z) (k.succAbove i)))
        (fun i => a (k.succAbove i)) =
      (jacobianMatrix F a).submatrix k.succAbove k.succAbove := by
  classical
  set L : (Fin n' → ℝ) →ₗ[ℝ] Fin (n' + 1) → ℝ := insertNthZeroLinear k with hL_def
  set LC : (Fin n' → ℝ) →L[ℝ] Fin (n' + 1) → ℝ := L.toContinuousLinearMap with hLC_def
  set c : Fin (n' + 1) → ℝ := k.insertNth (a k) (0 : Fin n' → ℝ) with hc_def
  set lift : (Fin n' → ℝ) → Fin (n' + 1) → ℝ := fun z => LC z + c with hlift_def
  set a' : Fin n' → ℝ := fun i => a (k.succAbove i) with ha'_def
  have hlift_eq : ∀ z, lift z = k.insertNth (a k) z := by
    intro z
    funext i
    rcases Fin.eq_self_or_eq_succAbove k i with heq | ⟨i', hi'⟩
    · subst heq
      simp [hlift_def, hLC_def, hL_def, insertNthZeroLinear, Fin.insertNth_apply_same, hc_def]
    · subst hi'
      simp [hlift_def, hLC_def, hL_def, insertNthZeroLinear, Fin.insertNth_apply_succAbove, hc_def]
  have hlift_a' : lift a' = a := by
    rw [hlift_eq]
    exact Fin.insertNth_self_removeNth k a
  set R : (Fin (n' + 1) → ℝ) →L[ℝ] (Fin n' → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w i => w (k.succAbove i)
        map_add' := fun w w' => rfl
        map_smul' := fun c w => rfl } with hR_def
  have hF' : (fun z : Fin n' → ℝ => (fun i => F (k.insertNth (a k) z) (k.succAbove i))) =
      R ∘ F ∘ lift := by
    funext z i
    simp [hR_def, hlift_eq]
  rw [hF']
  have hLC_hasFDerivAt : ∀ z₀, HasFDerivAt lift LC z₀ := by
    intro z₀
    have h1 : HasFDerivAt (fun z => LC z) LC z₀ := LC.hasFDerivAt
    have h2 : HasFDerivAt (fun _ : Fin n' → ℝ => c) (0 : (Fin n' → ℝ) →L[ℝ] Fin (n'+1) → ℝ) z₀ :=
      hasFDerivAt_const c z₀
    have h3 := h1.add h2
    have heq1 : (fun z => LC z) + (fun _ : Fin n' → ℝ => c) = lift := by
      funext z; simp [hlift_def]
    have heq2 : LC + (0 : (Fin n' → ℝ) →L[ℝ] Fin (n'+1) → ℝ) = LC := add_zero LC
    rwa [heq1, heq2] at h3
  have hFlift_a' : HasFDerivAt F (fderiv ℝ F a) (lift a') := by
    rw [hlift_a']; exact hFa.hasFDerivAt
  have hcomp1 : HasFDerivAt (F ∘ lift) ((fderiv ℝ F a).comp LC) a' :=
    HasFDerivAt.comp a' hFlift_a' (hLC_hasFDerivAt a')
  have hcomp2 : HasFDerivAt (R ∘ F ∘ lift) (R.comp ((fderiv ℝ F a).comp LC)) a' :=
    HasFDerivAt.comp a' R.hasFDerivAt hcomp1
  refine ⟨hcomp2.differentiableAt, ?_⟩
  have hderiv_eq : fderiv ℝ (R ∘ F ∘ lift) a' = R.comp ((fderiv ℝ F a).comp LC) :=
    hcomp2.fderiv
  funext i j
  rw [jacobianMatrix_apply_of_differentiableAt _ a' hcomp2.differentiableAt, hderiv_eq,
    Matrix.submatrix_apply, jacobianMatrix_apply_of_differentiableAt F a hFa]
  have hLCsingle : LC (Pi.single j (1:ℝ)) = (Pi.single (k.succAbove j) (1:ℝ) : Fin (n'+1) → ℝ) := by
    show L (Pi.single j (1:ℝ)) = (Pi.single (k.succAbove j) (1:ℝ) : Fin (n'+1) → ℝ)
    show k.insertNth (0:ℝ) (Pi.single j (1:ℝ)) = (Pi.single (k.succAbove j) (1:ℝ) : Fin (n'+1) → ℝ)
    funext i'
    rcases Fin.eq_self_or_eq_succAbove k i' with heq | ⟨i'', hi''⟩
    · subst heq
      rw [Fin.insertNth_apply_same]
      simp
    · subst hi''
      rw [Fin.insertNth_apply_succAbove]
      by_cases h : i'' = j
      · subst h; simp
      · simp [h, Fin.succAbove_right_injective.ne_iff]
  simp [ContinuousLinearMap.comp_apply, hLCsingle, hR_def]

/-- **Gale–Nikaido inequality theorem on a box.** Let $p, q \in \mathbb{R}^n$ and let
$F : \mathbb{R}^n \to \mathbb{R}^n$ be differentiable, with a P-matrix Jacobian, at every point
of the box $[p, q] = \{y : p \le y \le q\}$. If $a, x \in [p, q]$, $a \le x$ and
$F(x) \le F(a)$ coordinatewise, then $x = a$.

Source: D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, Theorem 3 (§4.1, p. 85). -/
theorem eq_of_mulVec_le_of_le_of_Icc :
    ∀ (n : ℕ) (p q : Fin n → ℝ) (F : (Fin n → ℝ) → Fin n → ℝ),
    (∀ y ∈ Set.Icc p q, DifferentiableAt ℝ F y) →
    (∀ y ∈ Set.Icc p q, IsPMatrix (jacobianMatrix F y)) →
    ∀ a x : Fin n → ℝ, a ∈ Set.Icc p q → x ∈ Set.Icc p q → a ≤ x → F x ≤ F a → x = a := by
  intro n
  induction n with
  | zero =>
    intro p q F hF hJ a x ha hx hax hFx
    funext i
    exact i.elim0
  | succ n' ih =>
    intro p q F hF hJ a x ha hx hax hFx
    classical
    by_contra hxa
    set X : Set (Fin n'.succ → ℝ) := {y | y ∈ Set.Icc p q ∧ F y ≤ F a ∧ a ≤ y} with hX_def
    have hX_closed : IsClosed X := by
      have hcont : ContinuousOn F (Set.Icc p q) :=
        fun y hy => (hF y hy).continuousAt.continuousWithinAt
      have h1 : IsClosed (Set.Icc p q ∩ F ⁻¹' Set.Iic (F a)) :=
        hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have h2 : X = (Set.Icc p q ∩ F ⁻¹' Set.Iic (F a)) ∩ Set.Ici a := by
        ext y
        simp only [hX_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
          Set.mem_Ici]
        tauto
      rw [h2]
      exact h1.inter isClosed_Ici
    have ha_mem_X : a ∈ X := ⟨ha, le_refl _, le_refl _⟩
    have hx_mem_X : x ∈ X := ⟨hx, hFx, hax⟩
    obtain ⟨δ, hδ_pos, hisolated⟩ :=
      exists_pos_of_differentiableAt_jacobianMatrix_isPMatrix n'.succ_pos (hF a ha) (hJ a ha)
    have ha_isolated : X ∩ Metric.ball a δ = {a} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hyX, hyball⟩
        by_contra hyne
        obtain ⟨_, hFy, hay⟩ := hyX
        obtain ⟨i, hi⟩ := hisolated y hyne hyball hay
        exact absurd (hFy i) (not_le.mpr hi)
      · rintro rfl
        exact ⟨ha_mem_X, Metric.mem_ball_self hδ_pos⟩
    have hXhat_closed : IsClosed (X \ {a}) := by
      have heq : X \ {a} = X ∩ (Metric.ball a δ)ᶜ := by
        ext y
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff]
        constructor
        · rintro ⟨hyX, hyne⟩
          refine ⟨hyX, fun hyball => hyne ?_⟩
          have hymem : y ∈ X ∩ Metric.ball a δ := ⟨hyX, hyball⟩
          rw [ha_isolated] at hymem
          exact hymem
        · rintro ⟨hyX, hynball⟩
          exact ⟨hyX, fun hya => hynball (hya ▸ Metric.mem_ball_self hδ_pos)⟩
      rw [heq]
      exact hX_closed.inter Metric.isOpen_ball.isClosed_compl
    have hXhat_le : ∀ y ∈ X \ {a}, a ≤ y := fun y hy => hy.1.2.2
    have hXhat_ne : (X \ {a}).Nonempty := ⟨x, hx_mem_X, hxa⟩
    obtain ⟨xbar, hxbar_mem, hxbar_min⟩ :=
      exists_minimal_of_isClosed_of_forall_le hXhat_closed hXhat_le hXhat_ne
    obtain ⟨hxbar_X, hxbar_ne⟩ := hxbar_mem
    obtain ⟨hxbar_Icc, hxbar_Fle, hxbar_age⟩ := hxbar_X
    by_cases hcase : ∀ i, a i < xbar i
    · obtain ⟨y, hy_agt, hy_lexbar, hy_nexbar, -, hy_Fle⟩ :=
        exists_le_lt_of_forall_lt n'.succ_pos (F := F) (xbar := xbar) (a := a) (Ω := Set.univ)
          isOpen_univ (Set.mem_univ xbar) hcase (hF xbar hxbar_Icc) (hJ xbar hxbar_Icc)
      have hy_age : a ≤ y := fun i => (hy_agt i).le
      have hy_ne_a : y ≠ a := by
        intro h
        subst h
        exact absurd (le_refl y) (fun hle => (hy_agt (⟨0, n'.succ_pos⟩ : Fin n'.succ)).ne'
          (le_antisymm (hle (⟨0, n'.succ_pos⟩ : Fin n'.succ)) (hy_agt _).le))
      have hy_Icc : y ∈ Set.Icc p q :=
        ⟨le_trans ha.1 hy_age, le_trans hy_lexbar hxbar_Icc.2⟩
      have hy_Fa : F y ≤ F a := le_trans hy_Fle hxbar_Fle
      have hy_X : y ∈ X := ⟨hy_Icc, hy_Fa, hy_age⟩
      have hy_Xhat : y ∈ X \ {a} := ⟨hy_X, hy_ne_a⟩
      have := hxbar_min y hy_Xhat hy_lexbar
      exact hy_nexbar this
    · push Not at hcase
      obtain ⟨k, hk⟩ := hcase
      have hk_eq : a k = xbar k := le_antisymm (hxbar_age k) hk
      set a' : Fin n' → ℝ := fun i => a (k.succAbove i) with ha'_def
      set xbar' : Fin n' → ℝ := fun i => xbar (k.succAbove i) with hxbar'_def
      set p' : Fin n' → ℝ := fun i => p (k.succAbove i) with hp'_def
      set q' : Fin n' → ℝ := fun i => q (k.succAbove i) with hq'_def
      set F' : (Fin n' → ℝ) → Fin n' → ℝ :=
        fun z i => F (k.insertNth (a k) z) (k.succAbove i) with hF'_def
      have hlift_mem : ∀ z ∈ Set.Icc p' q', k.insertNth (a k) z ∈ Set.Icc p q := by
        intro z hz
        constructor <;> intro i <;>
          rcases Fin.eq_self_or_eq_succAbove k i with heq | ⟨i', hi'⟩
        · rw [heq, Fin.insertNth_apply_same]; exact ha.1 k
        · rw [hi', Fin.insertNth_apply_succAbove]; exact hz.1 i'
        · rw [heq, Fin.insertNth_apply_same]; exact ha.2 k
        · rw [hi', Fin.insertNth_apply_succAbove]; exact hz.2 i'
      have hF'_diff : ∀ z ∈ Set.Icc p' q', DifferentiableAt ℝ F' z := by
        intro z hz
        have hraw := (differentiableAt_and_jacobianMatrix_insertNth k
          (hF (k.insertNth (a k) z) (hlift_mem z hz))).1
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hraw
        exact hraw
      have hF'_J : ∀ z ∈ Set.Icc p' q', IsPMatrix (jacobianMatrix F' z) := by
        intro z hz
        have hJz := hJ (k.insertNth (a k) z) (hlift_mem z hz)
        have heq2 := (differentiableAt_and_jacobianMatrix_insertNth k
          (hF (k.insertNth (a k) z) (hlift_mem z hz))).2
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at heq2
        rw [hF'_def]
        exact heq2 ▸ hJz.submatrix k.succAbove Fin.succAbove_right_injective
      have ha'_mem : a' ∈ Set.Icc p' q' :=
        ⟨fun i => ha.1 (k.succAbove i), fun i => ha.2 (k.succAbove i)⟩
      have hxbar'_mem : xbar' ∈ Set.Icc p' q' :=
        ⟨fun i => hxbar_Icc.1 (k.succAbove i), fun i => hxbar_Icc.2 (k.succAbove i)⟩
      have ha'_lexbar' : a' ≤ xbar' := fun i => hxbar_age (k.succAbove i)
      have hF'xbar'_le : F' xbar' ≤ F' a' := by
        intro i
        show F (k.insertNth (a k) xbar') (k.succAbove i) ≤ F (k.insertNth (a k) a') (k.succAbove i)
        have heqxbar : k.insertNth (a k) xbar' = xbar := by
          have h1 : k.insertNth (xbar k) (fun i => xbar (k.succAbove i)) = xbar :=
            Fin.insertNth_self_removeNth k xbar
          rw [hk_eq]
          exact h1
        have heqa : k.insertNth (a k) a' = a := Fin.insertNth_self_removeNth k a
        rw [heqxbar, heqa]
        exact hxbar_Fle (k.succAbove i)
      have hxbar'_eq_a' : xbar' = a' :=
        ih p' q' F' hF'_diff hF'_J a' xbar' ha'_mem hxbar'_mem ha'_lexbar' hF'xbar'_le
      have hxbar_eq_a : xbar = a := by
        have h1 : k.insertNth (xbar k) (fun i => xbar (k.succAbove i)) = xbar :=
          Fin.insertNth_self_removeNth k xbar
        have h2 : k.insertNth (a k) (fun i => a (k.succAbove i)) = a :=
          Fin.insertNth_self_removeNth k a
        rw [← h1, ← h2, hk_eq]
        congr 1
      exact hxbar_ne hxbar_eq_a

-- The sign vector for a subset `K`: `1` on `K`, `-1` off it.
private def signVec {n : ℕ} (K : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ K then 1 else -1

-- `signFlip K x`: negate the coordinates of `x` outside `K`, leave those in `K` unchanged.
private def signFlip {n : ℕ} (K : Finset (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => signVec K i * x i

private theorem signVec_sq {n : ℕ} (K : Finset (Fin n)) (i : Fin n) :
    signVec K i * signVec K i = 1 := by
  simp only [signVec]
  split <;> ring

-- `signFlip K` is linear.
private def signFlipLinear {n : ℕ} (K : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ where
  toFun := signFlip K
  map_add' x y := by funext i; simp [signFlip]; ring
  map_smul' c x := by funext i; simp [signFlip]; ring

-- `signFlip K` is its own inverse (an involution).
private theorem signFlip_signFlip {n : ℕ} (K : Finset (Fin n)) (x : Fin n → ℝ) :
    signFlip K (signFlip K x) = x := by
  funext i
  simp only [signFlip]
  rw [← mul_assoc, signVec_sq, one_mul]

-- `signFlip K` maps a closed box `Set.Icc p q` to the box with the bounds for coordinates
-- outside `K` flipped in sign and swapped.
private theorem signFlip_mem_Icc_iff {n : ℕ} (K : Finset (Fin n)) (p q x : Fin n → ℝ) :
    signFlip K x ∈ Set.Icc p q ↔
      x ∈ Set.Icc (fun i => if i ∈ K then p i else -q i)
        (fun i => if i ∈ K then q i else -p i) := by
  simp only [Set.mem_Icc, Pi.le_def, signFlip, signVec]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> intro i <;> have h1i := h1 i <;> have h2i := h2 i <;>
      by_cases hi : i ∈ K <;> simp [hi] at h1i h2i ⊢ <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> intro i <;> have h1i := h1 i <;> have h2i := h2 i <;>
      by_cases hi : i ∈ K <;> simp [hi] at h1i h2i ⊢ <;> linarith

-- The Jacobian of `signFlip K ∘ F ∘ signFlip K` at `x` has entries the original Jacobian's
-- entries, scaled by the sign vector in both the row and the column: "changing row and column
-- signs", matching D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, Theorem 2 (p. 83).
private theorem jacobianMatrix_signFlip_comp_comp {n : ℕ} (K : Finset (Fin n))
    {F : (Fin n → ℝ) → Fin n → ℝ}
    {x : Fin n → ℝ} (hFx : DifferentiableAt ℝ F (signFlip K x)) (i j : Fin n) :
    jacobianMatrix (signFlip K ∘ F ∘ signFlip K) x i j =
      signVec K i * signVec K j * jacobianMatrix F (signFlip K x) i j := by
  have hSCL : HasFDerivAt (signFlip K) (signFlipLinear K).toContinuousLinearMap x :=
    (signFlipLinear K).toContinuousLinearMap.hasFDerivAt
  have hFcomp : HasFDerivAt F (fderiv ℝ F (signFlip K x)) (signFlip K x) := hFx.hasFDerivAt
  have hcomp1 : HasFDerivAt (F ∘ signFlip K)
      ((fderiv ℝ F (signFlip K x)).comp (signFlipLinear K).toContinuousLinearMap) x :=
    HasFDerivAt.comp x hFcomp hSCL
  have hcomp2 : HasFDerivAt (signFlip K ∘ F ∘ signFlip K)
      ((signFlipLinear K).toContinuousLinearMap.comp
        ((fderiv ℝ F (signFlip K x)).comp (signFlipLinear K).toContinuousLinearMap)) x :=
    HasFDerivAt.comp x (signFlipLinear K).toContinuousLinearMap.hasFDerivAt hcomp1
  have hderiv_eq := hcomp2.fderiv
  rw [jacobianMatrix_apply_of_differentiableAt _ x hcomp2.differentiableAt, hderiv_eq,
    jacobianMatrix_apply_of_differentiableAt F (signFlip K x) hFx]
  simp only [ContinuousLinearMap.comp_apply]
  have hSej : (signFlipLinear K).toContinuousLinearMap (Pi.single j (1:ℝ)) =
      signVec K j • (Pi.single j (1:ℝ) : Fin n → ℝ) := by
    funext i'
    show signFlip K (Pi.single j 1) i' = signVec K j * (Pi.single j (1:ℝ) : Fin n → ℝ) i'
    by_cases h : i' = j
    · subst h; simp [signFlip]
    · simp [signFlip, h]
  rw [hSej, map_smul]
  show signFlip K (signVec K j • fderiv ℝ F (signFlip K x) (Pi.single j 1)) i =
      signVec K i * signVec K j * fderiv ℝ F (signFlip K x) (Pi.single j 1) i
  simp only [signFlip, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Changing the signs of matching rows and columns keeps a P-matrix.** If $A$ is a real
$n \times n$ P-matrix and $s_i = 1$ for $i \in K$, $s_i = -1$ otherwise, then $(s_i s_j A_{ij})$
is a P-matrix.

Source: D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, proof of Theorem 2 (p. 83). -/
theorem IsPMatrix.signFlip_conj {n : ℕ} (K : Finset (Fin n)) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPMatrix A) :
    IsPMatrix (Matrix.of (fun i j =>
      (if i ∈ K then (1:ℝ) else -1) * (if j ∈ K then (1:ℝ) else -1) * A i j)) := by
  show IsPMatrix (Matrix.of (fun i j => signVec K i * signVec K j * A i j))
  intro ι' _ _ f hf
  have heq : (Matrix.of (fun i j => signVec K i * signVec K j * A i j)).submatrix f f =
      Matrix.diagonal (signVec K ∘ f) * A.submatrix f f * Matrix.diagonal (signVec K ∘ f) := by
    ext i' j'
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Function.comp_apply]
    ring
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hsq : (∏ i, (signVec K ∘ f) i) * (∏ i, (signVec K ∘ f) i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    have : ∀ i ∈ (Finset.univ : Finset ι'), (signVec K ∘ f) i * (signVec K ∘ f) i = 1 := by
      intro i _
      simp only [Function.comp_apply, signVec]
      split <;> ring
    rw [Finset.prod_congr rfl this]
    simp
  calc (∏ i, (signVec K ∘ f) i) * (A.submatrix f f).det * (∏ i, (signVec K ∘ f) i)
      = ((∏ i, (signVec K ∘ f) i) * (∏ i, (signVec K ∘ f) i)) * (A.submatrix f f).det := by ring
    _ = 1 * (A.submatrix f f).det := by rw [hsq]
    _ = (A.submatrix f f).det := by ring
    _ > 0 := hA ι' f hf

/-- **Gale–Nikaido univalence theorem on a box.** Let $p, q \in \mathbb{R}^n$ and let
$F : \mathbb{R}^n \to \mathbb{R}^n$ be differentiable, with a P-matrix Jacobian, at every point
of the box $[p, q]$. If $a, b \in [p, q]$ and $F(a) = F(b)$, then $a = b$.

Source: D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, Theorem 4 (§4.2, p. 86). -/
theorem eq_of_eq_of_mem_Icc {n : ℕ} (p q : Fin n → ℝ) (F : (Fin n → ℝ) → Fin n → ℝ)
    (hF : ∀ y ∈ Set.Icc p q, DifferentiableAt ℝ F y)
    (hJ : ∀ y ∈ Set.Icc p q, IsPMatrix (jacobianMatrix F y))
    (a b : Fin n → ℝ) (ha : a ∈ Set.Icc p q) (hb : b ∈ Set.Icc p q) (hFab : F a = F b) :
    a = b := by
  classical
  set K : Finset (Fin n) := Finset.univ.filter (fun i => a i ≤ b i) with hK_def
  set p' : Fin n → ℝ := fun i => if i ∈ K then p i else -q i with hp'_def
  set q' : Fin n → ℝ := fun i => if i ∈ K then q i else -p i with hq'_def
  set astar : Fin n → ℝ := signFlip K a with hastar_def
  set bstar : Fin n → ℝ := signFlip K b with hbstar_def
  set H : (Fin n → ℝ) → Fin n → ℝ := signFlip K ∘ F ∘ signFlip K with hH_def
  have hastar_mem : astar ∈ Set.Icc p' q' := by
    have h := (signFlip_mem_Icc_iff K p q (signFlip K a)).mp
    rw [signFlip_signFlip] at h
    exact h ha
  have hbstar_mem : bstar ∈ Set.Icc p' q' := by
    have h := (signFlip_mem_Icc_iff K p q (signFlip K b)).mp
    rw [signFlip_signFlip] at h
    exact h hb
  have hastar_le_bstar : astar ≤ bstar := by
    intro i
    show signVec K i * a i ≤ signVec K i * b i
    simp only [signVec]
    by_cases hi : i ∈ K
    · have : a i ≤ b i := (Finset.mem_filter.mp hi).2
      simpa [hi]
    · have hge : b i ≤ a i := by
        have hnle : ¬ a i ≤ b i := by
          intro hle
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
        linarith [not_le.mp hnle]
      simpa [hi] using hge
  have hyflip_mem : ∀ y ∈ Set.Icc p' q', signFlip K y ∈ Set.Icc p q := fun y hy =>
    (signFlip_mem_Icc_iff K p q y).mpr hy
  have hH_diff : ∀ y ∈ Set.Icc p' q', DifferentiableAt ℝ H y := by
    intro y hy
    have h1 : DifferentiableAt ℝ F (signFlip K y) := hF (signFlip K y) (hyflip_mem y hy)
    have h2 : DifferentiableAt ℝ (signFlip K) y :=
      (signFlipLinear K).toContinuousLinearMap.differentiableAt
    have h3 : DifferentiableAt ℝ (F ∘ signFlip K) y := h1.comp y h2
    exact (signFlipLinear K).toContinuousLinearMap.differentiableAt.comp y h3
  have hH_J : ∀ y ∈ Set.Icc p' q', IsPMatrix (jacobianMatrix H y) := by
    intro y hy
    have h1 : DifferentiableAt ℝ F (signFlip K y) := hF (signFlip K y) (hyflip_mem y hy)
    have h2 : IsPMatrix (jacobianMatrix F (signFlip K y)) := hJ (signFlip K y) (hyflip_mem y hy)
    have h3 : IsPMatrix (Matrix.of (fun i j =>
        signVec K i * signVec K j * jacobianMatrix F (signFlip K y) i j)) :=
      IsPMatrix.signFlip_conj K h2
    have h4 : jacobianMatrix H y =
        Matrix.of (fun i j => signVec K i * signVec K j * jacobianMatrix F (signFlip K y) i j) := by
      funext i j
      exact jacobianMatrix_signFlip_comp_comp K h1 i j
    rw [h4]
    exact h3
  have hHastar_eq_Hbstar : H bstar ≤ H astar := by
    have heqa : H astar = signFlip K (F a) := by
      change signFlip K (F (signFlip K astar)) = signFlip K (F a)
      rw [hastar_def, signFlip_signFlip]
    have heqb : H bstar = signFlip K (F b) := by
      change signFlip K (F (signFlip K bstar)) = signFlip K (F b)
      rw [hbstar_def, signFlip_signFlip]
    rw [heqa, heqb, hFab]
  have hbstar_eq_astar : bstar = astar :=
    eq_of_mulVec_le_of_le_of_Icc n p' q' H hH_diff hH_J astar bstar hastar_mem hbstar_mem
      hastar_le_bstar hHastar_eq_Hbstar
  have := congrArg (signFlip K) hbstar_eq_astar
  rw [hbstar_def, hastar_def, signFlip_signFlip, signFlip_signFlip] at this
  exact this.symm

/-- **Gale–Nikaido univalence theorem on a product of intervals.** Let
$\Omega = \prod_i \Omega_i \subseteq \mathbb{R}^n$ with each $\Omega_i \subseteq \mathbb{R}$
order-connected (an interval of any kind, possibly unbounded), and let
$F : \mathbb{R}^n \to \mathbb{R}^n$ be differentiable, with a P-matrix Jacobian, at every point
of $\Omega$. If $a, b \in \Omega$ and $F(a) = F(b)$, then $a = b$.

Source: D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, §4.3 (p. 86), for rectangular
regions; derived here for every product of order-connected sets. -/
theorem eq_of_eq_of_mem_pi {n : ℕ} {Ωi : Fin n → Set ℝ} (hconn : ∀ i, (Ωi i).OrdConnected)
    (F : (Fin n → ℝ) → Fin n → ℝ)
    (hF : ∀ x ∈ Set.univ.pi Ωi, DifferentiableAt ℝ F x)
    (hJ : ∀ x ∈ Set.univ.pi Ωi, IsPMatrix (jacobianMatrix F x))
    (a b : Fin n → ℝ) (ha : a ∈ Set.univ.pi Ωi) (hb : b ∈ Set.univ.pi Ωi) (hFab : F a = F b) :
    a = b := by
  set p : Fin n → ℝ := fun i => min (a i) (b i) with hp_def
  set q : Fin n → ℝ := fun i => max (a i) (b i) with hq_def
  have hpq : p ≤ q := fun i => min_le_max
  have hbox_sub : Set.Icc p q ⊆ Set.univ.pi Ωi := by
    intro y hy i _
    have hui : Set.uIcc (a i) (b i) ⊆ Ωi i := (hconn i).uIcc_subset (ha i (Set.mem_univ i))
      (hb i (Set.mem_univ i))
    apply hui
    rw [Set.uIcc, Set.mem_Icc]
    exact ⟨hy.1 i, hy.2 i⟩
  have ha_box : a ∈ Set.Icc p q := ⟨fun i => min_le_left _ _, fun i => le_max_left _ _⟩
  have hb_box : b ∈ Set.Icc p q := ⟨fun i => min_le_right _ _, fun i => le_max_right _ _⟩
  have hF_box : ∀ y ∈ Set.Icc p q, DifferentiableAt ℝ F y :=
    fun y hy => hF y (hbox_sub hy)
  have hJ_box : ∀ y ∈ Set.Icc p q, IsPMatrix (jacobianMatrix F y) :=
    fun y hy => hJ y (hbox_sub hy)
  exact eq_of_eq_of_mem_Icc p q F hF_box hJ_box a b ha_box hb_box hFab

end MetaMathlibExt
