/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

/-!
# Empirical covers of finite convex hulls

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §27.3.3, Theorem 27.12, (27.26), p. 534, bounds the covering number using
the smallest enclosing radius. Its covering centers may lie in the ambient space (§27.1,
Definition 27.1, pp. 522–523). This proof uses a supplied enclosing ball and projects the
constructed centers into the convex hull without increasing the radius or cardinality.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
-/

namespace InformationTheory

open Finset Set Metric
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Some vertex lies at or below x for every linear functional: otherwise an open half-space
-- would contain the vertices and hence x, while its boundary passes through x.
private lemma choose_vertex {T : Finset H} {x : H} (hx : x ∈ convexHull ℝ (T : Set H)) (a : H) :
    ∃ v ∈ T, ⟪a, v - x⟫_ℝ ≤ 0 := by
  by_contra! h
  let f := innerₗ H a
  have hsub : (T : Set H) ⊆ {v | f x < f v} := by
    intro v hv
    have hv' := h v hv
    rw [inner_sub_right] at hv'
    simpa only [Set.mem_ofPred_eq, f, innerₗ_apply_apply] using sub_pos.mp hv'
  exact lt_irrefl (f x) (convexHull_min hsub (convex_halfSpace_gt f.isLinear (f x)) hx)

-- Greedy counterpart of the variance calculation for one additional draw.
private lemma error_step {T : Finset H} {x c : H} {r : ℝ} (hx : x ∈ convexHull ℝ (T : Set H))
    (hT : (T : Set H) ⊆ closedBall c r) (u : H) :
    ∃ v ∈ T, ‖u + (v - x)‖ ^ 2 ≤ ‖u‖ ^ 2 + r ^ 2 := by
  obtain ⟨v, hv, hdir⟩ := choose_vertex hx (u - (x - c))
  refine ⟨v, hv, ?_⟩
  have hb : ‖v - c‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hT hv
  have heq : ‖u + (v - x)‖ ^ 2 + ‖x - c‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v - c‖ ^ 2 + 2 * ⟪u - (x - c), v - x⟫_ℝ := by
    simp only [norm_add_sq_real, norm_sub_sq_real, inner_sub_left, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  linarith only [heq, hdir, sq_nonneg ‖x - c‖,
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hb)).2 hb]

private def total {T : Finset H} (c : H) {n : ℕ} (u : Sym T n) : H :=
  c + ((u : Multiset T).map Subtype.val).sum

private lemma exists_good_multiset {T : Finset H} {c x : H} {r : ℝ}
    (hT : (T : Set H) ⊆ closedBall c r) (hx : x ∈ convexHull ℝ (T : Set H)) (n : ℕ) :
    ∃ u : Sym T n, ‖total c u - ((n : ℝ) + 1) • x‖ ^ 2 ≤ (n + 1 : ℝ) * r ^ 2 := by
  induction n with
  | zero =>
    have hb : ‖x - c‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using
        convexHull_min hT (convex_closedBall c r) hx
    refine ⟨Sym.nil, ?_⟩
    simpa [total, norm_sub_rev c x] using
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hb)).2 hb
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv, hstep⟩ := error_step hx hT (total c u - ((n : ℝ) + 1) • x)
    refine ⟨Sym.cons ⟨v, hv⟩ u, ?_⟩
    have ht : total c (Sym.cons ⟨v, hv⟩ u) = total c u + v := by
      simp [total, Sym.coe_cons, add_comm, add_left_comm]
    rw [ht, Nat.cast_succ, add_smul, one_smul]
    rw [show total c u + v - (((n : ℝ) + 1) • x + x) =
        (total c u - ((n : ℝ) + 1) • x) + (v - x) by abel]
    linarith only [hu, hstep]

private lemma project_center {K : Set H} (hK : Convex ℝ K) (hne : K.Nonempty)
    (hcomp : IsCompact K) (z : H) : ∃ a ∈ K, ∀ x ∈ K, dist x a ≤ dist x z := by
  obtain ⟨a, ha, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hK z
  refine ⟨a, ha, fun x hx ↦ ?_⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero hK ha).mp hmin x hx
  have he := norm_sub_sq_real (z - a) (x - a)
  rw [sub_sub_sub_cancel_right] at he
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x z]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [he, h, sq_nonneg ‖z - a‖]

/-- **Maurey's convex-hull cover.** Let a nonempty set of $m$ points in a real inner product
space lie in a closed ball of radius $r$. For $0<ε≤r$, put $s=\lceil r^2/ε^2\rceil$.
There is a finite subset of the convex hull with at most $\binom{m+s-2}{s-1}$ elements such
that every point in the hull is within distance $ε$ of one of them.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §27.3.3, Theorem 27.12, (27.26), p. 534, bounds the covering number using
the smallest enclosing radius. Its covering centers may lie in the ambient space (§27.1,
Definition 27.1, pp. 522–523). This proof uses a supplied enclosing ball and projects the
constructed centers into the convex hull without increasing the radius or cardinality.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exists_empirical_convexHull_cover (T : Finset H) (hT : T.Nonempty) (c : H)
    {r ε : ℝ} (hball : (T : Set H) ⊆ closedBall c r) (hε : 0 < ε) (hεr : ε ≤ r) :
    ∃ N : Finset H, (N : Set H) ⊆ convexHull ℝ (T : Set H) ∧
      N.card ≤ (T.card + ⌈r ^ 2 / ε ^ 2⌉₊ - 2).choose (⌈r ^ 2 / ε ^ 2⌉₊ - 1) ∧
      ∀ x ∈ convexHull ℝ (T : Set H), ∃ z ∈ N, dist x z ≤ ε := by
  classical
  let n := ⌈r ^ 2 / ε ^ 2⌉₊ - 1
  have hr := hε.trans_le hεr
  have hs : 0 < ⌈r ^ 2 / ε ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hn : n + 1 = ⌈r ^ 2 / ε ^ 2⌉₊ := by dsimp [n]; omega
  let w : ℝ := n + 1
  have hw : 0 < w := by dsimp [w]; positivity
  have hratio : r ^ 2 ≤ w * ε ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hε)).mp
    exact (Nat.le_ceil _).trans_eq (by
      simpa only [w, Nat.cast_add, Nat.cast_one] using congrArg (fun j : ℕ ↦ (j : ℝ)) hn.symm)
  let K := convexHull ℝ (T : Set H)
  have hKne : K.Nonempty := hT.to_set.mono (subset_convexHull ℝ _)
  choose proj hmem hdist using project_center (convex_convexHull ℝ (T : Set H)) hKne
    (T.finite_toSet.isCompact_convexHull ℝ)
  let point (u : Sym T n) := w⁻¹ • total c u
  let N := Finset.univ.image fun u : Sym T n ↦ proj (point u)
  refine ⟨N, ?_, ?_, fun x hx ↦ ?_⟩
  · rintro _ hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    exact hmem _
  · calc N.card ≤ Fintype.card (Sym T n) := card_image_le.trans_eq card_univ
         _ = _ := by rw [Sym.card_sym_eq_choose, Fintype.card_coe]; congr 1; omega
  · obtain ⟨u, hu⟩ := exists_good_multiset hball hx n
    refine ⟨proj (point u), mem_image_of_mem _ (mem_univ u), (hdist _ x hx).trans ?_⟩
    have hsq : ‖total c u - w • x‖ ^ 2 ≤ (w * ε) ^ 2 := by
      change ‖total c u - w • x‖ ^ 2 ≤ w * r ^ 2 at hu
      nlinarith only [hu, mul_le_mul_of_nonneg_left hratio hw.le]
    have hb := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hw.le hε.le)).mp hsq
    have he : point u - x = w⁻¹ • (total c u - w • x) := by
      simp [point, smul_sub, smul_smul, hw.ne']
    rw [dist_comm, dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
    exact (inv_mul_le_iff₀ hw).mpr hb

end InformationTheory
