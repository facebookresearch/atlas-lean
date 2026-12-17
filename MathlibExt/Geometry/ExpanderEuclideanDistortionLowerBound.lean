/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Defs
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander

import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Nat.Log

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic Euclidean distortion of spectral expanders

`MathlibExt.Geometry.ExpanderEuclideanDistortionLowerBoundWanted.expansion` and
`MathlibExt.Geometry.ExpanderEuclideanDistortionLowerBoundWanted.contraction` are the suprema of
pairwise distance ratios. The proof combines a coordinatewise Poincaré inequality with a
bounded-degree graph-ball estimate.

## Main results

In `MathlibExt.Geometry.ExpanderEuclideanDistortionLowerBoundWanted`:

* `expanderEuclideanDistortionLowerBound`:
  for fixed degree `d ≥ 3` and spectral parameter `λ ∈ [0, 1)`, every injective map from a connected
  finite spectral expander with at least two vertices to `ℓ₂` has distortion at least `c log n`,
  for a positive constant depending only on `d` and `λ`.

Source: N. Linial, E. London and Y. Rabinovich, *The geometry of graphs and some of its algorithmic
applications*, Combinatorica 15(2) (1995), 215–245, §4, https://doi.org/10.1007/bf01200757.

Source: J. Matoušek, *Lectures on Discrete Geometry*, Springer GTM 212 (2002), Ch. 15, §15.5,
https://doi.org/10.1007/978-1-4613-0039-7.
-/

@[expose] public section

namespace MathlibExt.Geometry.ExpanderEuclideanDistortionLowerBoundWanted

open MathlibExt.Combinatorics.SpectralExpander
open Matrix

noncomputable def expansion {V : Type*} (G : SimpleGraph V)
    (f : V → ↥(lp (fun _ : ℕ => ℝ) 2)) : ℝ :=
  sSup {x : ℝ | ∃ u v : V, u ≠ v ∧ x = ‖f u - f v‖ / (G.dist u v : ℝ)}

noncomputable def contraction {V : Type*} (G : SimpleGraph V)
    (f : V → ↥(lp (fun _ : ℕ => ℝ) 2)) : ℝ :=
  sSup {x : ℝ | ∃ u v : V, u ≠ v ∧ x = (G.dist u v : ℝ) / ‖f u - f v‖}

private lemma ratio_bddAbove {V : Type*} [Finite V] (r : V → V → ℝ) :
    BddAbove {x : ℝ | ∃ u v : V, u ≠ v ∧ x = r u v} := by
  have h : Set.Finite {x : ℝ | ∃ u v : V, u ≠ v ∧ x = r u v} := by
    apply (Set.finite_range (fun p : V × V => r p.1 p.2)).subset
    rintro x ⟨u, v, _, rfl⟩
    exact ⟨(u, v), rfl⟩
  exact h.bddAbove

private lemma expansion_ratio_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (f : V → ↥(lp (fun _ : ℕ => ℝ) 2)) (u v : V) (huv : u ≠ v) :
    ‖f u - f v‖ / (G.dist u v : ℝ) ≤ expansion G f := by
  exact le_csSup (ratio_bddAbove _) ⟨u, v, huv, rfl⟩

private lemma contraction_ratio_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (f : V → ↥(lp (fun _ : ℕ => ℝ) 2)) (u v : V) (huv : u ≠ v) :
    (G.dist u v : ℝ) / ‖f u - f v‖ ≤ contraction G f := by
  exact le_csSup (ratio_bddAbove _) ⟨u, v, huv, rfl⟩

private lemma pairwise_bounds {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) (f : V → ↥(lp (fun _ : ℕ => ℝ) 2))
    (hf : Function.Injective f) (u v : V) :
    ‖f u - f v‖ ≤ expansion G f * (G.dist u v : ℝ) ∧
      (G.dist u v : ℝ) ≤ contraction G f * ‖f u - f v‖ := by
  by_cases huv : u = v
  · subst v
    simp
  have hd : (0 : ℝ) < G.dist u v := by exact_mod_cast hG.pos_dist_of_ne huv
  have hn : 0 < ‖f u - f v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne huv))
  exact ⟨(div_le_iff₀ hd).mp (expansion_ratio_le G f u v huv),
    (div_le_iff₀ hn).mp (contraction_ratio_le G f u v huv)⟩

private lemma distortion_ge_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hnV : 2 ≤ Fintype.card V)
    (f : V → ↥(lp (fun _ : ℕ => ℝ) 2)) (hf : Function.Injective f) :
    1 ≤ expansion G f * contraction G f := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hd : (0 : ℝ) < G.dist u v := by exact_mod_cast hG.pos_dist_of_ne huv
  have hn : 0 < ‖f u - f v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne huv))
  have he : 0 < expansion G f := lt_of_lt_of_le (div_pos hn hd)
    (expansion_ratio_le G f u v huv)
  have hc : 0 < contraction G f := lt_of_lt_of_le (div_pos hd hn)
    (contraction_ratio_le G f u v huv)
  have h := mul_le_mul (expansion_ratio_le G f u v huv)
    (contraction_ratio_le G f u v huv) (le_of_lt (div_pos hd hn)) he.le
  have heq : (‖f u - f v‖ / (G.dist u v : ℝ)) *
      ((G.dist u v : ℝ) / ‖f u - f v‖) = 1 := by field_simp
  rwa [heq] at h

private lemma spectral_quadratic_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (lam : ℝ)
    (hG : IsSpectralExpander G d lam) (x : V → ℝ) (hx : ∑ u, x u = 0) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ (d * lam) * (x ⬝ᵥ x) := by
  have hS : 0 ≤ x ⬝ᵥ x := by
    exact Finset.sum_nonneg fun u _ => mul_self_nonneg (x u)
  have hcs : (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) ^ 2 ≤
      (x ⬝ᵥ x) * ((G.adjMatrix ℝ *ᵥ x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) := by
    simpa [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (G.adjMatrix ℝ *ᵥ x)
  have hsp := hG.2.2 x hx
  have hle := mul_le_mul_of_nonneg_left hsp hS
  have hc : 0 ≤ (d : ℝ) * lam := mul_nonneg (Nat.cast_nonneg d) hG.2.1
  have hbound : (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) ^ 2 ≤
      ((d * lam) * (x ⬝ᵥ x)) ^ 2 := by nlinarith
  exact (abs_le_of_sq_le_sq' hbound (mul_nonneg hc hS)).2

private lemma regular_adjMatrix_row_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hG : G.IsRegularOfDegree d)
    (u : V) : ∑ v, G.adjMatrix ℝ u v = (d : ℝ) := by
  simpa [Matrix.mulVec, dotProduct] using
    (G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hG (v := u))

private lemma energy_identity {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hG : G.IsRegularOfDegree d)
    (x : V → ℝ) :
    ∑ u, ∑ v, G.adjMatrix ℝ u v * (x u - x v) ^ 2 =
      2 * d * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) := by
  classical
  have hdeg : x ⬝ᵥ (G.degMatrix ℝ *ᵥ x) = (d : ℝ) * (x ⬝ᵥ x) := by
    rw [SimpleGraph.dotProduct_mulVec_degMatrix]
    simp only [hG.degree_eq, dotProduct, Finset.mul_sum, mul_assoc]
  have hlap : (d : ℝ) * (x ⬝ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      (∑ u, ∑ v, G.adjMatrix ℝ u v * (x u - x v) ^ 2) / 2 := by
    simpa only [Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix, Matrix.sub_mulVec,
      dotProduct_sub, hdeg, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul] using
      G.lapMatrix_toLinearMap₂' ℝ x
  linarith

private lemma scalar_poincare_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (lam : ℝ)
    (hG : IsSpectralExpander G d lam) (x : V → ℝ) (hx : ∑ u, x u = 0) :
    2 * d * (1 - lam) * (x ⬝ᵥ x) ≤
      ∑ u, ∑ v, G.adjMatrix ℝ u v * (x u - x v) ^ 2 := by
  rw [energy_identity G d hG.1 x]
  have h := spectral_quadratic_le G d lam hG x hx
  nlinarith

private lemma pair_variance_zero {V : Type*} [Fintype V] (x : V → ℝ)
    (hx : ∑ u, x u = 0) :
    ∑ u, ∑ v, (x u - x v) ^ 2 = 2 * Fintype.card V * (x ⬝ᵥ x) := by
  have hterm (u v : V) : (x u - x v) ^ 2 = x u ^ 2 + x v ^ 2 - 2 * (x u * x v) := by ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx, mul_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sub_zero, dotProduct, sq]
  have hsum : (∑ u, x u * ((Fintype.card V : ℝ) * x u)) =
      (Fintype.card V : ℝ) * ∑ u, x u * x u := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [hsum]
  ring

private lemma scalar_poincare {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (lam : ℝ)
    (hG : IsSpectralExpander G d lam) (hV : 0 < Fintype.card V) (x : V → ℝ) :
    (d : ℝ) * (1 - lam) * (∑ u, ∑ v, (x u - x v) ^ 2) ≤
      Fintype.card V * (∑ u, ∑ v, G.adjMatrix ℝ u v * (x u - x v) ^ 2) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  set a : ℝ := (∑ u, x u) / Fintype.card V
  set y : V → ℝ := fun u => x u - a
  have hy : ∑ u, y u = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, a]
    field_simp
    ring
  have hdiff (u v : V) : y u - y v = x u - x v := by dsimp [y]; ring
  have hvar := pair_variance_zero y hy
  have hpoi := scalar_poincare_zero G d lam hG y hy
  calc
    _ = Fintype.card V * (2 * d * (1 - lam) * (y ⬝ᵥ y)) := by
      simp only [← hdiff, hvar]
      ring
    _ ≤ Fintype.card V * (∑ u, ∑ v, G.adjMatrix ℝ u v * (y u - y v) ^ 2) :=
      mul_le_mul_of_nonneg_left hpoi (Nat.cast_nonneg _)
    _ = _ := by simp only [hdiff]

private lemma lp_hasSum_sq (x : ↥(lp (fun _ : ℕ => ℝ) 2)) :
    HasSum (fun k : ℕ => (x k) ^ 2) (‖x‖ ^ 2) := by
  simpa [Real.norm_eq_abs, Real.rpow_two] using
    lp.hasSum_norm (p := 2) (by norm_num) x

private lemma hilbert_poincare {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (lam : ℝ)
    (hG : IsSpectralExpander G d lam) (hV : 0 < Fintype.card V)
    (f : V → ↥(lp (fun _ : ℕ => ℝ) 2)) :
    (d : ℝ) * (1 - lam) * (∑ u, ∑ v, ‖f u - f v‖ ^ 2) ≤
      Fintype.card V * (∑ u, ∑ v, G.adjMatrix ℝ u v * ‖f u - f v‖ ^ 2) := by
  have hs (u v : V) : HasSum (fun k : ℕ => ((f u) k - (f v) k) ^ 2) (‖f u - f v‖ ^ 2) := by
    simpa using lp_hasSum_sq (f u - f v)
  have hleft := (hasSum_sum fun u (_ : u ∈ (Finset.univ : Finset V)) =>
    hasSum_sum fun v (_ : v ∈ (Finset.univ : Finset V)) => hs u v).mul_left ((d : ℝ) * (1 - lam))
  have hright := (hasSum_sum fun u (_ : u ∈ (Finset.univ : Finset V)) =>
    hasSum_sum fun v (_ : v ∈ (Finset.univ : Finset V)) =>
      (hs u v).mul_left (G.adjMatrix ℝ u v)).mul_left (Fintype.card V : ℝ)
  exact hasSum_le (fun k => scalar_poincare G d lam hG hV (fun u => (f u) k)) hleft hright

private noncomputable def closedBall {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u : V) (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => G.dist u v ≤ r

private lemma card_closedBall_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (d : ℕ) (hreg : G.IsRegularOfDegree d) (r : ℕ) (u : V) :
    (closedBall G u r).card ≤ (d + 1) ^ r := by
  classical
  induction r generalizing u with
  | zero =>
    have heq : closedBall G u 0 = {u} := by
      ext v
      simp [closedBall, hG.dist_eq_zero_iff, eq_comm]
    simp [heq]
  | succ r ih =>
    have hsub : closedBall G u (r + 1) ⊆
        insert u ((G.neighborFinset u).biUnion fun w => closedBall G w r) := by
      intro v hv
      by_cases huv : u = v
      · subst v
        exact Finset.mem_insert_self _ _
      have hvd : G.dist u v ≤ r + 1 := (Finset.mem_filter.mp hv).2
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ w _ huw p =>
        apply Finset.mem_insert_of_mem
        apply Finset.mem_biUnion.mpr
        refine ⟨w, by simpa using huw, ?_⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hlen : p.length ≤ r := by simp only [SimpleGraph.Walk.length_cons] at hp; omega
        exact le_trans (G.dist_le p) hlen
    calc
      _ ≤ (insert u ((G.neighborFinset u).biUnion fun w => closedBall G w r)).card :=
        Finset.card_le_card hsub
      _ ≤ ((G.neighborFinset u).biUnion fun w => closedBall G w r).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ (∑ w ∈ G.neighborFinset u, (closedBall G w r).card) + 1 :=
        Nat.add_le_add_right (Finset.card_biUnion_le) _
      _ ≤ (∑ _w ∈ G.neighborFinset u, (d + 1) ^ r) + 1 := by
        apply Nat.add_le_add_right
        exact Finset.sum_le_sum fun w _ => ih w
      _ = d * (d + 1) ^ r + 1 := by
        simp [hreg.degree_eq, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ (d + 1) ^ (r + 1) := by
        have hp : 1 ≤ (d + 1) ^ r := Nat.one_le_pow r (d + 1) (by omega)
        rw [pow_succ]
        nlinarith

private lemma distance_mass {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (d : ℕ) (hreg : G.IsRegularOfDegree d) (r : ℕ)
    (hr : 2 * (d + 1) ^ r ≤ Fintype.card V) :
    (Fintype.card V : ℝ) ^ 2 * (r : ℝ) ^ 2 / 2 ≤
      ∑ u, ∑ v, (G.dist u v : ℝ) ^ 2 := by
  classical
  have hrow (u : V) : (Fintype.card V : ℝ) * (r : ℝ) ^ 2 / 2 ≤
      ∑ v, (G.dist u v : ℝ) ^ 2 := by
    let S := Finset.univ \ closedBall G u r
    have hcard : Fintype.card V ≤ 2 * S.card := by
      have hb := card_closedBall_le G hG d hreg r u
      have heq : S.card = Fintype.card V - (closedBall G u r).card := by
        simp [S, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      omega
    have hcast : (Fintype.card V : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hcard
    calc
      _ ≤ S.card * (r : ℝ) ^ 2 := by nlinarith [sq_nonneg (r : ℝ)]
      _ = ∑ _v ∈ S, (r : ℝ) ^ 2 := by simp
      _ ≤ ∑ v ∈ S, (G.dist u v : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro v hv
        have hvd : r < G.dist u v := by
          have hvb := (Finset.mem_sdiff.mp hv).2
          simpa [closedBall] using hvb
        have hvd' : (r : ℝ) ≤ (G.dist u v : ℝ) := by exact_mod_cast hvd.le
        exact (sq_le_sq₀ (Nat.cast_nonneg r) (Nat.cast_nonneg (G.dist u v))).mpr hvd'
      _ ≤ ∑ v, (G.dist u v : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun v _ _ => sq_nonneg (G.dist u v : ℝ))
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset V)) => hrow u
  simpa [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc, mul_div_assoc] using hsum

private lemma distortion_energy {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (d : ℕ) (hd : 0 < d) (lam : ℝ)
    (hl : lam < 1) (hexp : IsSpectralExpander G d lam)
    (f : V → ↥(lp (fun _ : ℕ => ℝ) 2)) (hf : Function.Injective f) :
    (1 - lam) * (∑ u, ∑ v, (G.dist u v : ℝ) ^ 2) ≤
      (Fintype.card V : ℝ) ^ 2 * (expansion G f * contraction G f) ^ 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hdist : (0 : ℝ) < G.dist u v := by exact_mod_cast hG.pos_dist_of_ne huv
  have hnorm : 0 < ‖f u - f v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne huv))
  have he : 0 < expansion G f := lt_of_lt_of_le (div_pos hnorm hdist)
    (expansion_ratio_le G f u v huv)
  have hc : 0 < contraction G f := lt_of_lt_of_le (div_pos hdist hnorm)
    (contraction_ratio_le G f u v huv)
  have hpair (u v : V) : (G.dist u v : ℝ) ^ 2 ≤
      (contraction G f) ^ 2 * ‖f u - f v‖ ^ 2 := by
    have h := (pairwise_bounds G hG f hf u v).2
    have hs := (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).mpr h
    simpa [mul_pow] using hs
  have hsum : (∑ u, ∑ v, (G.dist u v : ℝ) ^ 2) ≤
      (contraction G f) ^ 2 * (∑ u, ∑ v, ‖f u - f v‖ ^ 2) := by
    simpa [Finset.mul_sum] using
      Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset V)) =>
        Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) => hpair u v
  have hedge (u v : V) : G.adjMatrix ℝ u v * ‖f u - f v‖ ^ 2 ≤
      G.adjMatrix ℝ u v * (expansion G f) ^ 2 := by
    by_cases huv : G.Adj u v
    · have h := (pairwise_bounds G hG f hf u v).1
      have hd1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv
      simp only [hd1, Nat.cast_one, mul_one] at h
      simpa [SimpleGraph.adjMatrix_apply, huv] using
        (sq_le_sq₀ (norm_nonneg _) he.le).mpr h
    · simp [SimpleGraph.adjMatrix_apply, huv]
  have hcol (v : V) : ∑ u, G.adjMatrix ℝ u v = (d : ℝ) := by
    simpa only [(G.isSymm_adjMatrix (α := ℝ)).apply] using
      regular_adjMatrix_row_sum G d hexp.1 v
  have henergy : (∑ u, ∑ v, G.adjMatrix ℝ u v * ‖f u - f v‖ ^ 2) ≤
      Fintype.card V * d * (expansion G f) ^ 2 := by
    rw [Finset.sum_comm]
    have hs := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) =>
      Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset V)) => hedge u v
    simpa only [← Finset.sum_mul, hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_assoc] using hs
  have hp := hilbert_poincare G d lam hexp (by omega) f
  have hp' : (1 - lam) * (∑ u, ∑ v, ‖f u - f v‖ ^ 2) ≤
      (Fintype.card V : ℝ) ^ 2 * (expansion G f) ^ 2 := by
    have h := hp.trans (mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg _))
    have hdc : (0 : ℝ) < d := by exact_mod_cast hd
    apply (mul_le_mul_iff_right₀ hdc).mp
    convert h using 1 <;> ring
  calc
    _ ≤ (1 - lam) * ((contraction G f) ^ 2 * (∑ u, ∑ v, ‖f u - f v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by linarith)
    _ = (contraction G f) ^ 2 * ((1 - lam) * (∑ u, ∑ v, ‖f u - f v‖ ^ 2)) := by ring
    _ ≤ (contraction G f) ^ 2 * ((Fintype.card V : ℝ) ^ 2 * (expansion G f) ^ 2) :=
      mul_le_mul_of_nonneg_left hp' (sq_nonneg _)
    _ = _ := by ring

private lemma logarithmic_radius (d n : ℕ) (hd : 3 ≤ d) (hn : 2 * (d + 1) ≤ n) :
    ∃ r : ℕ, 1 ≤ r ∧ 2 * (d + 1) ^ r ≤ n ∧
      Real.log (n : ℝ) ≤ 4 * (r : ℝ) * Real.log (d + 1 : ℕ) := by
  let b := d + 1
  let r := Nat.log b (n / 2)
  have hb : 1 < b := by omega
  have hm : b ≤ n / 2 := by omega
  have hm0 : n / 2 ≠ 0 := by omega
  have hr : 1 ≤ r := Nat.log_pos hb hm
  have hpow : b ^ r ≤ n / 2 := Nat.pow_log_le_self b hm0
  have hpow' : n / 2 < b ^ (r + 1) := Nat.lt_pow_succ_log_self hb (n / 2)
  have hupper : n < 2 * b ^ (r + 1) := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hupper' : (n : ℝ) ≤ 2 * (b : ℝ) ^ (r + 1) := by exact_mod_cast hupper.le
  have hlog := Real.log_le_log hn0 hupper'
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hb0.ne'), Real.log_pow] at hlog
  have htwo : Real.log 2 ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ b))
  have hbL : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb.le)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨r, hr, by dsimp [b] at hpow; omega, ?_⟩
  change Real.log (n : ℝ) ≤ 4 * (r : ℝ) * Real.log (b : ℝ)
  simp only [Nat.cast_add, Nat.cast_one] at hlog
  nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * (r : ℝ) - 2) hbL]

/-- **Logarithmic distortion lower bound for expander graphs in `ℓ₂`.** Fix an integer degree
`d ≥ 3` and a spectral parameter `λ ∈ [0, 1)`. Then there is `c = c(d, λ) > 0` such that every
connected `d`-regular `λ`-spectral expander `G` on `n ≥ 2` vertices, with shortest-path metric
`d_G`, satisfies: every injective `f : V → ℓ₂` has
`(max_{u≠v} ‖f u - f v‖ / d_G u v) (max_{u≠v} d_G u v / ‖f u - f v‖) ≥ c log n`.
The maxima are `sSup` over the pairs `u ≠ v` (equal to the maximum since `V` is finite);
`ℓ₂ = ↥(lp (fun _ : ℕ => ℝ) 2)`; `n = Fintype.card V`; `d_G = SimpleGraph.dist`; regularity and
spectral expansion are `IsSpectralExpander`. `Fintype V` supplies the page's finiteness;
`DecidableEq V` and `DecidableRel G.Adj` are computability instances.

Source: N. Linial, E. London and Y. Rabinovich, *The geometry of graphs and some of its algorithmic
applications*, Combinatorica 15(2) (1995), 215–245, §4, https://doi.org/10.1007/bf01200757.

Source: J. Matoušek, *Lectures on Discrete Geometry*, Springer GTM 212 (2002), Ch. 15, §15.5,
https://doi.org/10.1007/978-1-4613-0039-7. -/
public theorem expanderEuclideanDistortionLowerBound :
    ∀ (d : ℕ) (lam : ℝ), 3 ≤ d → 0 ≤ lam → lam < 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card V →
      IsSpectralExpander G d lam →
      ∀ f : V → ↥(lp (fun _ : ℕ => ℝ) 2), Function.Injective f →
      expansion G f * contraction G f ≥ c * Real.log (Fintype.card V : ℝ)
    := by
  intro d lam hd hlam hl
  have hb : (1 : ℝ) < (d + 1 : ℕ) := by exact_mod_cast (by omega : 1 < d + 1)
  have hL : 0 < Real.log (d + 1 : ℕ) := Real.log_pos hb
  have hs : 0 < Real.sqrt (1 - lam) := Real.sqrt_pos.2 (by linarith)
  have hs2 : Real.sqrt (1 - lam) ^ 2 = 1 - lam := Real.sq_sqrt (by linarith)
  have hs1 : Real.sqrt (1 - lam) ≤ 1 := by nlinarith [Real.sqrt_nonneg (1 - lam)]
  have hden : 0 < 8 * Real.log (d + 1 : ℕ) := by positivity
  refine ⟨Real.sqrt (1 - lam) / (8 * Real.log (d + 1 : ℕ)), div_pos hs hden, ?_⟩
  intro V _ _ G _ hG hn hexp f hf
  have hD := distortion_ge_one G hG hn f hf
  by_cases hlarge : 2 * (d + 1) ≤ Fintype.card V
  · obtain ⟨r, hr, hball, hlog⟩ := logarithmic_radius d (Fintype.card V) hd hlarge
    have hmass := distance_mass G hG d hexp.1 r hball
    have henergy := distortion_energy G hG hn d (by omega) lam hl hexp f hf
    have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have hscaled := (mul_le_mul_of_nonneg_left hmass (by linarith : 0 ≤ 1 - lam)).trans henergy
    have hrad : (1 - lam) * (r : ℝ) ^ 2 / 2 ≤ (expansion G f * contraction G f) ^ 2 := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hn0)).mp
      convert hscaled using 1 <;> ring
    have hsrad : (Real.sqrt (1 - lam) * (r : ℝ)) ^ 2 = (1 - lam) * (r : ℝ) ^ 2 := by
      rw [mul_pow, hs2]
    have hrad' : Real.sqrt (1 - lam) * (r : ℝ) ≤ 2 * (expansion G f * contraction G f) := by
      apply (sq_le_sq₀ (mul_nonneg hs.le (Nat.cast_nonneg r)) (by linarith)).mp
      rw [hsrad]
      nlinarith [sq_nonneg (expansion G f * contraction G f)]
    change Real.sqrt (1 - lam) / (8 * Real.log (d + 1 : ℕ)) *
      Real.log (Fintype.card V : ℝ) ≤ expansion G f * contraction G f
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    have hlog' := mul_le_mul_of_nonneg_left hlog hs.le
    have hrad'' := mul_le_mul_of_nonneg_right hrad' (by positivity : 0 ≤ 4 * Real.log (d + 1 : ℕ))
    nlinarith
  · have hsmall : (Fintype.card V : ℝ) ≤ 2 * (d + 1 : ℕ) := by
      exact_mod_cast (by omega : Fintype.card V ≤ 2 * (d + 1))
    have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have hlog := Real.log_le_log hn0 hsmall
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    have htwo : Real.log 2 ≤ Real.log (d + 1 : ℕ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ d + 1))
    have hlog' : Real.log (Fintype.card V : ℝ) ≤ 2 * Real.log (d + 1 : ℕ) := by linarith
    change Real.sqrt (1 - lam) / (8 * Real.log (d + 1 : ℕ)) *
      Real.log (Fintype.card V : ℝ) ≤ expansion G f * contraction G f
    apply le_trans _ hD
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    have h1 := mul_le_mul_of_nonneg_left hlog' hs.le
    have h2 := mul_le_mul_of_nonneg_right hs1 (by positivity : 0 ≤ 2 * Real.log (d + 1 : ℕ))
    nlinarith


end MathlibExt.Geometry.ExpanderEuclideanDistortionLowerBoundWanted
