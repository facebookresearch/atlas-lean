/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.Basic
import MathlibExt.GameTheory.BlackwellApproachability
import MathlibExt.GameTheory.ZeroSumMinimax

/-!
# Blackwell's response and halfspace conditions

For a vector-payoff game with finite nonempty action types in a real inner product space and
a nonempty complete convex target, the response condition is equivalent to being able to force
every closed halfspace containing the target. No dimension or completeness assumption on the
ambient space is needed. This is a one-shot equivalence; for repeated-play convergence, see
`MathlibExt.GameTheory.BlackwellApproachabilityAlmostSure`.

## References

* David Blackwell, *An analog of the minimax theorem for vector payoffs*, Pacific Journal of
  Mathematics 6(1) (1956), 1–8, §3, proof of Theorem 3 and Corollary 2 (pp. 6–7).
* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Mathematische Annalen 100 (1928),
  295–320, the scalar minimax theorem used in Blackwell's proof of Theorem 3.
-/

public section

namespace MathlibExt.GameTheory.BlackwellApproachability

open Convexity Finset Matrix Metric
open scoped InnerProductSpace

variable {I J E : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem forceable_of_response (v : I → J → E) {S : Set E}
    (hresponse : ∀ q : StdSimplex ℝ J, ∃ p : StdSimplex ℝ I,
      (∑ j, q.weights j • ∑ i, p.weights i • v i j) ∈ S)
    (w : E) (c : ℝ) (hS : ∀ x ∈ S, ⟪w, x⟫_ℝ ≤ c) :
    ∃ p : StdSimplex ℝ I, ∀ j, ⟪w, ∑ i, p.weights i • v i j⟫_ℝ ≤ c := by
  classical
  let ei := Fintype.equivFin I
  let ej := Fintype.equivFin J
  -- Transpose so that the column player maximizes the scalar payoff.
  let A : Matrix (Fin (Fintype.card J)) (Fin (Fintype.card I)) ℝ :=
    fun j i => ⟪w, v (ei.symm i) (ej.symm j)⟫_ℝ
  have hcolumn (p : StdSimplex ℝ (Fin (Fintype.card I))) (j : J) :
      (A *ᵥ p.weights) (ej j) = ⟪w, ∑ i, (p.map ei.symm).weights i • v i j⟫_ℝ := by
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [inner_sum, real_inner_smul_right]
    rw [← ei.symm.sum_comp]
    simp [A, mul_comm]
  obtain ⟨q, p, hmax, hmin⟩ :=
    matrixGame_exists_isSaddlePointOn Fintype.card_pos Fintype.card_pos A
  obtain ⟨p', hp'⟩ := hresponse (q.map ej.symm)
  have hroundtrip : (p'.map ei).map ei.symm = p' := by
    ext i
    simp
  have hscalar : q.weights ⬝ᵥ (A *ᵥ (p'.map ei).weights) =
      ⟪w, ∑ j, (q.map ej.symm).weights j • ∑ i, p'.weights i • v i j⟫_ℝ := by
    have heval (j : Fin (Fintype.card J)) :
        (A *ᵥ (p'.map ei).weights) j = ⟪w, ∑ i, p'.weights i • v i (ej.symm j)⟫_ℝ := by
      simpa only [Equiv.apply_symm_apply, hroundtrip] using hcolumn (p'.map ei) (ej.symm j)
    rw [dotProduct, inner_sum, ← ej.symm.sum_comp]
    simp only [heval]
    simp only [StdSimplex.weights_map, Finsupp.mapDomain_equiv_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, real_inner_smul_right]
  have hvalue : q.weights ⬝ᵥ (A *ᵥ p.weights) ≤ c :=
    (hmin (p'.map ei)).trans (hscalar ▸ hS _ hp')
  refine ⟨p.map ei.symm, fun j => ?_⟩
  have hpure := (hmax (StdSimplex.single (ej j))).trans hvalue
  simpa only [StdSimplex.weights_single, Finsupp.single_eq_pi_single, single_dotProduct, one_mul,
    hcolumn] using hpure

omit [Nonempty J] in
private theorem response_of_forceable (v : I → J → E) {S : Set E}
    (hS : S.Nonempty) (hcomplete : IsComplete S) (hconv : Convex ℝ S)
    (hforce : ∀ (w : E) (c : ℝ), (∀ x ∈ S, ⟪w, x⟫_ℝ ≤ c) →
      ∃ p : StdSimplex ℝ I, ∀ j, ⟪w, ∑ i, p.weights i • v i j⟫_ℝ ≤ c)
    (q : StdSimplex ℝ J) : ∃ p : StdSimplex ℝ I,
      (∑ j, q.weights j • ∑ i, p.weights i • v i j) ∈ S := by
  by_contra! hdisj
  let f : StdSimplex ℝ I → E := fun p => ∑ j, q.weights j • ∑ i, p.weights i • v i j
  let K := Set.range f
  have hKcompact : IsCompact K := isCompact_range (by dsimp [f]; fun_prop)
  have hKnonempty : K.Nonempty := Set.range_nonempty f
  have hKconv : Convex ℝ K := by
    let := ConvexSpace.ofModule (R := ℝ) (M := E)
    let := IsModuleConvexSpace.of_module (R := ℝ) (M := E)
    have hf : f = ⇑(StdSimplex.affineMapMk (R := ℝ) (fun i => ∑ j, q.weights j • v i j)) := by
      rw [StdSimplex.coe_affineMapMk_of_fintype]
      funext p
      dsimp [f]
      simp_rw [smul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => smul_comm _ _ _
    change Convex ℝ (Set.range f)
    rw [hf]
    exact ConvexSpace.AffineMap.convex_range _
  -- Minimize distance to the target over the compact set, then project onto the target.
  obtain ⟨k, hk, hkmin⟩ :=
    hKcompact.exists_isMinOn hKnonempty (continuous_infDist_pt S).continuousOn
  obtain ⟨s, hs, hsnear⟩ := exists_norm_eq_iInf_of_complete_convex hS hcomplete hconv k
  have hsDist : infDist k S = dist k s := by
    simpa only [infDist_eq_iInf, dist_eq_norm] using hsnear.symm
  have hkDist : infDist s K = dist s k := by
    refine le_antisymm (infDist_le_dist_of_mem hk) ((le_infDist hKnonempty).2 fun x hx => ?_)
    rw [dist_comm s k, dist_comm s x, ← hsDist]
    exact (hkmin hx).trans (infDist_le_dist_of_mem hs)
  have hknear : ‖s - k‖ = ⨅ x : K, ‖s - x‖ := by
    simpa only [infDist_eq_iInf, dist_eq_norm] using hkDist.symm
  obtain ⟨p, hp⟩ :=
    MathlibExt.GameTheory.BlackwellApproachability.exists_inner_sub_nonpos_of_enforceable
      v hconv hforce hs hsnear
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hKconv hk).1 hknear (f p) ⟨p, rfl⟩
  have hforceAvg : ⟪k - s, f p - s⟫_ℝ ≤ 0 := by
    calc
      _ = ∑ j, q.weights j * ⟪k - s, (∑ i, p.weights i • v i j) - s⟫_ℝ := by
        simp only [f, inner_sub_right, inner_sum, real_inner_smul_right, mul_sub, sum_sub_distrib,
          ← sum_mul, q.total_of_fintype, one_mul]
      _ ≤ 0 := sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (q.weights_nonneg j) (hp j)
  have hne : k ≠ s := by
    rintro rfl
    obtain ⟨p₀, rfl⟩ := hk
    exact hdisj p₀ hs
  have hpos : 0 < ⟪k - s, k - s⟫_ℝ := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  rw [← neg_sub k s, inner_neg_left] at hproj
  simp only [inner_sub_right] at hproj hforceAvg hpos
  linarith

/-- **Blackwell's response condition and the containing-halfspace condition.** Let `I` and `J` be
finite nonempty action types, `v i j` a payoff in a real inner product space `E`, and `S ⊆ E`
a nonempty complete convex target. Every column mixture `q` admits a row mixture `p` with
`∑ j, q(j) • ∑ i, p(i) • v i j ∈ S` if and only if, for each `w : E` and `c : ℝ` such that
`⟪w, x⟫ ≤ c` on `S`, one row mixture `p` satisfies `⟪w, ∑ i, p(i) • v i j⟫ ≤ c` for all `j`.
Mixtures are nonnegative weights summing to one, and `w = 0` is allowed. The target is complete
as a subset; `E` need not be finite-dimensional or complete. This is the static equivalence
underlying Blackwell (1956), §3, Theorem 3 and Corollary 2 (pp. 6–7), without repeated play. -/
theorem blackwell_response_iff_halfspace (v : I → J → E) {S : Set E}
    (hS : S.Nonempty) (hcomplete : IsComplete S) (hconv : Convex ℝ S) :
    (∀ q : StdSimplex ℝ J, ∃ p : StdSimplex ℝ I,
      (∑ j, q.weights j • ∑ i, p.weights i • v i j) ∈ S) ↔
    (∀ (w : E) (c : ℝ), (∀ x ∈ S, ⟪w, x⟫_ℝ ≤ c) →
      ∃ p : StdSimplex ℝ I, ∀ j, ⟪w, ∑ i, p.weights i • v i j⟫_ℝ ≤ c) :=
  ⟨forceable_of_response v, response_of_forceable v hS hcomplete hconv⟩

end MathlibExt.GameTheory.BlackwellApproachability
