/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Alternating projections and the Friedrichs cosine

Remove the common intersection from both subspaces. The supremum of the absolute inner
products on the two remaining unit balls is the norm of the product of their orthogonal
projections. A star-algebra identity then gives the exact error at every positive iteration.
The argument uses neither compactness nor a maximizing pair of vectors.
-/

@[expose] public section

open scoped InnerProductSpace

namespace MathlibExt.Analysis.InnerProductSpace.AlternatingProjections

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Friedrichs cosine of two closed subspaces.** With $W=U\cap V$, take the supremum of
$|\langle x,y\rangle|$ for $x\in U\cap W^\perp$ and $y\in V\cap W^\perp$, both of norm at
most one. The unit balls include zero, even when a reduced subspace is trivial.

Source: C. Badea, S. Grivaux and V. Müller, *The rate of convergence in the method of
alternating projections*, St. Petersburg Mathematical Journal 23 (2012), 413–434,
[DOI](https://doi.org/10.1090/S1061-0022-2012-01202-1), read in
[arXiv:1006.2047v1, §1B, Definition 1.1, p. 2](https://arxiv.org/pdf/1006.2047v1#page=2).
The source assumes a complex Hilbert space. This definition uses the same reduced unit balls in
any real or complex inner-product space; it does not require completeness. -/
noncomputable def friedrichsCosine (U V : ClosedSubmodule 𝕜 E) : ℝ :=
  let W := (U ⊓ V).toSubmodule
  sSup {r : ℝ | ∃ x ∈ U.toSubmodule ⊓ Wᗮ, ∃ y ∈ V.toSubmodule ⊓ Wᗮ,
    ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r = ‖⟪x, y⟫_𝕜‖}

-- The C*-identity gives equality at powers of two. Split a larger such power into two
-- positive powers: submultiplicativity gives the reverse inequality at the desired power.
private lemma norm_power {R : Type*} [NormedRing R] [StarRing R] [CStarRing R] {a : R}
    (ha : IsSelfAdjoint a) (n : ℕ) (hn : 0 < n) : ‖a ^ n‖ = ‖a‖ ^ n := by
  apply le_antisymm (norm_pow_le' _ hn)
  by_cases h : a = 0
  · simp [h, hn.ne']
  let j := 2 ^ n - n
  have hj : 0 < j := Nat.sub_pos_of_lt n.lt_two_pow_self
  have he : n + j = 2 ^ n := by dsimp [j]; omega
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr h) j)
  calc ‖a‖ ^ n * ‖a‖ ^ j = ‖a ^ (n + j)‖ := by rw [← pow_add, he, ha.norm_pow_two_pow]
       _ ≤ ‖a ^ n‖ * ‖a ^ j‖ := by rw [pow_add]; exact norm_mul_le ..
       _ ≤ _ := mul_le_mul_of_nonneg_left (norm_pow_le' _ hj) (norm_nonneg _)

private lemma pair_norm {R : Type*} [NormedRing R] [StarRing R] [CStarRing R] {p q : R}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (k : ℕ) :
    ‖(q * p) ^ (k + 1)‖ = ‖q * p‖ ^ (2 * k + 1) := by
  let T := q * p
  let H := star T * T
  have hH : IsSelfAdjoint H := IsSelfAdjoint.star_mul_self _
  have he : T * T = T * H := by
    dsimp [H, T]; rw [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
    simp only [mul_assoc, ← mul_assoc q q p, hq.isIdempotentElem.eq, ← mul_assoc p p _,
      hp.isIdempotentElem.eq]
  have hpow (l : ℕ) : T ^ (l + 1) = T * H ^ l := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ' T (l + 1), ih, ← mul_assoc, he, mul_assoc, ← pow_succ']
  have hs : star (T ^ (k + 1)) * T ^ (k + 1) = H ^ (2 * k + 1) := by
    rw [hpow, star_mul, star_pow, hH.star_eq]
    calc H ^ k * star T * (T * H ^ k) = H ^ k * H * H ^ k := by simp [H, mul_assoc]
         _ = _ := by rw [← pow_succ, ← pow_add]; congr 1; omega
  apply (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).mp
  change ‖T ^ (k + 1)‖ ^ 2 = (‖T‖ ^ (2 * k + 1)) ^ 2
  calc ‖T ^ (k + 1)‖ ^ 2 = ‖star (T ^ (k + 1)) * T ^ (k + 1)‖ := by
         rw [CStarRing.norm_star_mul_self, sq]
       _ = ‖H‖ ^ (2 * k + 1) := by rw [hs, norm_power hH _ (by omega)]
       _ = _ := by dsimp only [H]; rw [CStarRing.norm_star_mul_self, ← sq, ← pow_mul, ← pow_mul,
                     mul_comm]

private lemma pow_diff {R : Type*} [Ring R] {a r : R} (ha : a * r = r) (hb : r * a = r)
    (hr : r * r = r) (k : ℕ) : (a - r) ^ (k + 1) = a ^ (k + 1) - r := by
  have hpow (l : ℕ) : a ^ l * r = r := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ, mul_assoc, ha, ih]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ (a - r), ih, sub_mul, mul_sub, mul_sub, hpow, hb, hr, sub_self,
                     sub_zero, ← pow_succ]

variable [CompleteSpace E]

private lemma reduce_apply (U W : ClosedSubmodule 𝕜 E) (hle : W ≤ U) (x : E) :
    (U.toSubmodule.starProjection - W.toSubmodule.starProjection) x =
      W.toSubmoduleᗮ.starProjection (U.toSubmodule.starProjection x) := by
  have he := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
    (show W.toSubmodule ≤ U.toSubmodule from hle)) x
  change W.toSubmodule.starProjection (U.toSubmodule.starProjection x) = _ at he
  rw [Submodule.starProjection_orthogonal_val, he, sub_apply]

private lemma reduce_mem (U W : ClosedSubmodule 𝕜 E) (hle : W ≤ U) (x : E) :
    (U.toSubmodule.starProjection - W.toSubmodule.starProjection) x ∈
      U.toSubmodule ⊓ W.toSubmoduleᗮ := by
  refine ⟨U.toSubmodule.sub_mem (U.toSubmodule.starProjection_apply_mem _)
    (hle (W.toSubmodule.starProjection_apply_mem _)), ?_⟩
  rw [reduce_apply U W hle]; exact W.toSubmoduleᗮ.starProjection_apply_mem _

private lemma reduce_norm (U W : ClosedSubmodule 𝕜 E) (hle : W ≤ U) (x : E) :
    ‖(U.toSubmodule.starProjection - W.toSubmodule.starProjection) x‖ ≤ ‖x‖ := by
  rw [reduce_apply U W hle]
  exact (W.toSubmoduleᗮ.norm_starProjection_apply_le _).trans
    (U.toSubmodule.norm_starProjection_apply_le _)

private lemma reduce_fix (U W : ClosedSubmodule 𝕜 E) {x : E}
    (hx : x ∈ U.toSubmodule ⊓ W.toSubmoduleᗮ) :
    (U.toSubmodule.starProjection - W.toSubmodule.starProjection) x = x := by
  have hr : W.toSubmodule.starProjection x = 0 := by
    change x ∈ W.toSubmodule.starProjection.ker; rw [Submodule.ker_starProjection]; exact hx.2
  simp only [sub_apply, Submodule.starProjection_eq_self_iff.mpr hx.1, hr, sub_zero]

private lemma reduce_inner (U W : ClosedSubmodule 𝕜 E) (x y : E) :
    ⟪(U.toSubmodule.starProjection - W.toSubmodule.starProjection) x, y⟫_𝕜 =
      ⟪x, (U.toSubmodule.starProjection - W.toSubmodule.starProjection) y⟫_𝕜 := by
  simp only [sub_apply, inner_sub_left, inner_sub_right,
    Submodule.inner_starProjection_left_eq_right]

private lemma norm_cross (U V : ClosedSubmodule 𝕜 E) :
    let W := U ⊓ V
    let p := U.toSubmodule.starProjection - W.toSubmodule.starProjection
    let q := V.toSubmodule.starProjection - W.toSubmodule.starProjection
    ‖q * p‖ = friedrichsCosine U V := by
  intro W p q
  let S := {r : ℝ | ∃ x ∈ U.toSubmodule ⊓ W.toSubmoduleᗮ, ∃ y ∈ V.toSubmodule ⊓ W.toSubmoduleᗮ,
    ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r = ‖⟪x, y⟫_𝕜‖}
  have hm : (0 : ℝ) ∈ S := ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp,
    by simp, by simp⟩
  have hb : BddAbove S := by
    refine ⟨1, ?_⟩; rintro t ⟨x, _, y, _, hx, hy, rfl⟩
    apply (norm_inner_le_norm x y).trans
    simpa using mul_le_mul hx hy (norm_nonneg y) zero_le_one
  change ‖q * p‖ = sSup S
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_of_re_inner_le (le_csSup hb hm)
    intro x y hx hy
    change RCLike.re ⟪q (p x), y⟫_𝕜 ≤ _
    rw [reduce_inner V W]
    apply (RCLike.re_le_norm _).trans; apply le_csSup hb
    exact ⟨p x, reduce_mem U W inf_le_left x, q y, reduce_mem V W inf_le_right y,
      (reduce_norm U W inf_le_left x).trans hx.le, (reduce_norm V W inf_le_right y).trans hy.le,
      rfl⟩
  · apply csSup_le ⟨0, hm⟩; rintro t ⟨x, hx, y, hy, hnx, hny, rfl⟩
    have he : ⟪(q * p) x, y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
      change ⟪q (p x), y⟫_𝕜 = _
      rw [show p x = x from reduce_fix U W hx, reduce_inner V W, reduce_fix V W hy]
    rw [← he]
    calc ‖⟪(q * p) x, y⟫_𝕜‖ ≤ ‖(q * p) x‖ * ‖y‖ := norm_inner_le_norm ..
         _ ≤ ‖q * p‖ * ‖x‖ * ‖y‖ :=
           mul_le_mul_of_nonneg_right ((q * p).le_opNorm x) (norm_nonneg _)
         _ ≤ _ := by
           rw [mul_assoc]
           simpa using mul_le_mul_of_nonneg_left (mul_le_mul hnx hny (norm_nonneg y) zero_le_one)
             (norm_nonneg (q * p))

/-- **Kayalar–Weinert exact error for alternating orthogonal projections.**
For two closed subspaces $U,V$ of a real or complex Hilbert space and any $n\ge1$, the operator
norm of $(P_VP_U)^n-P_{U\cap V}$ equals $c(U,V)^{2n-1}$. Here $P$ denotes orthogonal
projection and $c$ is the supremum of the absolute inner products on the unit balls in the two
subspaces orthogonal to their common intersection. No finite dimension, positive angle or
attainment of the supremum is assumed.

Source: stated in C. Badea, S. Grivaux and V. Müller, *The rate of convergence in the method of
alternating projections*, St. Petersburg Mathematical Journal 23 (2012), 413–434,
[DOI](https://doi.org/10.1090/S1061-0022-2012-01202-1), read in
[arXiv:1006.2047v1, §1B, p. 2](https://arxiv.org/pdf/1006.2047v1#page=2), in the display after
Definition 1.1. They credit Aronszajn [2] for the upper bound and Kayalar and Weinert [17]
for equality; neither earlier paper was read. Their ambient Hilbert space is complex (§1, p. 1);
the same argument here also proves the real case. -/
theorem kayalar_weinert (U V : ClosedSubmodule 𝕜 E) (n : ℕ) (hn : 1 ≤ n) :
    ‖(V.toSubmodule.starProjection * U.toSubmodule.starProjection) ^ n -
      (U ⊓ V).toSubmodule.starProjection‖ = (friedrichsCosine U V) ^ (2 * n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let W := U ⊓ V
  let P := U.toSubmodule.starProjection
  let Q := V.toSubmodule.starProjection
  let R := W.toSubmodule.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection
  have hQ : IsStarProjection Q := isStarProjection_starProjection
  have hR : IsStarProjection R := isStarProjection_starProjection
  have hrp : R * P = R := Submodule.starProjection_comp_starProjection_of_le inf_le_left
  have hrq : R * Q = R := Submodule.starProjection_comp_starProjection_of_le inf_le_right
  have hqr : Q * R = R := by
    simpa [hR.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using congrArg star hrq
  have hpr : P * R = R := by
    simpa [hR.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq] using congrArg star hrp
  have hsplit : (Q - R) * (P - R) = Q * P - R := by
    rw [sub_mul, mul_sub, mul_sub, hqr, hrp, hR.isIdempotentElem.eq, sub_self, sub_zero]
  have hpow := pow_diff (a := Q * P) (r := R) (by rw [mul_assoc, hpr, hqr])
    (by rw [← mul_assoc, hrq, hrp]) hR.isIdempotentElem.eq k
  change ‖(Q * P) ^ (k + 1) - R‖ = _
  rw [← hpow, ← hsplit, pair_norm (hR.sub_of_mul_eq_left hP hrp) (hR.sub_of_mul_eq_left hQ hrq),
    norm_cross U V]
  congr 1

end MathlibExt.Analysis.InnerProductSpace.AlternatingProjections
