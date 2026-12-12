/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Differentials and exact Lipschitz bounds for nonlinear shears

The shear adds a displacement depending on the base coordinate. Its inverse subtracts the same
displacement. The metric estimates here use the maximum product distance, not the Euclidean norm.
-/

public section

open scoped NNReal ContDiff

namespace NonlinearShear

local notation "S" f:arg => (Equiv.prodShear (Equiv.refl _) (fun x => Equiv.addRight (f x)))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Differential of a shear and its inverse.**
For a map $f:E\to F$ of real normed spaces, let $S(x,y)=(x,y+f(x))$. It is bijective with
inverse $(x,z)\mapsto(x,z-f(x))$. If $f$ has Fréchet derivative $L$ at $x$, then at $(x,y)$
the differential of $S$ is the isomorphism $(u,v)\mapsto(u,v+Lu)$; its inverse
$(u,w)\mapsto(u,w-Lu)$ is the differential of $S^{-1}$ at $S(x,y)$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise 8.3.13,
p. 45, asks for the forward differential of the planar shear with differentiable displacement.
With a $C^1$ displacement, §8.5, Exercise 8.5.2(a–c), p. 58, asks for bijectivity, the forward
differential and its linear inverse. The identification of that inverse with the differential of
the inverse shear at the image point, and the pointwise formulation for real normed spaces, are
derived here. -/
theorem hasFDerivAt_pair {f : E → F} {x : E} (y : F) {L : E →L[ℝ] F} (hf : HasFDerivAt f L x) :
    let T := (ContinuousLinearEquiv.refl ℝ E).skewProd (ContinuousLinearEquiv.refl ℝ F) L
    HasFDerivAt (⇑(S f)) T.toContinuousLinearMap (x, y) ∧
      HasFDerivAt (⇑(S f).symm) T.symm.toContinuousLinearMap ((S f) (x, y)) := by
  constructor
  · have h := hf.comp (x, y) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y)))
    exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add h)
  · have h := hf.comp (x, y + f x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y + f x)))
    have H := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub h)
    convert H using 1
    · funext z; exact Prod.ext rfl (sub_eq_add_neg _ _).symm
    · ext z <;> rfl
    · rfl

/-- **A shear preserves the differentiability class of its displacement.**
Let $f:E\to F$ be any map between real normed spaces, and let $k$ be a nonnegative integer or
infinity. The shear $(x,y)\mapsto(x,y+f(x))$ and its inverse are both $C^k$ if and only if
$f$ is $C^k$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise
8.5.2, p. 58, poses the planar $C^1$ problem. The regularity equivalence is derived here. -/
theorem contDiff_pair_iff {f : E → F} {k : ℕ∞} :
    ContDiff ℝ k (⇑(S f)) ∧ ContDiff ℝ k (⇑(S f).symm) ↔ ContDiff ℝ k f := by
  constructor
  · rintro ⟨h, -⟩
    have H := contDiff_snd.comp (h.comp (contDiff_id.prodMk (contDiff_const (c := (0 : F)))))
    simpa [Function.comp_def, Equiv.prodShear, Equiv.addRight] using H
  · intro h
    exact ⟨contDiff_fst.prodMk (contDiff_snd.add (h.comp contDiff_fst)),
      contDiff_fst.prodMk (contDiff_snd.add (h.neg.comp contDiff_fst))⟩

section Metric

variable {X : Type*} [PseudoMetricSpace X] [Nonempty X] [Nontrivial F]

omit [NormedSpace ℝ F] [Nonempty X] [Nontrivial F] in
private theorem forward_bound {f : X → F} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith (1 + K) (⇑(S f)) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, u⟩ ⟨z, v⟩
  change max (dist x z) (dist (u + f x) (v + f z)) ≤
    ↑(1 + K : ℝ≥0) * max (dist x z) (dist u v)
  rw [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  have h₁ := le_max_left (dist x z) (dist u v)
  have h₂ := le_max_right (dist x z) (dist u v)
  exact max_le (le_add_of_le_of_nonneg h₁ (mul_nonneg K.2 (dist_nonneg.trans h₁)))
    ((dist_add_add_le ..).trans (add_le_add h₂ ((hf.dist_le_mul x z).trans
      (mul_le_mul_of_nonneg_left h₁ K.2))))

private theorem necessity {f : X → F} {K : ℝ≥0} (h : LipschitzWith K (⇑(S f))) :
    1 ≤ K ∧ LipschitzWith (K - 1) f := by
  obtain ⟨u, hu⟩ := exists_ne (0 : F)
  let o := Classical.choice (inferInstance : Nonempty X)
  have H := h.dist_le_mul (o, u) (o, 0)
  change max (dist o o) (dist (u + f o) (0 + f o)) ≤ ↑K * max (dist o o) (dist u 0) at H
  simp only [dist_self, dist_add_right, dist_zero_right, max_eq_right (norm_nonneg _)] at H
  have hk : (1 : ℝ) ≤ K := by nlinarith [norm_pos_iff.mpr hu]
  have hk' : (1 : ℝ≥0) ≤ K := hk
  refine ⟨hk', LipschitzWith.of_dist_le_mul fun x z => ?_⟩
  rw [NNReal.coe_sub hk', NNReal.coe_one]
  let d := f x - f z
  by_cases hd : d = 0
  · have he : f x = f z := sub_eq_zero.mp hd
    rw [he, dist_self]; exact mul_nonneg (sub_nonneg.mpr hk) dist_nonneg
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let r := dist x z / ‖d‖
  have hr : 0 ≤ r := div_nonneg dist_nonneg hn.le
  have hlen : r * ‖d‖ = dist x z := div_mul_cancel₀ _ hn.ne'
  have H' := h.dist_le_mul (x, r • d) (z, 0)
  change max (dist x z) (dist (r • d + f x) (0 + f z)) ≤ ↑K * max (dist x z) (dist (r • d) 0) at H'
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hlen, max_self] at H'
  have HH := (le_max_right _ _).trans H'
  rw [zero_add, dist_eq_norm, add_sub_assoc, ← show d = f x - f z from rfl] at HH
  have hv : ‖r • d + d‖ = dist x z + ‖d‖ := by
    rw [show r • d + d = (r + 1) • d by rw [add_smul, one_smul], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ r + 1), add_mul, hlen, one_mul]
  rw [dist_eq_norm]; change ‖d‖ ≤ _
  linarith [show dist x z + ‖d‖ ≤ ↑K * dist x z from hv ▸ HH]

/-- **Exact Lipschitz bounds for a nonlinear shear in the maximum metric.**
Let $X$ be a nonempty pseudometric space and $F$ a nonzero real normed space. For $f:X\to F$
and $K\ge0$, the shear $(x,y)\mapsto(x,y+f(x))$ is $K$-Lipschitz if and only if $K\ge1$
and $f$ is $(K-1)$-Lipschitz. The same equivalence holds for its inverse. Both use the maximum
product distance, so when $f$ has a least Lipschitz constant $c$, each shear has least constant
$1+c$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise
8.5.2, p. 58, poses a differentiability and invertibility problem for a planar shear. The
metric characterization is derived here. -/
theorem lipschitz_iff {f : X → F} (K : ℝ≥0) :
    (LipschitzWith K (⇑(S f)) ↔ 1 ≤ K ∧ LipschitzWith (K - 1) f) ∧
    (LipschitzWith K (⇑(S f).symm) ↔ 1 ≤ K ∧ LipschitzWith (K - 1) f) := by
  have iff₁ {g : X → F} : LipschitzWith K (⇑(S g)) ↔ 1 ≤ K ∧ LipschitzWith (K - 1) g := by
    refine ⟨necessity, fun ⟨hk, hg⟩ => ?_⟩
    have H := forward_bound hg
    rwa [add_comm 1, tsub_add_cancel_of_le hk] at H
  refine ⟨iff₁, ?_⟩
  change LipschitzWith K (⇑(S (-f))) ↔ _
  rw [iff₁]; exact and_congr_right fun _ => ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

end Metric
end NonlinearShear
