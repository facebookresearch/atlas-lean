/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Set.ProjIcc
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Forward Kolmogorov flows of time-dependent rate matrices

For a finite state space `ι` and a time-dependent matrix `Q : ℝ → Matrix ι ι ℝ`, a forward
Kolmogorov flow on `[a, b]` is a row vector `p(t)` that is continuous on `[a, b]` and solves
`p'(t) = p(t) Q(t)` at every interior time. When every `Q(t)` is a rate matrix, this is the
forward equation of the time-inhomogeneous Markov chain with jump rates `Q(t)`; the chain itself
is not constructed here.

## Main definitions

* `ProbabilityTheory.IsForwardFlow Q a b p`: `p` is a forward Kolmogorov flow of `Q` on `[a, b]`.

## Main results

* `IsForwardFlow.sum_eq`: if the rows of `Q(t)` sum to `0`, the total mass is conserved.
* `IsForwardFlow.nonneg`: if `Q(t)` has nonnegative off-diagonal entries and bounded entries,
  a flow that starts nonnegative stays nonnegative.
* `exists_isForwardFlow`: for `Q` continuous on `[a, b]`, every initial row vector has a flow.
* `IsForwardFlow.hasDerivAt_dotProduct`: **Dynkin's formula in Kolmogorov form**, the derivative
  of `p(t) ⬝ u(t)` is `p(t) ⬝ (Q(t) u(t) + u'(t))`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §2.8 (forward equations).
-/

@[expose] public section

open Finset Matrix Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- **Forward Kolmogorov flow.** The row vector `p` is continuous on `[a, b]` and solves the
forward equation `p'(t) = p(t) Q(t)` at every `t ∈ (a, b)`.

Source: J. R. Norris, *Markov Chains* (1997), §2.8, the forward equation `P'(t) = P(t) Q`. -/
def IsForwardFlow (Q : ℝ → Matrix ι ι ℝ) (a b : ℝ) (p : ℝ → ι → ℝ) : Prop :=
  ContinuousOn p (Icc a b) ∧ ∀ t ∈ Ioo a b, HasDerivAt p (p t ᵥ* Q t) t

/-- A function with a nonnegative derivative on `(a, b)` that is continuous on `[a, b]` does not
decrease from `a` to `b`. -/
private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hn : ∀ t ∈ Ioo a b, 0 ≤ f' t) : f a ≤ f b := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (fun t ht => by
      rw [interior_Icc] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      exact hn t ht)
  exact hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

namespace IsForwardFlow

variable {Q : ℝ → Matrix ι ι ℝ} {a b : ℝ} {p : ℝ → ι → ℝ}

/-- **Restriction of a forward flow.** A forward flow on `[a, b]` is a forward flow on every
subinterval `[c, d] ⊆ [a, b]`.

Source: J. R. Norris, *Markov Chains* (1997), §2.8. -/
theorem mono (hp : IsForwardFlow Q a b p) {c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    IsForwardFlow Q c d p :=
  ⟨hp.1.mono (Icc_subset_Icc hac hdb), fun t ht => hp.2 t ⟨hac.trans_lt ht.1, ht.2.trans_le hdb⟩⟩

/-- **Coordinates are continuous.** Each coordinate of a forward flow is continuous on
`[a, b]`.

Source: J. R. Norris, *Markov Chains* (1997), §2.8. -/
theorem continuousOn_apply (hp : IsForwardFlow Q a b p) (i : ι) :
    ContinuousOn (fun t => p t i) (Icc a b) :=
  (continuous_apply i).comp_continuousOn hp.1

/-- **Conservation of mass.** If every row of `Q(t)`, `t ∈ (a, b)`, sums to `0`, then the total
mass `∑ i, p(t) i` of a forward flow is constant on `[a, b]`.

Source: J. R. Norris, *Markov Chains* (1997), §2.8. -/
theorem sum_eq (hp : IsForwardFlow Q a b p) (hQ : ∀ t ∈ Ioo a b, ∀ i, ∑ j, Q t i j = 0) :
    ∀ t ∈ Icc a b, ∑ i, p t i = ∑ i, p a i := by
  intro t ht
  have hd : ∀ s ∈ Ioo a t, HasDerivAt (fun r => ∑ i, p r i) 0 s := by
    intro s hs
    have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have h := HasDerivAt.fun_sum (u := univ) fun i _ => hasDerivAt_pi.1 (hp.2 s hs') i
    convert h using 1
    simp only [vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hQ s hs']
  have hc : ContinuousOn (fun r => ∑ i, p r i) (Icc a t) :=
    continuousOn_finsetSum _ fun i _ =>
      (hp.continuousOn_apply i).mono (Icc_subset_Icc le_rfl ht.2)
  have h1 := le_of_hasDerivAt_nonneg ht.1 hc hd fun _ _ => le_rfl
  have h2 := le_of_hasDerivAt_nonneg (f := fun r => -∑ i, p r i) ht.1 hc.neg
    (fun s hs => (hd s hs).neg) fun _ _ => by simp
  linarith

end IsForwardFlow

/-- `v ↦ min v 0 ^ 2` has derivative `2 * min u 0` at every `u`. -/
private lemma hasDerivAt_min_zero_sq (u : ℝ) :
    HasDerivAt (fun v : ℝ => min v 0 ^ 2) (2 * min u 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : (fun v : ℝ => min v 0 ^ 2) =ᶠ[𝓝 u] fun v => v ^ 2 := by
      filter_upwards [Iio_mem_nhds hu] with v hv
      rw [min_eq_left hv.le]
    rw [min_eq_left hu.le]
    exact ((hasDerivAt_pow 2 u).congr_of_eventuallyEq heq).congr_deriv (by norm_num)
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h => ?_))
      |>.trans_isLittleO (Asymptotics.isLittleO_pow_id (n := 2) (by norm_num))
    rcases le_total h 0 with hh | hh
    · simp [min_eq_left hh]
    · simp [min_eq_right hh, sq_nonneg]
  · have heq : (fun v : ℝ => min v 0 ^ 2) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      simp [min_eq_right (Set.mem_Ioi.1 hv).le]
    rw [min_eq_right hu.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq

/-- The one-term bound behind `IsForwardFlow.nonneg`: with `m = min y 0`, a nonnegative
off-diagonal entry `c` and `|c| ≤ M`, `2 m_j y_i c ≤ M (m_i² + m_j²)`. -/
private lemma two_mul_min_mul_le {yi yj c M : ℝ} (hc : |c| ≤ M) (hoff : 0 ≤ c ∨ yi = yj) :
    2 * min yj 0 * yi * c ≤ M * (min yi 0 ^ 2 + min yj 0 ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg c).trans hc
  have hcM := abs_le.1 hc
  rcases le_total 0 yj with hj | hj
  · rw [min_eq_right hj]
    nlinarith [sq_nonneg (min yi 0)]
  · rw [min_eq_left hj]
    rcases hoff with hc0 | heq
    · rcases le_total 0 yi with hi | hi
      · rw [min_eq_right hi]
        nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 hj) hi) hc0]
      · rw [min_eq_left hi]
        nlinarith [mul_nonneg (neg_nonneg.2 hj) (neg_nonneg.2 hi), sq_nonneg (yi - yj),
          mul_nonneg (mul_nonneg (neg_nonneg.2 hj) (neg_nonneg.2 hi)) (sub_nonneg.2 hcM.2)]
    · subst heq
      rw [min_eq_left hj]
      nlinarith [sq_nonneg yi, mul_nonneg (sq_nonneg yi) (sub_nonneg.2 hcM.2)]

namespace IsForwardFlow

variable {Q : ℝ → Matrix ι ι ℝ} {a b : ℝ} {p : ℝ → ι → ℝ}

/-- **Positivity of forward flows.** If every `Q(t)`, `t ∈ (a, b)`, has nonnegative off-diagonal
entries and all entries bounded by `M` in absolute value, then a forward flow that starts
nonnegative stays nonnegative on `[a, b]`. The proof applies a Grönwall argument to
`∑ j, min (p(t) j) 0 ^ 2`.

Source: J. R. Norris, *Markov Chains* (1997), §2.8. -/
theorem nonneg (hp : IsForwardFlow Q a b p) {M : ℝ}
    (hQ : ∀ t ∈ Ioo a b, ∀ i j, i ≠ j → 0 ≤ Q t i j) (hM : ∀ t ∈ Ioo a b, ∀ i j, |Q t i j| ≤ M)
    (h0 : ∀ i, 0 ≤ p a i) : ∀ t ∈ Icc a b, ∀ i, 0 ≤ p t i := by
  classical
  intro t ht i
  set K : ℝ := 2 * M * Fintype.card ι
  set V : ℝ → ℝ := fun s => ∑ j, min (p s j) 0 ^ 2 with hV
  have hVd : ∀ s ∈ Ioo a b, HasDerivAt V (∑ j, 2 * min (p s j) 0 * (p s ᵥ* Q s) j) s := by
    intro s hs
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 := hasDerivAt_min_zero_sq (p s j)
    have h2 := h1.comp s (hasDerivAt_pi.1 (hp.2 s hs) j)
    exact h2
  have hbound : ∀ s ∈ Ioo a b, ∑ j, 2 * min (p s j) 0 * (p s ᵥ* Q s) j ≤ K * V s := by
    intro s hs
    have hterm : ∀ j k, 2 * min (p s j) 0 * p s k * Q s k j ≤
        M * (min (p s k) 0 ^ 2 + min (p s j) 0 ^ 2) := by
      intro j k
      refine two_mul_min_mul_le (hM s hs k j) ?_
      by_cases hkj : k = j
      · exact Or.inr (by rw [hkj])
      · exact Or.inl (hQ s hs k j hkj)
    calc ∑ j, 2 * min (p s j) 0 * (p s ᵥ* Q s) j
        = ∑ j, ∑ k, 2 * min (p s j) 0 * p s k * Q s k j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [vecMul, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ j, ∑ k, M * (min (p s k) 0 ^ 2 + min (p s j) 0 ^ 2) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
      _ = K * V s := by
          simp only [hV, K, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          ring
  set W : ℝ → ℝ := fun s => -(Real.exp (-(K * s)) * V s) with hW
  have hsq : Continuous (fun y : ℝ => min y 0 ^ 2) := (continuous_id.min continuous_const).pow 2
  have hVc : ContinuousOn V (Icc a b) :=
    continuousOn_finsetSum _ fun j _ => hsq.comp_continuousOn (hp.continuousOn_apply j)
  have hWc : ContinuousOn W (Icc a t) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul
      (hVc.mono (Icc_subset_Icc le_rfl ht.2))).neg
  have hWd : ∀ s ∈ Ioo a t, HasDerivAt W (-(Real.exp (-(K * s)) *
      (∑ j, 2 * min (p s j) 0 * (p s ᵥ* Q s) j - K * V s))) s := by
    intro s hs
    have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have he : HasDerivAt (fun r => Real.exp (-(K * r))) (Real.exp (-(K * s)) * -(K * 1)) s :=
      (((hasDerivAt_id s).const_mul K).neg).exp
    convert (he.mul (hVd s hs')).neg using 1
    ring
  have hle := le_of_hasDerivAt_nonneg ht.1 hWc hWd fun s hs => by
    have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have := hbound s hs'
    have hpos := Real.exp_pos (-(K * s))
    nlinarith
  have hV0 : V a = 0 := Finset.sum_eq_zero fun j _ => by rw [min_eq_right (h0 j)]; norm_num
  have hVt : V t ≤ 0 := by
    simp only [hW, hV0, mul_zero, neg_zero] at hle
    have hpos := Real.exp_pos (-(K * t))
    nlinarith
  have hsum : ∑ j, min (p t j) 0 ^ 2 = 0 :=
    le_antisymm hVt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (min (p t j) 0)).1 hsum i
    (Finset.mem_univ i)
  exact min_eq_right_iff.1 ((pow_eq_zero_iff two_ne_zero).1 hi)

/-- **Dynkin's formula in Kolmogorov form.** If `p` is a forward flow of `Q` and `u` is
differentiable at an interior time `t` with derivative `u'(t)`, then `s ↦ p(s) ⬝ u(s)` has
derivative `p(t) ⬝ (Q(t) u(t) + u'(t))` at `t`.

Source: J. R. Norris, *Markov Chains* (1997), §2.8. -/
theorem hasDerivAt_dotProduct (hp : IsForwardFlow Q a b p) {u : ℝ → ι → ℝ} {u' : ι → ℝ}
    {t : ℝ} (ht : t ∈ Ioo a b) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => p s ⬝ᵥ u s) (p t ⬝ᵥ (Q t *ᵥ u t + u')) t := by
  have h := HasDerivAt.fun_sum (u := univ) fun i _ =>
    (hasDerivAt_pi.1 (hp.2 t ht) i).mul (hasDerivAt_pi.1 hu i)
  convert h using 1
  · funext s
    simp only [dotProduct, Pi.mul_apply]
  · rw [dotProduct_add, dotProduct_mulVec]
    simp only [dotProduct, ← Finset.sum_add_distrib]

end IsForwardFlow

/-- **Existence of forward flows.** If `Q` is continuous on `[a, b]`, then every initial row
vector `p₀` is the value at `a` of a forward flow of `Q` on `[a, b]`. The proof solves the
forward equation with `Q` frozen outside `[a, b]` by the global Picard–Lindelöf theorem.

Source: J. R. Norris, *Markov Chains* (1997), §2.8. -/
theorem exists_isForwardFlow {Q : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hQ : ContinuousOn Q (Icc a b)) (p₀ : ι → ℝ) :
    ∃ p : ℝ → ι → ℝ, IsForwardFlow Q a b p ∧ p a = p₀ := by
  set c : ℝ → ℝ := fun t => (projIcc a b hab t : ℝ) with hcdef
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcmem : ∀ t, c t ∈ Icc a b := fun t => (projIcc a b hab t).property
  have hQc : Continuous (fun t => Q (c t)) := hQ.comp_continuous hc hcmem
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t => ∑ i, ∑ j, |Q t i j|)
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (show ContinuousOn (fun t => Q t i j) (Icc a b) from
        ((continuous_id (X := Matrix ι ι ℝ)).matrix_elem i j).comp_continuousOn hQ).abs)
  have hM' : ∀ t, ∀ i j, |Q (c t) i j| ≤ M := by
    intro t i j
    have h1 := hM (c t) (hcmem t)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => abs_nonneg _)] at h1
    refine le_trans ?_ h1
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, |Q (c t) i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => |Q (c t) i j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)
  have hM0 : 0 ≤ M := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · have h1 := hM a (left_mem_Icc.2 hab)
      exact (norm_nonneg _).trans h1
    · exact (abs_nonneg _).trans (hM' a i i)
  set L : NNReal := ⟨Fintype.card ι * M, by positivity⟩
  have hlip : ∀ t, LipschitzWith L (fun x : ι → ℝ => x ᵥ* Q (c t)) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_pi_le_iff (by positivity)]
    intro j
    rw [Real.dist_eq]
    have : (x ᵥ* Q (c t)) j - (y ᵥ* Q (c t)) j = ∑ i, (x i - y i) * Q (c t) i j := by
      simp only [vecMul, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
    rw [this]
    calc |∑ i, (x i - y i) * Q (c t) i j| ≤ ∑ i, |(x i - y i) * Q (c t) i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, dist x y * M := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have h1 : |x i - y i| ≤ dist x y := by
            rw [← Real.dist_eq]; exact dist_le_pi_dist x y i
          exact mul_le_mul h1 (hM' t i j) (abs_nonneg _) dist_nonneg
      _ = (L : ℝ) * dist x y := by
          rw [show (L : ℝ) = Fintype.card ι * M from rfl]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hcont : Continuous (Function.uncurry fun t (x : ι → ℝ) => x ᵥ* Q (c t)) :=
    continuous_snd.matrix_vecMul (hQc.comp continuous_fst)
  obtain ⟨x, ⟨hx0, hx⟩, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun t (x : ι → ℝ) => x ᵥ* Q (c t)) a p₀ L hcont hlip
  refine ⟨x, ⟨fun t _ => (hx t).continuousAt.continuousWithinAt, fun t ht => ?_⟩, hx0⟩
  have : c t = t := by simp [hcdef, projIcc_of_mem hab (Ioo_subset_Icc_self ht)]
  simpa [this] using hx t

end ProbabilityTheory
