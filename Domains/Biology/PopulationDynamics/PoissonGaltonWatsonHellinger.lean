/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonHellinger
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exact Hellinger integrals of Poisson Galton–Watson processes with immigration

We sum the geometric mixture of the **joint** path masses, not the masses of the last
generation. The deterministic initial population is a parameter; the `n` coordinates are
subsequent observations. Conditioning on the first coordinate reduces the horizon by one.
-/

@[expose] public section

namespace PoissonGaltonWatson

open ProbabilityTheory Real
open scoped NNReal

/-- **Probability of an observed population path.**
For immigration and offspring means `α,β ≥ 0`, a deterministic initial population `x : ℕ`,
and observations `w : Fin n → ℕ`, multiply the transition masses `Poisson(α + β j){k}`
for successive counts `j,k` starting at `x`. The empty path has mass one.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, §2, equations (5)–(9). -/
noncomputable def pathMass (α β : ℝ≥0) : (n : ℕ) → ℕ → (Fin n → ℕ) → ℝ
  | 0, _, _ => 1
  | n + 1, x, w => (poissonMeasure (α + β * x)).real {w 0} * pathMass α β n (w 0) (Fin.tail w)

/-- **Nonnegative path masses.**
For nonnegative immigration and offspring means `α,β`, any horizon and initial count, the
joint mass of any observed path is nonnegative.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, §2, equations (5)–(9). -/
theorem mass_nonneg (α β : ℝ≥0) (n x : ℕ) (w : Fin n → ℕ) :
    0 ≤ pathMass α β n x w := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (by positivity) (ih _ _)

/-- **Normalization of the joint path masses.**
For any nonnegative immigration and offspring means `α,β`, horizon `n`, and initial count `x`,
the masses of all `n`-tuples of observations sum to one, including at `x=0` or `n=0`.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, §2 (Poisson transition probabilities). -/
theorem hasSum_pathMass (α β : ℝ≥0) (n x : ℕ) : HasSum (pathMass α β n x) 1 := by
  induction n generalizing x with
  | zero => exact hasSum_unique _
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
    let f := pathMass α β (n + 1) x ∘ e
    let g := fun k : ℕ => (poissonMeasure (α + β * x)).real {k}
    have hg : HasSum g 1 := by
      simpa only [g, poissonMeasure_real_singleton] using hasSum_one_poissonMeasure (α + β * x)
    have hf (k : ℕ) : HasSum (fun w => f (k, w)) (g k) := by
      simpa only [f, e, Function.comp_apply, Fin.consEquiv_apply, pathMass, Fin.cons_zero,
        Fin.tail_cons, g, mul_one] using (ih k).mul_left (g k)
    have hsum : Summable f := (summable_prod_of_nonneg (fun w => mass_nonneg α β _ x (e w))).2
      ⟨fun k => (hf k).summable, hg.summable.congr fun k => (hf k).tsum_eq.symm⟩
    exact e.hasSum_iff.mp (((hsum.hasSum.prod_fiberwise hf).unique hg) ▸ hsum.hasSum)

/-- **Finite-path Hellinger integral with counting measure.**
For nonnegative immigration means `αA,αH`, offspring means `βA,βH`, `0 < t < 1`, horizon `n`
and initial population `x : ℕ`, sum `P_A(w)^t P_H(w)^(1-t)` over all observed paths `w`.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, equations (3), (7)–(9). -/
noncomputable def hellinger (αA βA αH βH : ℝ≥0) (t : Set.Ioo (0 : ℝ) 1) (n x : ℕ) : ℝ :=
  ∑' w, pathMass αA βA n x w ^ (t : ℝ) * pathMass αH βH n x w ^ (1 - (t : ℝ))

/-- **Convergence of the Hellinger sum.**
For nonnegative Poisson rates, order `0 < t < 1`, any horizon `n` and initial count `x`,
the geometric mixture of the joint masses has sum equal to the finite-path Hellinger integral.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, equations (3) and (9). -/
theorem hasSum_mix (αA βA αH βH : ℝ≥0) (t : Set.Ioo (0 : ℝ) 1) (n x : ℕ) :
    HasSum (fun w => pathMass αA βA n x w ^ (t : ℝ) * pathMass αH βH n x w ^ (1 - (t : ℝ)))
      (hellinger αA βA αH βH t n x) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun w => mul_nonneg (rpow_nonneg (mass_nonneg ..) _)
    (rpow_nonneg (mass_nonneg ..) _)) (fun w => Real.geom_mean_le_arith_mean2_weighted
      t.2.1.le (sub_nonneg.mpr t.2.2.le) (mass_nonneg αA βA n x w) (mass_nonneg αH βH n x w)
      (by ring)) ?_
  exact (((hasSum_pathMass αA βA n x).mul_left (t : ℝ)).add
    ((hasSum_pathMass αH βH n x).mul_left (1 - (t : ℝ)))).summable

private theorem first_step (αA βA αH βH : ℝ≥0) (t : Set.Ioo (0 : ℝ) 1) (n x : ℕ) :
    HasSum (fun k : ℕ => (poissonMeasure (αA + βA * x)).real {k} ^ (t : ℝ) *
      (poissonMeasure (αH + βH * x)).real {k} ^ (1 - (t : ℝ)) * hellinger αA βA αH βH t n k)
      (hellinger αA βA αH βH t (n + 1) x) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
  apply (e.hasSum_iff.mpr (hasSum_mix αA βA αH βH t (n + 1) x)).prod_fiberwise
  intro k
  refine ((hasSum_mix αA βA αH βH t n k).mul_left _).congr_fun fun w => ?_
  simp only [Function.comp_apply, e, Fin.consEquiv_apply, pathMass, Fin.cons_zero, Fin.tail_cons,
    Real.mul_rpow (MeasureTheory.measureReal_nonneg) (mass_nonneg ..)]
  ring

/-- **Recursion for the slope of the log integral.**
For real `q,b`, set `a₀=0` and `aₙ₊₁=q exp(aₙ)-b`; in the exact formula `q` and `b` are the
weighted geometric and arithmetic means of the two offspring rates, respectively.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, Definition 2.1, equation (17). -/
noncomputable def slope (q b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => q * exp (slope q b n) - b

/-- **Recursive affine bound at a finite horizon.**
For real intercept and slope `p,q`, arithmetic mean rates `α,β`, horizon `n` and initial count
`x`, evaluate `exp(aₙ x + ∑ₖ₌₀ⁿ⁻¹ (p exp(aₖ)-α))` with `a = slope q β`.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, equations (17), (18), and (21). -/
noncomputable def affineBound (p q α β : ℝ) (n x : ℕ) : ℝ :=
  exp (slope q β n * x + ∑ k ∈ Finset.range n, (p * exp (slope q β k) - α))

/-- **Bounds from affine minorants and majorants.**
The four Poisson rates are nonnegative and the order satisfies `0 < t < 1`.
For every natural population `x`, suppose the geometric mixture of the two transition rates
lies between `pL + qL x` and `pU + qU x`. At every horizon and initial population the path
integral lies between the corresponding recursive bounds, with upper bound capped at one.
These non-strict inequalities need no strictness or sign hypotheses on the affine bounds.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, Theorem 2.2(b), equation (21);
the non-strict comparison under the stated pointwise hypotheses is derived here. -/
theorem hellinger_bounds (αA βA αH βH : ℝ≥0) (t : Set.Ioo (0 : ℝ) 1) (pL qL pU qU : ℝ)
    (h : ∀ x : ℕ, let v := ((αA : ℝ) + βA * x) ^ (t : ℝ) *
          ((αH : ℝ) + βH * x) ^ (1 - (t : ℝ)); pL + qL * x ≤ v ∧ v ≤ pU + qU * x)
    (n x : ℕ) :
    let α := (t : ℝ) * αA + (1 - (t : ℝ)) * αH
    let β := (t : ℝ) * βA + (1 - (t : ℝ)) * βH
    affineBound pL qL α β n x ≤ hellinger αA βA αH βH t n x ∧
      hellinger αA βA αH βH t n x ≤ min (affineBound pU qU α β n x) 1 := by
  let α := (t : ℝ) * αA + (1 - (t : ℝ)) * αH
  let β := (t : ℝ) * βA + (1 - (t : ℝ)) * βH
  have hone (m j : ℕ) : hellinger αA βA αH βH t m j ≤ 1 := by
    have hb := hasSum_le (fun w => Real.geom_mean_le_arith_mean2_weighted t.2.1.le
      (sub_nonneg.mpr t.2.2.le) (mass_nonneg αA βA m j w) (mass_nonneg αH βH m j w) (by ring))
      (hasSum_mix αA βA αH βH t m j) (((hasSum_pathMass αA βA m j).mul_left (t : ℝ)).add
        ((hasSum_pathMass αH βH m j).mul_left (1 - (t : ℝ))))
    linarith
  change affineBound pL qL α β n x ≤ _ ∧ _ ≤ min (affineBound pU qU α β n x) 1
  induction n generalizing x with
  | zero => simp [affineBound, slope, hellinger, pathMass, tsum_fintype]
  | succ n ih =>
    let r := αA + βA * x
    let u := αH + βH * x
    let v := (r : ℝ) ^ (t : ℝ) * (u : ℝ) ^ (1 - (t : ℝ))
    let w := fun k : ℕ => (poissonMeasure r).real {k} ^ (t : ℝ) *
      (poissonMeasure u).real {k} ^ (1 - (t : ℝ))
    let d := fun p q : ℝ => ∑ k ∈ Finset.range n, (p * exp (slope q β k) - α)
    let step := fun p q z : ℝ =>
      exp (z * exp (slope q β n) - (t : ℝ) * r - (1 - (t : ℝ)) * u + d p q)
    have hs (p q : ℝ) : HasSum (fun k => w k * affineBound p q α β n k) (step p q v) :=
      hasSum_poissonMeasure_hellinger_exp r u t (slope q β n) (d p q)
    have hm (p q : ℝ) : Monotone (step p q) := fun i j hij => exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right hij (exp_nonneg (slope q β n))])
    have ha (p q : ℝ) : step p q (p + q * x) = affineBound p q α β (n+1) x := by
      apply congrArg exp
      simp only [slope, Finset.sum_range_succ, d, r, u, NNReal.coe_add, NNReal.coe_mul,
        NNReal.coe_natCast]
      dsimp only [α, β]
      ring
    have hL : pL + qL * x ≤ v := by simpa only [v, r, u, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_natCast] using (h x).1
    have hU : v ≤ pU + qU * x := by simpa only [v, r, u, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_natCast] using (h x).2
    have hw (k) : 0 ≤ w k := mul_nonneg (rpow_nonneg MeasureTheory.measureReal_nonneg _)
      (rpow_nonneg MeasureTheory.measureReal_nonneg _)
    have hs' := first_step αA βA αH βH t n x
    refine ⟨?_, le_min ?_ (hone _ _)⟩
    · rw [← ha]
      exact (hm _ _ hL).trans (hasSum_le (fun k => mul_le_mul_of_nonneg_left (ih k).1 (hw k))
        (hs pL qL) hs')
    · rw [← ha]
      exact (hasSum_le (fun k => mul_le_mul_of_nonneg_left ((ih k).2.trans (min_le_left _ _))
        (hw k)) hs' (hs pU qU)).trans (hm _ _ hU)

private theorem common_ratio (c βA βH : ℝ≥0) (t : Set.Ioo (0 : ℝ) 1) (n x : ℕ) :
    let a := slope ((βA : ℝ) ^ (t : ℝ) * (βH : ℝ) ^ (1 - (t : ℝ)))
      ((t : ℝ) * βA + (1 - (t : ℝ)) * βH)
    hellinger (c * βA) βA (c * βH) βH t n x =
      exp (a n * x + c * ∑ k ∈ Finset.range n, a (k + 1)) := by
  let q := (βA : ℝ) ^ (t : ℝ) * (βH : ℝ) ^ (1 - (t : ℝ))
  have hgeom (j : ℕ) : ((c * βA : ℝ≥0) + (βA : ℝ) * j) ^ (t : ℝ) *
      ((c * βH : ℝ≥0) + (βH : ℝ) * j) ^ (1 - (t : ℝ)) = c * q + q * j := by
    have scale (v : ℝ≥0) : ((c * v : ℝ≥0) : ℝ) + v * (j : ℝ) = (c + (j : ℝ)) * v := by
      push_cast
      ring
    rw [scale, scale, Real.mul_rpow (by positivity) βA.coe_nonneg,
      Real.mul_rpow (by positivity) βH.coe_nonneg]
    calc _ = (((c : ℝ) + j) ^ (t : ℝ) * ((c : ℝ) + j) ^ (1 - (t : ℝ))) * q := by
               dsimp [q]
               ring
         _ = _ := by
           rw [← Real.rpow_add_of_nonneg (by positivity) t.2.1.le (sub_nonneg.mpr t.2.2.le),
             show (t : ℝ) + (1 - (t : ℝ)) = 1 by ring, Real.rpow_one]
           ring
  obtain ⟨hl, hu⟩ := hellinger_bounds (c * βA) βA (c * βH) βH t (c * q) q (c * q) q
    (fun j => ⟨(hgeom j).ge, (hgeom j).le⟩) n x
  rw [le_antisymm (hu.trans (min_le_left _ _)) hl]
  apply congrArg exp
  rw [Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  simp only [slope, NNReal.coe_mul]
  ring

/-- **No-immigration specialization.**
For any nonnegative offspring means, `0 < t < 1`, and any initial count and horizon, the
no-immigration path integral equals `exp(aₙ x)`, with the same geometric and arithmetic means
as in the exact formula. Equal rates and the empty initial population are included.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, Theorem 2.2(a); the degenerate cases are
derived here. -/
theorem hellinger_noImmigration (βA βH : ℝ≥0) (t : Set.Ioo (0 : ℝ) 1) (n x : ℕ) :
    hellinger 0 βA 0 βH t n x = exp (slope ((βA : ℝ) ^ (t : ℝ) * (βH : ℝ) ^ (1 - (t : ℝ)))
      ((t : ℝ) * βA + (1 - (t : ℝ)) * βH) n * x) := by
  simpa using common_ratio 0 βA βH t n x

private theorem slope_strictAnti {q b : ℝ} (hq : 0 < q) (hqb : q < b) : StrictAnti (slope q b) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  induction n with
  | zero => simpa [slope] using sub_neg.mpr hqb
  | succ n ih => exact sub_lt_sub_right (mul_lt_mul_of_pos_left (exp_lt_exp.mpr ih) hq) b

private theorem exact_slope_strictAnti {βA βH : ℝ≥0} (hA : 0 < βA) (hH : 0 < βH)
    (hne : βA ≠ βH) (t : Set.Ioo (0 : ℝ) 1) :
    StrictAnti (slope ((βA : ℝ) ^ (t : ℝ) * (βH : ℝ) ^ (1 - (t : ℝ)))
      ((t : ℝ) * βA + (1 - (t : ℝ)) * βH)) := by
  have hlt := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos t.2.1 (sub_pos.mpr t.2.2)
    βA.coe_nonneg βH.coe_nonneg (by ring)).2 (show (βA : ℝ) ≠ βH by exact_mod_cast hne)
  exact slope_strictAnti (mul_pos (rpow_pos_of_pos (show 0 < (βA : ℝ) from hA) _)
    (rpow_pos_of_pos (show 0 < (βH : ℝ) from hH) _)) hlt

/-- **Exact Hellinger integrals of Poisson Galton–Watson processes with immigration.**
The offspring means `βA,βH` are positive and distinct.
The immigration means `αA,αH` are nonnegative and `αA βH = αH βA`: either both vanish or both
are positive with `βA/βH = αA/αH ≠ 1`.
The order satisfies `0 < t < 1`, and the deterministic initial population `x` is positive.
With `q=βA^t βH^(1-t)`, `b=t βA+(1-t) βH`, and the slopes `a₀=0, aₙ₊₁=q exp(aₙ)-b`,
the joint path integral at every horizon `n` equals `exp(aₙ x + (αA/βA) ∑ₖ₌₁ⁿ aₖ)` and
strictly decreases with the horizon, including the step from zero to one.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, Theorem 2.2(a), Propositions 3.1(b), 3.2(b). -/
theorem hellinger_exact {αA βA αH βH : ℝ≥0} (hA : 0 < βA) (hH : 0 < βH) (hne : βA ≠ βH)
    (hr : αA * βH = αH * βA) (t : Set.Ioo (0 : ℝ) 1) {x : ℕ} (hx : 0 < x) :
    let a := slope ((βA : ℝ) ^ (t : ℝ) * (βH : ℝ) ^ (1 - (t : ℝ)))
      ((t : ℝ) * βA + (1 - (t : ℝ)) * βH)
    (∀ n, hellinger αA βA αH βH t n x =
      exp (a n * x + ((αA : ℝ) / βA) * ∑ k ∈ Finset.range n, a (k+1))) ∧
      StrictAnti (fun n => hellinger αA βA αH βH t n x) := by
  dsimp only
  let c := αA / βA
  have hca : c * βA = αA := div_mul_cancel₀ _ hA.ne'
  have hch : c * βH = αH := by
    dsimp [c]
    rw [div_mul_eq_mul_div, div_eq_iff hA.ne']
    exact hr
  have heq (n : ℕ) := common_ratio c βA βH t n x
  simp only [hca, hch, c, NNReal.coe_div] at heq
  refine ⟨heq, strictAnti_nat_of_succ_lt fun n => ?_⟩
  have hanti := exact_slope_strictAnti hA hH hne t
  have hdec := mul_lt_mul_of_pos_right (hanti (Nat.lt_succ_self n)) (show 0 < (x : ℝ) by positivity)
  have hneg := hanti (Nat.zero_lt_succ n)
  rw [heq, heq, exp_lt_exp, Finset.sum_range_succ, mul_add]
  exact add_lt_add_of_lt_of_le hdec (by
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (αA : ℝ) / βA by positivity)
      (le_of_lt (show _ < (0 : ℝ) from hneg))
    linarith)

open Filter Topology in
/-- **Vanishing of the Hellinger integral under positive proportional immigration.**
The offspring rates `βA,βH` are positive and distinct.
The immigration rates are nonnegative, `αA > 0`, and `αA βH = αH βA`, so `αH > 0` as well.
For `0 < t < 1` and a positive initial population `x`, the path integral tends to zero as the
observation horizon increases.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, Proposition 3.2(c). -/
theorem tendsto_hellinger_zero {αA βA αH βH : ℝ≥0} (hA : 0 < βA) (hH : 0 < βH) (hne : βA ≠ βH)
    (hr : αA * βH = αH * βA) (hi : 0 < αA) (t : Set.Ioo (0 : ℝ) 1) {x : ℕ} (hx : 0 < x) :
    Tendsto (fun n => hellinger αA βA αH βH t n x) atTop (𝓝 0) := by
  let c := (αA : ℝ) / βA
  let a := slope ((βA : ℝ) ^ (t : ℝ) * (βH : ℝ) ^ (1 - (t : ℝ)))
    ((t : ℝ) * βA + (1 - (t : ℝ)) * βH)
  have hc : 0 < c := div_pos hi hA
  have ha : StrictAnti a := exact_slope_strictAnti hA hH hne t
  have h1 : a 1 < 0 := ha Nat.zero_lt_one
  have heq := (hellinger_exact hA hH hne hr t hx).1
  refine squeeze_zero (fun n => by rw [heq]; exact exp_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_nonneg (c * a 1))
      (exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hc h1)))
  rw [heq, ← exp_nat_mul, exp_le_exp]
  change a n * x + c * ∑ k ∈ Finset.range n, a (k+1) ≤ n * (c * a 1)
  have hsum : ∑ k ∈ Finset.range n, a (k+1) ≤ n * a 1 := by
    calc _ ≤ ∑ _k ∈ Finset.range n, a 1 := Finset.sum_le_sum fun k _ => ha.antitone (by omega)
         _ = _ := by simp
  have hn : a n ≤ 0 := ha.antitone (Nat.zero_le n)
  linarith [mul_le_mul_of_nonneg_left hsum hc.le,
    mul_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg x : 0 ≤ (x : ℝ))]

private theorem integral_nonneg (αA βA αH βH : ℝ≥0) (t : Set.Ioo (0 : ℝ) 1) (n x : ℕ) :
    0 ≤ hellinger αA βA αH βH t n x :=
  tsum_nonneg fun _ => mul_nonneg (rpow_nonneg (mass_nonneg ..) _) (rpow_nonneg (mass_nonneg ..) _)

open Filter Topology in
private theorem one_step_tail {αA βA αH βH : ℝ≥0} (hA : 0 < βA) (hH : 0 < βH) (hne : βA ≠ βH)
    (t : Set.Ioo (0 : ℝ) 1) : (∀ x, hellinger αA βA αH βH t 1 x ≤ 1) ∧
      Tendsto (fun x => hellinger αA βA αH βH t 1 x) atTop (𝓝 0) := by
  let u := (αA : ℝ) / βA
  let v := (αH : ℝ) / βH
  let q := (βA : ℝ) ^ (t : ℝ) * (βH : ℝ) ^ (1 - (t : ℝ))
  let p := q * ((t : ℝ) * u + (1 - (t : ℝ)) * v)
  let a := (t : ℝ) * αA + (1 - (t : ℝ)) * αH
  let b := (t : ℝ) * βA + (1 - (t : ℝ)) * βH
  have hq : 0 ≤ q := mul_nonneg (rpow_nonneg βA.coe_nonneg _) (rpow_nonneg βH.coe_nonneg _)
  have hqb : q < b := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos t.2.1 (sub_pos.mpr t.2.2)
    βA.coe_nonneg βH.coe_nonneg (by ring)).2 (by exact_mod_cast hne)
  have hscale (α β : ℝ≥0) (hβ : 0 < β) (x : ℕ) :
      (α : ℝ) + β * x = (β : ℝ) * ((α : ℝ) / β + x) := by
    rw [mul_add]
    congr 1
    field_simp [(show 0 < (β : ℝ) from hβ).ne']
  have hu (x : ℕ) : ((αA : ℝ) + βA * x) ^ (t : ℝ) * ((αH : ℝ) + βH * x) ^ (1 - (t : ℝ)) ≤
      p + q * x := by
    have hx : 0 ≤ u + x := add_nonneg (div_nonneg αA.coe_nonneg βA.coe_nonneg) (Nat.cast_nonneg _)
    have hy : 0 ≤ v + x := add_nonneg (div_nonneg αH.coe_nonneg βH.coe_nonneg) (Nat.cast_nonneg _)
    rw [hscale αA βA hA, hscale αH βH hH, Real.mul_rpow βA.coe_nonneg hx,
      Real.mul_rpow βH.coe_nonneg hy]
    calc _ = q * ((u + x) ^ (t : ℝ) * (v + x) ^ (1 - (t : ℝ))) := by dsimp [q, u, v]; ring
         _ ≤ q * ((t : ℝ) * (u + x) + (1 - (t : ℝ)) * (v + x)) :=
           mul_le_mul_of_nonneg_left (Real.geom_mean_le_arith_mean2_weighted t.2.1.le
             (sub_nonneg.mpr t.2.2.le) hx hy (by ring)) hq
         _ = _ := by dsimp [p]; ring
  have upper (x : ℕ) : hellinger αA βA αH βH t 1 x ≤ min (exp ((q-b) * x + (p-a))) 1 := by
    have h := (hellinger_bounds αA βA αH βH t 0 0 p q
      (fun j => ⟨by simp only [zero_mul, zero_add]; positivity, hu j⟩) 1 x).2
    simpa [affineBound, slope, a, b] using h
  refine ⟨fun x => (upper x).trans (min_le_right _ _), ?_⟩
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_nonneg (q-b))
    (exp_lt_one_iff.mpr (sub_neg.mpr hqb))
  have hlim : Tendsto (fun x : ℕ => exp (q-b) ^ x * exp (p-a)) atTop (𝓝 0) := by
    simpa using hz.mul_const (exp (p-a))
  refine squeeze_zero (fun _ => integral_nonneg ..) (fun x => ?_) hlim
  rw [← exp_nat_mul, ← exp_add, mul_comm (x : ℝ)]
  exact (upper x).trans (min_le_left _ _)

/-- **Uniform two-generation contraction for positive immigration.**
Both Poisson immigration means are positive, the two offspring means are positive and distinct,
and `0 < t < 1`. There exists `0 ≤ c < 1`, independent of the initial population `x : ℕ`, such
that every finite-path Hellinger integral is at most `c^⌊n/2⌋`. This allows equal immigration
means and a population where the transition rates coincide: the one-generation integral there
is one, whereas the two-generation integral is strictly less than one.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, §3.3 and Appendix A.1, equations (30), (86);
the uniform two-generation argument for all distinct offspring means is derived here. -/
theorem hellinger_two_step_bound {αA βA αH βH : ℝ≥0} (hiA : 0 < αA) (hiH : 0 < αH)
    (hA : 0 < βA) (hH : 0 < βH) (hne : βA ≠ βH) (t : Set.Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ n x, hellinger αA βA αH βH t n x ≤ c ^ (n / 2) := by
  let F := hellinger αA βA αH βH t
  let W := fun x k : ℕ => (poissonMeasure (αA + βA * x)).real {k} ^ (t : ℝ) *
    (poissonMeasure (αH + βH * x)).real {k} ^ (1 - (t : ℝ))
  have hW (x k : ℕ) : 0 < W x k := mul_pos (rpow_pos_of_pos (poissonMeasure_real_singleton_pos k
    (add_pos_of_pos_of_nonneg hiA (by positivity))) _) (rpow_pos_of_pos
      (poissonMeasure_real_singleton_pos k (add_pos_of_pos_of_nonneg hiH (by positivity))) _)
  have step (n x : ℕ) : HasSum (fun k => W x k * F n k) (F (n+1) x) := first_step ..
  have h0 (x : ℕ) : F 0 x = 1 := by simp [F, hellinger, pathMass, tsum_fintype]
  obtain ⟨h1, htail⟩ := one_step_tail (αA := αA) (αH := αH) hA hH hne t
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htail.eventually_lt_const (by norm_num : 0 < (1 : ℝ) / 2))
  have h2 (x : ℕ) : F 2 x < F 1 x := by
    apply hasSum_lt (i := N) _ _ (step 1 x) (step 0 x)
    · intro k
      change W x k * F 1 k ≤ W x k * F 0 k
      rw [h0]
      exact mul_le_mul_of_nonneg_left (h1 _) (hW _ _).le
    · change W x N * F 1 N < W x N * F 0 N
      rw [h0]
      exact mul_lt_mul_of_pos_left ((hN N le_rfl).trans (by norm_num : (1 : ℝ) / 2 < 1)) (hW _ _)
  have finiteBound (m : ℕ) : ∃ c : ℝ, 1 / 2 ≤ c ∧ c < 1 ∧ ∀ x < m, F 2 x ≤ c := by
    induction m with
    | zero => exact ⟨1/2, le_rfl, by norm_num, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ m ih =>
      obtain ⟨c, hc, hc', hm⟩ := ih
      refine ⟨max c (F 2 m), hc.trans (le_max_left _ _), max_lt hc' ((h2 m).trans_le (h1 m)), ?_⟩
      intro x hx
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with h | rfl
      · exact (hm x h).trans (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨c, hc, hc1, hfin⟩ := finiteBound N
  have hc0 : 0 ≤ c := (by norm_num : (0:ℝ) ≤ 1/2).trans hc
  have block (x : ℕ) : F 2 x ≤ c := by
    rcases lt_or_ge x N with h | h
    · exact hfin _ h
    · exact ((h2 x).le.trans (hN x h).le).trans hc
  have shift {n : ℕ} {B : ℝ} (hB : ∀ x, F n x ≤ B) (k x : ℕ) : F (n+k) x ≤ B * F k x := by
    induction k generalizing x with
    | zero => simpa only [Nat.add_zero, h0, mul_one] using hB x
    | succ k ih =>
      apply hasSum_le _ (step (n+k) x) ((step k x).mul_left B)
      intro j
      calc _ ≤ W x j * (B * F k j) := mul_le_mul_of_nonneg_left (ih _) (hW _ _).le
           _ = _ := by ring
  refine ⟨c, hc0, hc1, ?_⟩
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact fun x => by simpa only [Nat.zero_div, pow_zero] using (h0 x).le
  | one => exact fun x => by simpa using h1 x
  | more n ih _ =>
    intro x
    change F (n+2) x ≤ _
    rw [show (n+2)/2 = n/2 + 1 by omega, pow_succ]
    exact (shift ih 2 x).trans (mul_le_mul_of_nonneg_left (block x) (pow_nonneg hc0 _))

open Filter Topology in
/-- **Vanishing of the integral in all positive-immigration regions of Corollary 3.6(a).**
The two immigration means are positive, the two offspring means are positive and distinct, and
`0 < t < 1`. From any deterministic initial population the finite-path integral tends to zero,
without a proportionality assumption or an exclusion at an integer crossing of the rates.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, Propositions 3.2(c), 3.5(c), §3.3(a2)–(a5),
and Appendix A.1, equation (30); inclusion of the zero initial population is derived here. -/
theorem tendsto_hellinger_zero_positiveImmigration {αA βA αH βH : ℝ≥0} (hiA : 0 < αA)
    (hiH : 0 < αH) (hA : 0 < βA) (hH : 0 < βH) (hne : βA ≠ βH) (t : Set.Ioo (0 : ℝ) 1)
    (x : ℕ) : Tendsto (fun n => hellinger αA βA αH βH t n x) atTop (𝓝 0) := by
  obtain ⟨c, hc, hc1, h⟩ := hellinger_two_step_bound hiA hiH hA hH hne t
  have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop (2*k)).mono fun n hn => by omega
  exact squeeze_zero (fun _ => integral_nonneg ..) (fun n => h n x)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hc hc1).comp hdiv)

end PoissonGaltonWatson
