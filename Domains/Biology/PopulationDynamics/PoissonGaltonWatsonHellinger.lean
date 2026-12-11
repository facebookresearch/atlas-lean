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

private theorem mass_nonneg (α β : ℝ≥0) (n x : ℕ) (w : Fin n → ℕ) :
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

private theorem hasSum_mix (αA βA αH βH : ℝ≥0) (t : Set.Ioo (0 : ℝ) 1) (n x : ℕ) :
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
    let step := fun p q z : ℝ => exp (z * exp (slope q β n) - (t : ℝ) * r - (1 - (t : ℝ)) * u + d p q)
    have hs (p q : ℝ) : HasSum (fun k => w k * affineBound p q α β n k) (step p q v) :=
      hasSum_poissonMeasure_hellinger_exp r u t (slope q β n) (d p q)
    have hm (p q : ℝ) : Monotone (step p q) := fun i j hij => exp_le_exp.mpr (by
      dsimp only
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
    hellinger (c * βA) βA (c * βH) βH t n x = exp (a n * x + c * ∑ k ∈ Finset.range n, a (k+1)) := by
  let q := (βA : ℝ) ^ (t : ℝ) * (βH : ℝ) ^ (1 - (t : ℝ))
  let b := (t : ℝ) * βA + (1 - (t : ℝ)) * βH
  let a := slope q b
  change _ = exp (a n * x + c * ∑ k ∈ Finset.range n, a (k+1))
  induction n generalizing x with
  | zero => simp [hellinger, pathMass, a, slope, tsum_fintype]
  | succ n ih =>
    let r := c * βA + βA * x
    let u := c * βH + βH * x
    have scale (v : ℝ≥0) : ((c * v + v * x : ℝ≥0) : ℝ) = (c + (x : ℝ)) * v := by
      push_cast
      ring
    have hgeom : (r : ℝ) ^ (t : ℝ) * (u : ℝ) ^ (1 - (t : ℝ)) = (c + (x : ℝ)) * q := by
      simp only [r, u, scale, Real.mul_rpow (by positivity : 0 ≤ (c : ℝ) + x) (NNReal.coe_nonneg _)]
      calc _ = (((c : ℝ) + x) ^ (t : ℝ) * ((c : ℝ) + x) ^ (1 - (t : ℝ))) * q := by
                 dsimp [q]
                 ring
           _ = _ := by rw [← Real.rpow_add_of_nonneg (by positivity) t.2.1.le
                            (sub_nonneg.mpr t.2.2.le), show (t : ℝ) + (1 - (t : ℝ)) = 1 by ring,
                            Real.rpow_one]
    have h := hasSum_poissonMeasure_hellinger_exp r u t (a n) (c * ∑ k ∈ Finset.range n, a (k+1))
    have hstep := first_step (c * βA) βA (c * βH) βH t n x
    simp_rw [ih] at hstep
    rw [hstep.unique h, hgeom, Finset.sum_range_succ]
    apply congrArg exp
    change _ = (q * exp (a n) - b) * x + c * (_ + (q * exp (a n) - b))
    simp only [r, u, scale, b]
    ring

private theorem slope_strictAnti {q b : ℝ} (hq : 0 < q) (hqb : q < b) : StrictAnti (slope q b) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  induction n with
  | zero => simpa [slope] using sub_neg.mpr hqb
  | succ n ih => exact sub_lt_sub_right (mul_lt_mul_of_pos_left (exp_lt_exp.mpr ih) hq) b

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
  have hlt := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos t.2.1 (sub_pos.mpr t.2.2)
    βA.coe_nonneg βH.coe_nonneg (by ring)).2 (show (βA : ℝ) ≠ βH by exact_mod_cast hne)
  have hanti := slope_strictAnti (mul_pos (rpow_pos_of_pos (show 0 < (βA : ℝ) from hA) _)
    (rpow_pos_of_pos (show 0 < (βH : ℝ) from hH) _)) hlt
  have hdec := mul_lt_mul_of_pos_right (hanti (Nat.lt_succ_self n)) (show 0 < (x : ℝ) by positivity)
  have hneg := hanti (Nat.zero_lt_succ n)
  rw [heq, heq, exp_lt_exp, Finset.sum_range_succ, mul_add]
  exact add_lt_add_of_lt_of_le hdec (by
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (αA : ℝ) / βA by positivity)
      (le_of_lt (show _ < (0 : ℝ) from hneg))
    linarith)

end PoissonGaltonWatson
