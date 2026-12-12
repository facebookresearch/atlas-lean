/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Finset Set
open scoped NNReal ENNReal

/-- **Optimal scalar shrinkage on the Euclidean unit ball.**
Observe a $d$-dimensional Gaussian location vector with unknown mean $t$ of norm at most one
and independent coordinate noises of common variance $v>0$, where $d\ge1$. For the estimate
$cX$, the worst expected squared Euclidean error is $(1-c)^2+c^2dv$. Its unique minimizing
multiplier is $1/(1+dv)$, yielding worst risk $dv/(1+dv)$. For the average of $n$ unit-noise
observations this value is $d/(n+d)$. Optimality here is among scalar linear shrinkage rules.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §30.4, Theorem 30.4, p. 592, uses the multiplier $1/(1+d/n)$ to bound
minimax risk above by $d/(n+d)$ for noise variance $1/n$. This formalization computes the exact
worst risk of every scalar multiplier at any variance $v>0$ and proves which multiplier
minimizes it among those rules.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bounded_location_shrinkage (d : ℕ) [NeZero d] (v : ℝ≥0) (hv : 0 < v) :
    let μ := Measure.pi (fun _ : Fin d => gaussianReal 0 v)
    let risk := fun (c : ℝ) (t : Fin d → ℝ) => ∫ z, ∑ i, (c * (t i + z i) - t i) ^ 2 ∂μ
    let b := (d : ℝ) * (v : ℝ)
    let worst := fun c : ℝ => (1 - c) ^ 2 + c ^ 2 * b
    (∀ c, IsGreatest {x | ∃ t, (∑ i, (t i) ^ 2) ≤ 1 ∧ x = risk c t} (worst c)) ∧
      ∀ c, worst c = b / (1 + b) + (1 + b) * (c - 1 / (1 + b)) ^ 2 := by
  classical
  intro μ risk b worst
  let G := gaussianReal 0 v
  have mom : (∫ z : ℝ, z^2 ∂G) = v := by
    have e := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := v) 2)
    rw [variance_id_gaussianReal] at e; simpa [G,id_eq,integral_id_gaussianReal] using e.symm
  have zi : Integrable (fun z : ℝ => z) G :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable (by norm_num)
  have z2 : Integrable (fun z : ℝ => z^2) G :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have pull i : HasLaw (fun z : Fin d → ℝ => z i) G μ :=
    (measurePreserving_eval (fun _ : Fin d => G) i).hasLaw
  have calcRisk c t : risk c t = (1-c)^2*(∑ i, (t i)^2)+c^2*b := by
    let f := fun (i : Fin d) (z : ℝ) => (c*(t i+z)-t i)^2
    have fi i : Integrable (f i) G := by
      have h : MemLp (fun z : ℝ => c*(t i+z)-t i) 2 G :=
        ((memLp_const (t i)).add (memLp_id_gaussianReal _)).const_mul c |>.sub (memLp_const _)
      exact h.integrable_sq
    have row i : (∫ z, f i z ∂G) = (1-c)^2*(t i)^2+c^2*v := by
      have e z : f i z = (1-c)^2*(t i)^2 + (2*c*(c-1)*t i)*z + c^2*z^2 := by dsimp [f]; ring
      have ii : Integrable (fun z => (1-c)^2*(t i)^2+(2*c*(c-1)*t i)*z) G :=
        (integrable_const _).add (zi.const_mul _)
      simp_rw [e]
      rw [integral_add ii (z2.const_mul _),integral_add (integrable_const _) (zi.const_mul _),
        integral_const_mul (2*c*(c-1)*t i),integral_const_mul (c^2),mom,integral_const]
      simp [G,integral_id_gaussianReal]
    have ii i : Integrable (fun z => f i (z i)) μ := (pull i).integrable_comp (fi i)
    change (∫ z, ∑ i, f i (z i) ∂μ) = _; rw [integral_finsetSum _ (fun i _ => ii i)]
    have integral i : (∫ z, f i (z i) ∂μ) = _ := (pull i).integral_comp (fi i).aestronglyMeasurable
    change (∑ i, ∫ z, f i (z i) ∂μ) = _; simp_rw [integral,row,sum_add_distrib,← mul_sum]; simp [b]
  constructor
  · intro c; let e := fun i : Fin d => if i=0 then (1:ℝ) else 0
    have unit : ∑ i, (e i)^2 = 1 := by simp [e,ite_pow]
    refine ⟨⟨e,unit.le,by rw [calcRisk,unit,mul_one]⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩; rw [calcRisk]; dsimp only [worst]
    nlinarith [mul_nonneg (sq_nonneg (1-c)) (sub_nonneg.mpr ht)]
  · intro c; have vb : 0 < b := mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (by exact_mod_cast hv)
    have pos : 0<1+b := by linarith
    dsimp only [worst]; field_simp [pos.ne']; ring

end InformationTheory
