/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.EReal.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.StatisticalMechanics.IsingPerceptronOverlapPaths

def OverlapPath :=
  {q : ℝ →ₘ[volume.restrict (Set.Ioo 0 1)] ℝ //
    ∃ r : ℝ → ℝ, MonotoneOn r (Set.Ioo 0 1) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, r u ∈ Set.Icc (0 : ℝ) 1) ∧
      (q : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] r}

structure FieldSteps where
  count : ℕ
  count_pos : 0 < count
  cuts : Fin (count + 1) → ℝ
  cuts_strictMono : StrictMono cuts
  cuts_zero : cuts 0 = 0
  cuts_one : cuts (Fin.last count) = 1
  heights : Fin count → ℝ
  heights_nonneg : ∀ i, 0 ≤ heights i
  heights_monotone : Monotone heights

def composeTransforms (T : ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (steps : List (ℝ × ℝ)) (f : ℝ → ℝ) : ℝ → ℝ :=
  steps.foldr (fun sd U => T sd.1 sd.2 U) f

noncomputable def patternApproximation (T : ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (v : ℤ → ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  composeTransforms T ((List.range (k + 1)).map fun i =>
    (v (i : ℤ) - v ((i : ℤ) - 1), (i : ℝ) / (k : ℝ))) f 0

noncomputable def heightAt (h : FieldSteps) (i : ℕ) : ℝ :=
  if hi : i < h.count then h.heights ⟨i, hi⟩ else 0

noncomputable def fieldComposition (T : ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (h : FieldSteps) : ℝ :=
  composeTransforms T ((List.finRange h.count).map fun (i : Fin h.count) =>
    (heightAt h i - (if i.val = 0 then 0 else heightAt h (i.val - 1)),
      h.cuts i.castSucc))
    (fun x => Real.log (Real.cosh x) - heightAt h (h.count - 1) / 2) 0

structure IsingPerceptronFunctionals where
  transform : ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  transform_positive : ∀ (s d : ℝ) (U : ℝ → ℝ) (x : ℝ), 0 < d →
    transform s d U x = d⁻¹ * Real.log
      (∫ z, Real.exp (d * U (x + Real.sqrt s * z)) ∂gaussianReal 0 1)
  transform_zero : ∀ (s : ℝ) (U : ℝ → ℝ) (x : ℝ),
    transform s 0 U x = ∫ z, U (x + Real.sqrt s * z) ∂gaussianReal 0 1
  levels : OverlapPath → ℕ+ → ℤ → ℝ
  levels_neg_one : ∀ (q : OverlapPath) (k : ℕ+), levels q k (-1) = 0
  levels_last : ∀ (q : OverlapPath) (k : ℕ+), levels q k (k : ℕ) = 1
  levels_cell : ∀ (q : OverlapPath) (k : ℕ+) (i : Fin (k : ℕ)),
    levels q k (i : ℕ) = (k : ℝ) *
      ∫ u in Set.Ioo ((i : ℝ) / (k : ℝ)) (((i : ℝ) + 1) / (k : ℝ)), q.val u
  pattern : (ℝ → ℝ) → OverlapPath → ℝ
  pattern_limit : ∀ (f : ℝ → ℝ) (q : OverlapPath),
    pattern f q = Filter.limUnder Filter.atTop (fun n : ℕ =>
      patternApproximation transform (levels q ⟨n + 1, Nat.succ_pos n⟩) (n + 1) f)
  fieldValue : FieldSteps → ℝ
  fieldValue_eq : ∀ h : FieldSteps, fieldValue h = fieldComposition transform h
  stepFunction : FieldSteps → ℝ → ℝ
  stepFunction_cell : ∀ (h : FieldSteps) (i : Fin h.count) (u : ℝ),
    u ∈ Set.Ioo (h.cuts i.castSucc) (h.cuts i.succ) → stepFunction h u = h.heights i
  stepFunction_cut : ∀ (h : FieldSteps) (i : Fin (h.count + 1)),
    stepFunction h (h.cuts i) = 0
  entropy : OverlapPath → EReal
  entropy_supremum : ∀ q : OverlapPath,
    entropy q = sSup (Set.range fun h : FieldSteps =>
      ((fieldValue h + (1 / 2 : ℝ) *
        ∫ u in Set.Ioo (0 : ℝ) 1, stepFunction h u * q.val u : ℝ) : EReal))

/-- The Ising perceptron overlap-path and field-step functionals, specified by these equations.
For real `s`, `d`, `x` and `U : ℝ → ℝ`, with `Z ∼ N(0,1)` represented by `gaussianReal 0 1`,
`T_{s,d} U(x) = d⁻¹ log 𝔼 exp(d U(x + √s Z))` for `d > 0`, and
`T_{s,0} U(x) = 𝔼 U(x + √s Z)`; negative `d` is unspecified. Integrals, logarithms, square roots
and division use Mathlib's total operations, without integrability assumptions.

An overlap path `q` is a Lebesgue almost-everywhere class on `(0,1)` with a nondecreasing
representative valued in `[0,1]`. For positive `k`, its levels satisfy `v_{-1} = 0`, `v_k = 1`
and `v_i = k ∫_{(i/k,(i+1)/k)} q(u) du` for `0 ≤ i < k`; other integer indices are unspecified.
Composition satisfies `composeTransforms T [] f = f` and
`composeTransforms T ((s,d) :: steps) f = T s d (composeTransforms T steps f)`.
Thus `patternApproximation T v k f = (T_{v_0-v_{-1},0/k} ∘ ⋯ ∘ T_{v_k-v_{k-1},k/k}) f (0)`,
with index `0` outermost. This helper accepts `k = 0` using total real division, while
`P(f,q) = Filter.limUnder Filter.atTop (fun n => patternApproximation T v (n+1) f)`, where `v`
uses the levels for `k = n+1`; no convergence is asserted, and absence of a limit gives an
unspecified default value.

A field step datum has `m ≥ 1`, cuts `0 = t_0 < ⋯ < t_m = 1`, and one height per open cell with
`0 ≤ h_0 ≤ ⋯ ≤ h_{m-1}`. `heightAt h i = h_i` for `i < m` and `0` otherwise. With `h_{-1} = 0`,
`L(h) = (T_{h_0,0} ∘ T_{h_1-h_0,t_1} ∘ ⋯ ∘ T_{h_{m-1}-h_{m-2},t_{m-1}})
(fun x => log cosh x - h_{m-1}/2) (0)`, with the first transform outermost; this is
`fieldValue h = fieldComposition T h`. The step function is `h(u) = h_i` on `(t_i,t_{i+1})`
and `0` at every cut, with values outside `[0,1]` unspecified. The entropy is
`S(q) = sup_h [L(h) + ½∫_{(0,1)} h(u) q(u) du]`, the `EReal` `sSup` of these real objective
values, with the supremum over all such finite field step data.

Source: [Pinned model definitions, lines 11–84][source].

[source]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/IsingFiniteness.lean#L11-L84 -/
def_wanted isingPerceptronOverlapPathsAndFieldSteps : IsingPerceptronFunctionals

end WantedExt.StatisticalMechanics.IsingPerceptronOverlapPaths
