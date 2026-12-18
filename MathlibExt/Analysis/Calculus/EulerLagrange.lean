/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
# Euler–Lagrange equation

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Analysis.EulerLagrange` — euler_lagrange_equation (manifest `manifests/problems/euler_lagrange_equation.toml`, rev 1, submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Analysis.EulerLagrangeWanted` namespace. Mathematical
statements are unchanged. Source: L. Euler (1744) and J.-L. Lagrange (1755). Listed as §44 in O. Knill, Some Fundamental Theorems in Mathematics (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
The present module also holds the statement `euler_lagrange_equation`, moved here from the
wanted library with its statement and documentation unchanged, and supplies its proof.
-/
module

public import Mathlib

/-!
# Euler–Lagrange equation

§44 of Oliver Knill's *Some Fundamental Theorems in Mathematics* (the additional
statement of the calculus-of-variations section). A sufficiently regular
stationary path `x` of the action `I(y) = ∫_a^b L(t, y(t), y'(t)) dt` satisfies
the Euler–Lagrange equation `∂L/∂x = (d/dt)(∂L/∂x')` pointwise on `(a, b)`.

mathlib has the fundamental lemma of the calculus of variations
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` and neighbours), but it
has no notion of a variational extremum of an action functional and no
Euler–Lagrange theorem (`grep -i 'euler.*lagrange'` in mathlib finds nothing in
the analytic sense). Here a path is a variational extremum when the first
variation of the action vanishes against every smooth compactly supported
perturbation, and the conclusion is the classical pointwise equation for `C²`
data.

## Main results

* `euler_lagrange_equation`: for `a < b`, a `C²` Lagrangian `L` and a `C²` variational extremum
  `x` of its action on `(a, b)`, the Euler–Lagrange equation holds at every point of `(a, b)`.

## Implementation notes

The proof is the classical one. Differentiating under the integral sign
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) gives the first variation
`∫_a^b (∂L/∂y · h + ∂L/∂v · h')` along a perturbation `h`. As `L` and `x` are `C²`, the function
`t ↦ ∂L/∂v (t, x(t), x'(t))` is `C¹`, so the second term integrates by parts on `[a, b]`, where
`h` vanishes at both ends. The fundamental lemma of the calculus of variations
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) then gives the equation almost
everywhere on `(a, b)`, and continuity gives it everywhere there.
-/

@[expose] public section

namespace MathlibExt.Analysis.EulerLagrangeWanted
namespace Analysis

open MeasureTheory Set
open scoped ContDiff

/-- **Partial derivative of the Lagrangian in position.** For a real function $L(t, y, v)$
of three real variables, a function $x : \mathbb{R} \to \mathbb{R}$ and a real number $t$, this
is the value $\frac{\partial L}{\partial y}(t, x(t), x'(t))$, the derivative at $y = x(t)$ of
the function $y \mapsto L(t, y, x'(t))$.

By convention, a derivative that does not exist is taken to be $0$, both for $x'(t)$ and for
the derivative in $y$. -/
noncomputable def lagrangianPartialX
    (L : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun y => L t y (deriv x t)) (x t)

/-- **Partial derivative of the Lagrangian in velocity.** For a real function $L(t, y, v)$
of three real variables, a function $x : \mathbb{R} \to \mathbb{R}$ and a real number $t$, this
is the value $\frac{\partial L}{\partial v}(t, x(t), x'(t))$, the derivative at $v = x'(t)$ of
the function $v \mapsto L(t, x(t), v)$.

By convention, a derivative that does not exist is taken to be $0$, both for $x'(t)$ and for
the derivative in $v$. -/
noncomputable def lagrangianPartialV
    (L : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun z => L t (x t) z) (deriv x t)

/-- **Variational extremum.** Let $a, b$ be real numbers and let $L(t, y, v)$
be a real function of three real variables. A function $x : \mathbb{R} \to \mathbb{R}$ is a
variational extremum of the action of $L$ on $(a, b)$ if $x$ is continuously differentiable and,
for every infinitely differentiable function $h : \mathbb{R} \to \mathbb{R}$ of compact support
whose closed support lies in the open interval $(a, b)$, the derivative at $\varepsilon = 0$ of
$$
\varepsilon \mapsto \int_{(a, b)}
L\big(t, x(t) + \varepsilon h(t), x'(t) + \varepsilon h'(t)\big)\,dt
$$
is $0$.

By convention, a derivative that does not exist is taken to be $0$, and so is the integral of a
function that is not integrable. -/
def IsVariationalExtremum
    (a b : ℝ) (L : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 x ∧
  ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
    tsupport h ⊆ Set.Ioo a b →
    deriv (fun ε : ℝ => ∫ t in Set.Ioo a b,
        L t (x t + ε * h t) (deriv x t + ε * deriv h t)) 0 = 0

-- The first variation of the action along a perturbation `h`, by differentiation under the
-- integral sign: the integrand's derivative in `ε` is the derivative of the uncurried Lagrangian
-- in the direction `(0, h t, h' t)`, bounded on `[-1, 1] × [a, b]` by continuity.
private theorem hasDerivAt_action_perturbation {a b : ℝ} {L : ℝ → ℝ → ℝ → ℝ} {x h : ℝ → ℝ}
    (hL : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => L p.1 p.2.1 p.2.2))
    (hx : ContDiff ℝ 1 x) (hh : ContDiff ℝ 1 h) :
    HasDerivAt (fun ε : ℝ => ∫ t in Ioo a b, L t (x t + ε * h t) (deriv x t + ε * deriv h t))
      (∫ t in Ioo a b, fderiv ℝ (fun p : ℝ × ℝ × ℝ => L p.1 p.2.1 p.2.2) (t, x t, deriv x t)
        (0, h t, deriv h t)) 0 := by
  set L' : ℝ × ℝ × ℝ → ℝ := fun p => L p.1 p.2.1 p.2.2 with hL'
  have hL'd : Differentiable ℝ L' := hL.differentiable one_ne_zero
  have hDL : Continuous (fderiv ℝ L') := hL.continuous_fderiv one_ne_zero
  have hdx : Continuous (deriv x) := hx.continuous_deriv le_rfl
  have hdh : Continuous (deriv h) := hh.continuous_deriv le_rfl
  -- the perturbed path and the derivative of the integrand in `ε`
  set γ : ℝ → ℝ → ℝ × ℝ × ℝ := fun ε t => (t, x t + ε * h t, deriv x t + ε * deriv h t)
    with hγ
  set F' : ℝ → ℝ → ℝ := fun ε t => fderiv ℝ L' (γ ε t) (0, h t, deriv h t) with hF'
  have hγc : Continuous fun q : ℝ × ℝ => γ q.1 q.2 := by
    simp only [hγ]
    fun_prop
  have hF'c : Continuous fun q : ℝ × ℝ => F' q.1 q.2 := by
    simp only [hF']
    exact (hDL.comp hγc).clm_apply (by fun_prop)
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Metric.closedBall (0 : ℝ) 1 ×ˢ Icc a b) hF'c.continuousOn
  have hFc : ∀ ε, Continuous fun t => L' (γ ε t) := fun ε =>
    hL'd.continuous.comp (hγc.comp (Continuous.prodMk continuous_const continuous_id))
  have hderiv : ∀ ε t, HasDerivAt (fun ε => L' (γ ε t)) (F' ε t) ε := by
    intro ε t
    have hpath : HasDerivAt (fun ε => γ ε t) ((0 : ℝ), h t, deriv h t) ε :=
      (hasDerivAt_const _ _).prodMk (((hasDerivAt_mul_const (h t)).const_add (x t)).prodMk
        ((hasDerivAt_mul_const (deriv h t)).const_add (deriv x t)))
    exact (hL'd (γ ε t)).hasFDerivAt.comp_hasDerivAt ε hpath
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo a b))
    (F := fun ε t => L' (γ ε t)) (F' := F') (x₀ := 0) (bound := fun _ => C)
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.Eventually.of_forall fun ε => (hFc ε).aestronglyMeasurable)
    (((hFc 0).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    ((hF'c.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun t ht ε hε =>
      hC (ε, t) ⟨Metric.ball_subset_closedBall hε, Ioo_subset_Icc_self ht⟩))
    (integrable_const C)
    (Filter.Eventually.of_forall fun t ε _ => hderiv ε t)
  refine key.2.congr_deriv ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [hF', hγ]

/- **Euler–Lagrange equation** (§44). On an interval `a < b`, every `C²`
variational extremum `x` of the action `I(y) = ∫_a^b L(t, y(t), y'(t)) dt`, with
`C²` Lagrangian `L`, satisfies the pointwise equation
`∂L/∂x (t, x(t), x'(t)) = (d/dt)(∂L/∂x' (t, x(t), x'(t)))` on `(a, b)`. -/
set_option linter.dupNamespace false in
/-- **Euler–Lagrange equation.** Let $a < b$ be real numbers, let $L(t, y, v)$ be a real function
of three real variables that is twice continuously differentiable on $\mathbb{R}^3$, and let
$x : \mathbb{R} \to \mathbb{R}$ be twice continuously differentiable. Write
$\partial L / \partial y$ and $\partial L / \partial v$ for the partial derivatives of $L$ in its
second and third arguments. If $x$ is a variational extremum of the action of $L$ on $(a, b)$,
then for every $t \in (a, b)$
$$
\frac{\partial L}{\partial y}(t, x(t), x'(t))
= \frac{d}{ds}\Big|_{s = t} \frac{\partial L}{\partial v}(s, x(s), x'(s)).
$$

Source: L. Euler (1744) and J.-L. Lagrange (1755). Listed as §44 in O. Knill, Some Fundamental
Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `euler_lagrange_equation`. -/
public theorem euler_lagrange_equation
    {a b : ℝ} (L : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (_hab : a < b)
    (_hL : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => L p.1 p.2.1 p.2.2))
    (_hx : ContDiff ℝ 2 x)
    (_hxe : IsVariationalExtremum a b L x) :
    ∀ t ∈ Set.Ioo a b,
      lagrangianPartialX L x t = deriv (lagrangianPartialV L x) t := by
  set L' : ℝ × ℝ × ℝ → ℝ := fun p => L p.1 p.2.1 p.2.2 with hL'
  have hL'd : Differentiable ℝ L' := _hL.differentiable two_ne_zero
  have hDL : ContDiff ℝ 1 (fderiv ℝ L') := _hL.fderiv_right (m := 1) le_rfl
  have hγ : ContDiff ℝ 1 fun t => (t, x t, deriv x t) :=
    contDiff_id.prodMk ((_hx.of_le one_le_two).prodMk (_hx.deriv' (n := 1)))
  -- the two partial derivatives along the path are derivatives of the uncurried Lagrangian in
  -- the directions `(0, 1, 0)` and `(0, 0, 1)`, by the chain rule
  have hPX : lagrangianPartialX L x = fun t => fderiv ℝ L' (t, x t, deriv x t) (0, 1, 0) := by
    funext t
    have hpath : HasDerivAt (fun y : ℝ => (t, y, deriv x t)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) (x t) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    exact ((hL'd _).hasFDerivAt.comp_hasDerivAt (x t) hpath).deriv
  have hPV : lagrangianPartialV L x = fun t => fderiv ℝ L' (t, x t, deriv x t) (0, 0, 1) := by
    funext t
    have hpath : HasDerivAt (fun z : ℝ => (t, x t, z)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) (deriv x t) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    exact ((hL'd _).hasFDerivAt.comp_hasDerivAt (deriv x t) hpath).deriv
  have hPXc : Continuous (lagrangianPartialX L x) := by
    rw [hPX]
    exact ((hDL.comp hγ).clm_apply contDiff_const).continuous
  have hPVd : ContDiff ℝ 1 (lagrangianPartialV L x) := by
    rw [hPV]
    exact (hDL.comp hγ).clm_apply contDiff_const
  set f : ℝ → ℝ := fun t => lagrangianPartialX L x t - deriv (lagrangianPartialV L x) t with hf
  have hfc : Continuous f := hPXc.sub (hPVd.continuous_deriv le_rfl)
  -- the first variation, with its velocity term integrated by parts on `[a, b]`, is the
  -- integral of `f` against the perturbation
  have hpair : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Ioo a b →
      ∫ t, h t • f t = 0 := by
    intro h hh hhc hhs
    have hh1 : ContDiff ℝ 1 h := hh.of_le (by exact_mod_cast le_top)
    have hdh : Continuous (deriv h) := hh1.continuous_deriv le_rfl
    have hvar := (hasDerivAt_action_perturbation (a := a) (b := b) (_hL.of_le one_le_two)
      (_hx.of_le one_le_two) hh1).deriv
    rw [_hxe.2 h hh hhc hhs, ← hL'] at hvar
    have hlin : ∀ t, fderiv ℝ L' (t, x t, deriv x t) (0, h t, deriv h t) =
        h t * lagrangianPartialX L x t + lagrangianPartialV L x t * deriv h t := by
      intro t
      have hv : ((0 : ℝ), h t, deriv h t) =
          h t • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + deriv h t • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hv, map_add, map_smul, map_smul, hPX, hPV, smul_eq_mul, smul_eq_mul,
        mul_comm (deriv h t)]
    have ha : h a = 0 := image_eq_zero_of_notMem_tsupport fun ha => (hhs ha).1.false
    have hb : h b = 0 := image_eq_zero_of_notMem_tsupport fun hb => (hhs hb).2.false
    have hIoo : ∀ φ : ℝ → ℝ, ∫ t in Ioo a b, φ t = ∫ t in a..b, φ t := fun φ =>
      (integral_Ioc_eq_integral_Ioo).symm.trans (intervalIntegral.integral_of_le _hab.le).symm
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (fun t _ => (hPVd.differentiable one_ne_zero t).hasDerivAt)
      (fun t _ => (hh1.differentiable one_ne_zero t).hasDerivAt)
      ((hPVd.continuous_deriv le_rfl).intervalIntegrable _ _) (hdh.intervalIntegrable _ _)
    rw [ha, hb, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
    have hint1 : IntervalIntegrable (fun t => h t * lagrangianPartialX L x t) volume a b :=
      (hh1.continuous.mul hPXc).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t => lagrangianPartialV L x t * deriv h t) volume a b :=
      (hPVd.continuous.mul hdh).intervalIntegrable _ _
    have hint3 : IntervalIntegrable (fun t => deriv (lagrangianPartialV L x) t * h t) volume a b :=
      ((hPVd.continuous_deriv le_rfl).mul hh1.continuous).intervalIntegrable _ _
    simp_rw [hlin] at hvar
    rw [hIoo, intervalIntegral.integral_add hint1 hint2, hibp] at hvar
    have hzero : ∀ t ∉ Ioo a b, h t • f t = 0 := fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => ht (hhs h'), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hIoo]
    simp_rw [hf, smul_eq_mul, mul_sub]
    rw [intervalIntegral.integral_sub hint1 (by simpa only [mul_comm] using hint3)]
    simp_rw [mul_comm (h _) (deriv (lagrangianPartialV L x) _)]
    linarith
  -- the fundamental lemma of the calculus of variations, and continuity of `f`
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hfc.continuousOn.locallyIntegrableOn measurableSet_Ioo) hpair
  have heq := Measure.eqOn_open_of_ae_eq (μ := volume) (g := fun _ => (0 : ℝ))
    ((ae_restrict_iff' measurableSet_Ioo).2 hae) isOpen_Ioo hfc.continuousOn continuousOn_const
  exact fun t ht => sub_eq_zero.1 (heq ht)

end Analysis

end MathlibExt.Analysis.EulerLagrangeWanted
