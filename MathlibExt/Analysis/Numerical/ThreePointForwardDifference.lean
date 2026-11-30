/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import MathlibExt.Analysis.Polynomial.Lagrange
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-order one-sided difference quotient

For a positive step `h` and a real function that is `C³` on `[x, x + 2h]`, the derivative
of the three-node interpolant at `x` is the forward difference quotient with weights
`-3, 4, -1` divided by `2h`. The right derivative of the function at `x` equals this
quotient plus `h²/3` times the ordinary third derivative at an interior point.

## References

* Doron Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics,
  University of Maryland, January 4, 2021, §5.2, Example 5.2, p. 94, (5.12) and the
  equally spaced formula that follows it. <https://www.math.umd.edu/~dlevy/resources/notes.pdf>

The proof applies Rolle's theorem to a residual with a double zero at the left node,
without differentiating an interpolation remainder that contains an unspecified point.
-/

public section

open Filter Polynomial Set
open scoped ContDiff Polynomial Topology

namespace MetaMathlibExt

private theorem iteratedDeriv_eval_eq (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n p.eval = (Polynomial.derivative^[n] p).eval := by
  induction n with
  | zero => rw [iteratedDeriv_zero, Function.iterate_zero_apply]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext t
    exact Polynomial.deriv _

/-- **Second-order one-sided difference quotient.** Let `h > 0` and let `f : ℝ → ℝ` be `C³`
on `I = [x, x + 2h]`. The derivative at `x` of the Lagrange interpolant on the nodes
`x, x + h, x + 2h` is $D = (-3f(x) + 4f(x+h) - f(x+2h))/(2h)$. Moreover, the
right derivative of `f` at `x` (the derivative within `I`) is
$D + (h^2/3) f'''(\xi)$ for some strictly interior point $\xi \in (x, x+2h)$, where
$f'''(\xi)$ is the ordinary third derivative.

Source: Doron Levy, *Introduction to Numerical Analysis* (January 4, 2021), §5.2,
Example 5.2, p. 94, (5.12) specialized to equally spaced nodes. -/
theorem three_point_forward_difference {f : ℝ → ℝ} {x h : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 3 f (Icc x (x + 2 * h))) :
    let D := (-3 * f x + 4 * f (x + h) - f (x + 2 * h)) / (2 * h)
    deriv (Lagrange.evalInterpolant ![x, x + h, x + 2 * h] f) x = D ∧
    ∃ ξ ∈ Ioo x (x + 2 * h),
      derivWithin f (Icc x (x + 2 * h)) x = D + h ^ 2 / 3 * iteratedDeriv 3 f ξ := by
  let D := (-3 * f x + 4 * f (x + h) - f (x + 2 * h)) / (2 * h)
  change deriv (Lagrange.evalInterpolant _ f) x = D ∧ ∃ ξ ∈ Ioo x (x + 2 * h), _
  let nodes : Fin 3 → ℝ := ![x, x + h, x + 2 * h]
  have hleft : x < x + h := by linarith
  have hright : x + h < x + 2 * h := by linarith
  have hnodes : Function.Injective nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [nodes] at hij ⊢ <;> linarith
  let A := (f (x + 2 * h) - 2 * f (x + h) + f x) / (2 * h ^ 2)
  let z : ℝ[X] := X - C x
  let q : ℝ[X] := C (f x) + C D * z + C A * z ^ 2
  have hqdeg : q.degree < 3 := by
    dsimp [q, z]
    compute_degree!
  have hqnode (j : Fin 3) : q.eval (nodes j) = f (nodes j) := by
    fin_cases j <;> simp [q, z, nodes]
    all_goals dsimp [D, A]; field_simp [hh.ne']; ring
  have hqinterp : q = Lagrange.interpolate Finset.univ nodes (f ∘ nodes) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ hnodes.injOn
    · simpa using hqdeg
    · exact fun j _ ↦ hqnode j
  have hQ : Lagrange.evalInterpolant nodes f = q.eval := by
    funext t
    rw [hqinterp]
    simp [Lagrange.evalInterpolant, Lagrange.evalBasis, Lagrange.interpolate_apply,
      Function.comp_def, eval_finsetSum]
  have hq' : q.derivative.eval x = D := by
    simp [q, z, derivative_add, derivative_mul, derivative_sub, derivative_pow]
  refine ⟨?_, ?_⟩
  · change deriv (Lagrange.evalInterpolant nodes f) x = D
    rw [hQ, Polynomial.deriv, hq']
  -- Subtract a multiple of the nodal cubic so that the residual also has zero slope at `x`.
  let s := Icc x (x + 2 * h)
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (hleft.trans hright)
  have hx : x ∈ s := left_mem_Icc.mpr (hleft.trans hright).le
  let w := Lagrange.nodal Finset.univ nodes
  have hw' : w.derivative.eval x = 2 * h ^ 2 := by
    simp [w, Lagrange.nodal_eq, Fin.prod_univ_three, nodes, derivative_mul, derivative_sub]
    ring
  let c := (derivWithin f s x - D) / (2 * h ^ 2)
  have hc : derivWithin f s x = D + c * (2 * h ^ 2) := by
    dsimp [c]
    rw [div_mul_cancel₀ _ (by positivity)]
    ring
  let p := q + C c * w
  let g := f - p.eval
  have hp : ContDiff ℝ 3 p.eval := by
    have heval (t : ℝ) : aeval t p = p.eval t := congrFun (coe_aeval_eq_eval t) p
    simpa only [heval] using p.contDiff_aeval (𝕜 := ℝ) 3
  have hg : ContDiffOn ℝ 3 g s := hf.sub hp.contDiffOn
  have hg_node (j : Fin 3) : g (nodes j) = 0 := by
    have hwj : w.eval (nodes j) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ j)
    simp [g, p, hqnode, hwj]
  have hg₀ : g x = 0 := hg_node 0
  have hg₁ : g (x + h) = 0 := hg_node 1
  have hg₂ : g (x + 2 * h) = 0 := hg_node 2
  have hg' : iteratedDerivWithin 1 g s x = 0 := by
    have hf' : HasDerivWithinAt f (derivWithin f s x) s x :=
      ((hf.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
    have hp' := p.hasDerivWithinAt x s
    rw [iteratedDerivWithin_one, (hf'.sub hp').derivWithin (hu x hx)]
    simp [p, derivative_add, derivative_mul, hq', hw', hc]
  -- Each open gap is in the interior of `s`, even when an endpoint of the gap is on its boundary.
  have rolle {a b : ℝ} (ha : x ≤ a) (hb : b ≤ x + 2 * h) (hab : a < b) {k : ℕ} (hk : k < 3)
      (he : iteratedDerivWithin k g s a = iteratedDerivWithin k g s b) :
      ∃ t ∈ Ioo a b, iteratedDerivWithin (k + 1) g s t = 0 := by
    have hcont := hg.continuousOn_iteratedDerivWithin
      (show (k : ℕ∞ω) ≤ 3 by exact_mod_cast hk.le) hu
    have hdiff := hg.differentiableOn_iteratedDerivWithin
      (show (k : ℕ∞ω) < 3 by exact_mod_cast hk) hu
    refine exists_hasDerivAt_eq_zero hab (hcont.mono (Icc_subset_Icc ha hb)) he fun t ht ↦ ?_
    have hts := Icc_mem_nhds_iff.mpr ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    rw [iteratedDerivWithin_succ]
    exact (hdiff t (mem_of_mem_nhds hts)).hasDerivWithinAt.hasDerivAt hts
  obtain ⟨a, ha, hga⟩ := rolle le_rfl hright.le hleft (k := 0) (by norm_num) (by
    simp only [iteratedDerivWithin_zero, hg₀, hg₁])
  obtain ⟨b, hb, hgb⟩ := rolle hleft.le le_rfl hright (k := 0) (by norm_num) (by
    simp only [iteratedDerivWithin_zero, hg₁, hg₂])
  obtain ⟨u, hu', hgu⟩ := rolle le_rfl (ha.2.trans hright).le ha.1
    (by norm_num) (hg'.trans hga.symm)
  obtain ⟨v, hv, hgv⟩ := rolle ha.1.le hb.2.le (ha.2.trans hb.1)
    (by norm_num) (hga.trans hgb.symm)
  obtain ⟨ξ, hξ, hgξ⟩ := rolle hu'.1.le (hv.2.trans hb.2).le (hu'.2.trans hv.1)
    (by norm_num) (hgu.trans hgv.symm)
  have hξs : ξ ∈ Ioo x (x + 2 * h) := ⟨hu'.1.trans hξ.1, hξ.2.trans (hv.2.trans hb.2)⟩
  have hξnhds : s ∈ 𝓝 ξ := Icc_mem_nhds_iff.mpr hξs
  have hq3 : Polynomial.derivative^[3] q = 0 := iterate_derivative_eq_zero_of_degree_lt hqdeg
  have hw3 : Polynomial.derivative^[3] w = C 6 := by
    norm_num [w, Lagrange.nodal_eq, Fin.prod_univ_three, nodes, Function.iterate_succ_apply',
      derivative_mul, derivative_sub, derivative_add, C_ofNat]
  have hp3 : iteratedDeriv 3 p.eval ξ = 6 * c := by
    have hadd : Polynomial.derivative^[3] p = Polynomial.derivative^[3] q +
        Polynomial.derivative^[3] (C c * w) := by
      simp only [p, Function.iterate_succ_apply', Function.iterate_zero_apply, map_add]
    rw [iteratedDeriv_eval_eq, hadd, hq3, iterate_derivative_C_mul, hw3]
    simp [mul_comm]
  rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.contDiffAt hξnhds) (mem_of_mem_nhds hξnhds),
    iteratedDeriv_sub (hf.contDiffAt hξnhds) hp.contDiffAt, hp3] at hgξ
  refine ⟨ξ, hξs, ?_⟩
  change derivWithin f s x = D + h ^ 2 / 3 * iteratedDeriv 3 f ξ
  rw [hc, sub_eq_zero.mp hgξ]
  ring

end MetaMathlibExt
