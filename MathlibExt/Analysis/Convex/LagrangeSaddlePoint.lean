/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.LagrangeDualityBounds
public import Mathlib.Order.SaddlePoint
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.Linarith

/-!
# Saddle points of the Lagrangian

For a real-valued objective on an arbitrary domain and finitely many real-valued inequality
constraints, a pair consisting of a point in the domain and a nonnegative multiplier is a saddle
point of the Lagrangian exactly when both are optimal and their optimal values agree and are
finite. Neither convexity nor any vector space structure on the domain type is needed.

## References

* Stephen Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  §5.4.2, pp. 238–239 (saddle-point interpretation), specialized to inequality constraints.
  https://web.stanford.edu/~boyd/cvxbook/
-/

namespace MathlibExt.Analysis.Convex.LagrangeDuality

/-- **Saddle points are primal–dual optima with equal values.** Let $D$ be any subset of
an arbitrary type, $f_0$ a real-valued objective, and $f_i$ a finite family of real-valued
inequality constraints (possibly empty). For $x\in D$ and a componentwise nonnegative multiplier
$\mu$, the saddle inequalities $L(x,\eta)\le L(x,\mu)\le L(z,\mu)$ for all $z\in D$ and
$\eta\ge 0$ hold exactly when $f_i(x)\le 0$ for every $i$, $p^\star=f_0(x)$, $g(\mu)=d^\star$,
and $d^\star=p^\star$. These equalities are in the extended reals, and the common value is finite
because it is the real number $f_0(x)$. No convexity is assumed.

Source: Stephen Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press,
2004, §5.4.2, pp. 238–239, for problems without equality constraints. -/
public theorem lagrangian_saddle_iff_optimal_and_value_eq {E ι : Type*} [Fintype ι]
    {D : Set E} {f₀ : E → ℝ} {f : ι → E → ℝ} {x : E} {μ : ι → ℝ} (hxD : x ∈ D) (hμ : 0 ≤ μ) :
    IsSaddlePointOn D {η | 0 ≤ η} (lagrangian f₀ f) x μ ↔
      (∀ i, f i x ≤ 0) ∧ primalValue D f₀ f = (f₀ x : EReal) ∧
        dualFunction D f₀ f μ = dualValue D f₀ f ∧ dualValue D f₀ f = primalValue D f₀ f := by
  constructor
  · intro hs
    have hfeas : ∀ i, f i x ≤ 0 := by
      classical
      intro i
      by_contra! hi
      obtain ⟨t, ht⟩ := exists_gt (max 0 ((lagrangian f₀ f x μ - f₀ x) / f i x))
      have h := hs x hxD (Pi.single i t) (Pi.single_nonneg.2 ((le_max_left _ _).trans ht.le))
      rw [lagrangian_single] at h
      have hlt := (div_lt_iff₀ hi).1 ((le_max_right _ _).trans_lt ht)
      linarith
    have hzero : lagrangian f₀ f x 0 = f₀ x := by simp [lagrangian]
    have h₀ : (0 : ι → ℝ) ≤ 0 := le_rfl
    have hL : lagrangian f₀ f x μ = f₀ x :=
      le_antisymm (lagrangian_le_of_feasible hμ hfeas) (hzero ▸ hs x hxD 0 h₀)
    have hg : dualFunction D f₀ f μ = (f₀ x : EReal) := by
      refine le_antisymm (dualFunction_le_of_feasible hμ hxD hfeas) (le_dualFunction_iff.2 ?_)
      intro z hz
      exact EReal.coe_le_coe_iff.2 (hL ▸ hs z hz μ hμ)
    have hgd : dualFunction D f₀ f μ ≤ dualValue D f₀ f := le_dualValue hμ
    have hdp := dualValue_le_primalValue D f₀ f
    have hpg : primalValue D f₀ f ≤ dualFunction D f₀ f μ :=
      hg.symm ▸ primalValue_le_of_feasible hxD hfeas
    exact ⟨hfeas, (le_antisymm hpg (hgd.trans hdp)).trans hg,
      le_antisymm hgd (hdp.trans hpg), le_antisymm hdp (hpg.trans hgd)⟩
  · rintro ⟨hfeas, hp, hd, hgap⟩
    have hg := hd.trans (hgap.trans hp)
    have hbound (z : E) (hz : z ∈ D) : f₀ x ≤ lagrangian f₀ f z μ := by
      apply EReal.coe_le_coe_iff.1
      exact le_dualFunction_iff.1 hg.ge z hz
    intro z hz η hη
    exact (lagrangian_le_of_feasible hη hfeas).trans (hbound z hz)

end MathlibExt.Analysis.Convex.LagrangeDuality
