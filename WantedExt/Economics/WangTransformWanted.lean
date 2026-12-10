/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Wang transform

Let $\Phi$ be the standard normal distribution function. For a random variable with
distribution function $F$ and a parameter $\lambda \in \mathbb R$, the market price of risk,
the Wang transform is the distribution function

$F^*(x) = \Phi(\Phi^{-1}(F(x)) + \lambda)$,

with the conventions $\Phi^{-1}(0) = -\infty$, $\Phi^{-1}(1) = +\infty$,
$\Phi(-\infty) = 0$ and $\Phi(+\infty) = 1$, so that $F^*(x) = 0$ where $F(x) = 0$
and $F^*(x) = 1$ where $F(x) = 1$; and, for a discount factor $D$ (the time-zero
price of a unit payable at horizon $T$), the risk-adjusted value of an asset with
distribution $F$ at horizon $T$ is $D$ times the mean under $F^*$, when that mean
is finite. For a liability with loss variable $X$ and survival function
$S(x) = 1 - F(x)$ the transform is applied in the form
$S^*(x) = \Phi(\Phi^{-1}(S(x)) + \lambda)$.

Sources:
- S. S. Wang, "A universal framework for pricing financial and insurance risks",
  _ASTIN Bulletin_ 32(2):213–234, 2002, https://doi.org/10.2143/AST.32.2.1027,
  equations (1)–(2). On printed p. 216 the author attributes the transform to his
  earlier paper, S. S. Wang, _Journal of Risk and Insurance_ 67(1):15–36, 2000.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BerryEsseenModel
public import MathlibExt.Probability.HellySelection

@[expose] public section

namespace MathlibExt.Economics.WangTransformWanted

/-- **Wang transform of a distribution function, its liability survival form, and the
risk-adjusted asset value.** Let $\Phi$ be the standard normal distribution function
(`BerryEsseenModel.normalCDF`). For a distribution function $F$ and a market price of
risk $\lambda \in \mathbb{R}$, the Wang transform is the distribution function $F^*$ with
$F^*(x) = \Phi(\Phi^{-1}(F(x)) + \lambda)$, where the normal quantile $\Phi^{-1}$ carries
the conventions $\Phi^{-1}(0) = -\infty$, $\Phi^{-1}(1) = +\infty$, $\Phi(-\infty) = 0$
and $\Phi(+\infty) = 1$, so that $F^*(x) = 0$ where $F(x) = 0$ and $F^*(x) = 1$ where
$F(x) = 1$. In Lean, $\Phi^{-1}$ is captured by its graph: $F^*(x) = \Phi(y + \lambda)$
whenever $\Phi(y) = F(x)$ for a real $y$; since $\Phi$ takes values in $(0, 1)$ on
$\mathbb{R}$, this is vacuous at the boundaries, where the explicit $0$/$1$ clauses apply.
For a liability with loss variable $X$ and survival function $S(x) = 1 - F(x)$, the
transform is $S^*(x) = \Phi(\Phi^{-1}(S(x)) + \lambda)$ with the same conventions, so
$S^*(x) = 0$ where $S(x) = 0$ and $S^*(x) = 1$ where $S(x) = 1$. The declaration returns
the triple $(F^*, S^*, v)$, with $F$ the law of the asset value, resp. of $X$. The third
component $v$ is the risk-adjusted value at horizon $T$: for a discount factor $D$, the
time-zero price of a unit payable at horizon $T$, when the mean under $F^*$ is finite
(the identity is integrable for $F^*$'s measure), $v(D) = D$ times the mean under $F^*$.
The source (printed p. 216) says only that the mean under $F^*$ "can be further discounted
to time zero, using the risk-free interest rate"; the declaration stays neutral to the
compounding rule by taking the discount factor as a binder.

Source: S. S. Wang, "A universal framework for pricing financial and insurance risks",
_ASTIN Bulletin_ 32(2):213–234, 2002, https://doi.org/10.2143/AST.32.2.1027,
equations (1)–(2). On printed p. 216 the author attributes the transform to his earlier
paper, S. S. Wang, _Journal of Risk and Insurance_ 67(1):15–36, 2000. -/
def_wanted wangTransform (F : StieltjesFunction ℝ)
    (hF : ProbabilityTheory.IsDistributionFunction F) (lam : ℝ) :
    { p : StieltjesFunction ℝ × (ℝ → ℝ) × (ℝ → ℝ) //
      ProbabilityTheory.IsDistributionFunction p.1 ∧
      (∀ x : ℝ, F x = 0 → p.1 x = 0) ∧
      (∀ x : ℝ, F x = 1 → p.1 x = 1) ∧
      (∀ x y : ℝ, BerryEsseenModel.normalCDF y = F x →
        p.1 x = BerryEsseenModel.normalCDF (y + lam)) ∧
      (∀ x : ℝ, 1 - F x = 0 → p.2.1 x = 0) ∧
      (∀ x : ℝ, 1 - F x = 1 → p.2.1 x = 1) ∧
      (∀ x y : ℝ, BerryEsseenModel.normalCDF y = 1 - F x →
        p.2.1 x = BerryEsseenModel.normalCDF (y + lam)) ∧
      (∀ D : ℝ, MeasureTheory.Integrable (fun x => x) p.1.measure →
        p.2.2 D = D *
          MeasureTheory.integral p.1.measure (fun x => x)) }

end MathlibExt.Economics.WangTransformWanted
