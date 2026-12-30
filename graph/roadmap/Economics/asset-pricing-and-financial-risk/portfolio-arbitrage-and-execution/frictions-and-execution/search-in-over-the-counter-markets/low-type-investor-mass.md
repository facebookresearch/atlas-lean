# Exponential convergence of the low-type investor mass

Let $\mu$ solve the [investor-type mass dynamics](investor-type-mass-dynamics.md) with switching rates $\lambda_u,\lambda_d>0$. Allow any meeting rates $\lambda,\rho\ge 0$ and supply $s\in[0,1]$. Write $w=\mu_{lo}+\mu_{ln}$ for the total mass of low-type investors, $k=\lambda_u+\lambda_d$ and $w_*=\lambda_d/k$.

For every $t\ge 0$, taking the derivative from the right at zero,

$$
\dot w(t)=\lambda_d-kw(t),\qquad
w(t)=w_*+\bigl(w(0)-w_*\bigr)e^{-kt}.
$$

Thus $w(t)$ converges to $w_*$ uniformly over all such solutions with the same switching rates: $|w(t)-w_*|\le e^{-kt}$.

## Depends on

- [Investor-type masses in an over-the-counter market with search](investor-type-mass-dynamics.md)

## Proof depends on

- [Scalar exponential solution](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/scalar-exp-solution.md)
- [Uniqueness for scalar linear equations through an integrating factor](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md)
- [Exponential decay to zero](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/tendsto-zero-of-decay.md)

## Sources

- ATLAS, `library/Domains/Economics/Finance/OverTheCounterSearch.lean`, `Parameters` and `IsInvestorTypeMasses` (lines 42–47 and 86–96), for the parameter ranges, mass constraints and differential equations only. The marginal equation, solution and uniform bound are derived here.
