# Anguelova-Karlsson-Jirstrand theorem: minimal output sets for identifiability are computable from the observability-identifiability rank

Whether a set of measured outputs identifies the parameters of a rational ODE model is decided by generic ranks of its Lie-derivative matrix, and all minimal such output sets can be computed.

Let $x'=f(x,\theta)$ be a rational model with states $x\in\mathbb R^n$ and parameters $\theta\in\mathbb R^p$ appended as constant states, augmented state $z=(x,\theta)$. For a set $Y$ of rational output functions let $\mathcal O_Y(z)$ be the Jacobian with respect to $z$ of the outputs in $Y$ and their Lie derivatives along the augmented vector field up to order $n+p-1$, and let $\mathcal O_Y^{x}(z)$ be its submatrix of columns corresponding to $x$. Ranks are generic ranks, attained outside a proper algebraic subset.

**Theorem (Anguelova, Karlsson and Jirstrand, 2012).** Under the hypotheses above, the parameters are locally identifiable from $Y$ if and only if the parameter columns add $p$ to the rank of the state columns; states and parameters are jointly locally observable and identifiable if and only if $\mathcal O_Y$ has full rank $n+p$; both ranks are monotone in $Y$, and the minimal output sets with the required property are computed by the source's algorithm:

$$
\theta\ \text{locally identifiable from}\ Y\iff\operatorname{rank}\mathcal O_Y=\operatorname{rank}\mathcal O_Y^{x}+p .
$$

Full rank $n+p$ is sufficient but not necessary for parameter identifiability: in $x_1'=\theta$, $x_2'=0$, $y=x_1$ the parameter is identified while the invisible state $x_2$ makes the rank $2$; there the state columns have rank $1$ and the criterion holds. Taking the parameter columns alone, without comparison with the state columns, does not control confounding with unobserved states.

## Depends on

None.

## Proof depends on

- [Hermann–Krener nonlinear observability rank condition](../../../../Physics/classical-mechanics/robot-estimation-and-slam/hermann-krener-nonlinear-observability-rank-condition.md)
- [Constant rank theorem](../../../../Analysis/calculus-in-normed-spaces/constant-rank-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Observability-identifiability matrix from Lie derivatives of candidate outputs (Hermann-Krener rank condition).
2. Generic ranks, their monotonicity in the output set, and the constant rank theorem.
3. Parameter-only criterion relative to state columns and the joint full-rank criterion.
4. Algorithm enumerating minimal output sets.

## Sources

- [M. Anguelova, J. Karlsson and M. Jirstrand, *Minimal output sets for identifiability*, Mathematical Biosciences 239(1) (2012), 139-153.](https://doi.org/10.1016/j.mbs.2012.04.005)
