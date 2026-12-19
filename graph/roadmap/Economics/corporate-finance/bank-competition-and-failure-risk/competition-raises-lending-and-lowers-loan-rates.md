# Bank competition raises lending and lowers loan rates

In the [Cournot loan market with correlated loan defaults](loan-market-with-correlated-defaults.md), assume that $h$ is twice continuously differentiable with $h' < 0$ and $h'' < 0$, and that the equation

$$
\frac{L}{n}\,h'(L) + h(L) = 0
$$

has a solution $L > 0$ for each number of banks $n$ considered. Then this solution is unique, and the profile in which each bank lends $L/n$ is the unique symmetric Cournot equilibrium.

Treating the number of banks $n$ as a continuous parameter, an increase in $n$ increases equilibrium aggregate lending and lowers the equilibrium loan rate, since $r'(L) < 0$:

$$
\frac{dL}{dn} = -\frac{h(L)}{L\,h''(L) + (n + 1)\,h'(L)} > 0, \qquad \frac{dr}{dn} = r'(L)\,\frac{dL}{dn} < 0.
$$

## Depends on

- [Cournot loan market with correlated loan defaults](loan-market-with-correlated-defaults.md)

## Proof depends on

- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

The left side of the first-order condition has derivative $\tfrac1n(h' + L h'') + h' < 0$ in $L$, so it has at most one zero; each bank's payoff $l_j h(L)$ is concave in its own loans, since its second derivative $2h' + l_j h''$ is negative, so the first-order condition characterizes the symmetric equilibrium. The implicit function theorem then gives $dL/dn$ by differentiating the first-order condition in $n$, and its sign follows from $h' < 0$ and $h'' < 0$.

## Sources

- D. Martinez-Miera and R. Repullo, "Does Competition Reduce the Risk of Bank Failure?", *Review of Financial Studies* 23(10):3638–3664, 2010, [doi:10.1093/rfs/hhq057](https://doi.org/10.1093/rfs/hhq057), Section 2, equation (12) and Proposition 1 with its proof.
