# Lower bound on the number of positive steady states of the n-site futile cycle

Let $n \ge 1$, and consider the $n$-site sequential distributive phosphorylation–dephosphorylation cycle with mass-action kinetics, its $6n$ [rate constants](futile-cycle-steady-states/rates.md) $\kappa$ and, for totals $\mathcal C = (E_{tot}, F_{tot}, S_{tot})$ of kinase, phosphatase and substrate, its set of [positive steady states with totals $\mathcal C$](futile-cycle-steady-states/positive-steady-states.md). For all positive $S_{tot}$ and $\gamma$ there are $\varepsilon_0 > 0$ and positive rate constants $\kappa$ such that for all positive $E_{tot}$, $F_{tot}$ with $F_{tot} = E_{tot}/\gamma < \varepsilon_0 S_{tot}/\gamma$, the cycle with rate constants $\kappa$ has at least $n + 1$ positive steady states with totals $\mathcal C$ when $n$ is even, and at least $n$ when $n$ is odd.

## Remarks

Wang and Sontag (Theorem 1) prove it by reducing the steady states to the positive roots of one polynomial in one variable and perturbing from enzyme totals $0$; for $n = 2$ it gives three positive steady states, the [upper bound $2n - 1$](at-most-2n-1-steady-states-in-the-n-site-futile-cycle.md). The perturbation step uses the implicit function theorem at each simple root of the limiting polynomial. The source writes $\kappa \in \mathbb R_+^{6n-6}$; it lists $6n$ constants (six groups of $n$), so $6n$ is meant (our note).

## Depends on

- [Rates](futile-cycle-steady-states/rates.md)
- [Positive Steady States](futile-cycle-steady-states/positive-steady-states.md)

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Sources

- L. Wang and E. D. Sontag, On the number of steady states in a multiple futile cycle, J. Math. Biol. 57 (2008), 29–52, Theorem 1; theorem and equation numbers as in the arXiv version, arXiv:0704.0036v2. <https://arxiv.org/abs/0704.0036>
