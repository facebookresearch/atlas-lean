# Pouchol-Clairambault-Lorz-Trelat theorem on concentration of phenotype-structured healthy and cancer cells under constant chemotherapy

For phenotype-structured healthy and cancer cells under constant cytotoxic and cytostatic doses, whenever the total masses converge to positive limits the densities concentrate as Dirac masses at the unique maximizers of explicit fitness functions.

Let $x \in [0, 1]$ be a resistance phenotype and $n_H(t, x), n_C(t, x) \ge 0$ the densities of healthy and cancer cells, solving $\partial_tn_K = \left( \frac{r_K(x)}{1 + \alpha_Ku_2} - d_K(x) - \rho_K(t) - \mu_K(x)u_1 \right)n_K$ for $K \in \{H, C\}$, where $\rho_K(t)$ are the nonlocal competition terms of the source (nonnegative linear combinations of the total masses $\int n_H$ and $\int n_C$), $u_1, u_2 \ge 0$ are constant cytotoxic and cytostatic doses, $\alpha_K \ge 0$, the rate functions are continuous on $[0, 1]$ with $r_K > 0$, and the initial densities are continuous and positive on $[0, 1]$. Let $\phi_K(x) = \frac{r_K(x)}{1 + \alpha_Ku_2} - d_K(x) - \mu_K(x)u_1$.

**Theorem (Pouchol–Clairambault–Lorz–Trélat 2018).** Under the hypotheses above, assume that the total masses converge, $\int_0^1 n_K(t, x)\,dx \to \rho_K^\infty > 0$ for $K \in \{H, C\}$ (the source gives sufficient conditions on the rates and doses), and that each $\phi_K$ attains its maximum on $[0, 1]$ at a unique point $x_K$. Then, in the sense of weak-star convergence of measures on $[0, 1]$,

$$
n_K(t, \cdot)\,dx \ \rightharpoonup\ \rho_K^\infty\,\delta_{x_K} \qquad (t \to \infty), \qquad K \in \{H, C\} .
$$

Uniqueness of the maximizer is needed: if $\phi_K$ is constant, the normalized trait distribution never changes. The proof writes $n_K(t, x) = n_K(0, x)\exp\left( t\phi_K(x) - \int_0^t \rho_K \right)$, so mass convergence forces $\int_0^t \rho_K = t\max\phi_K + o(t)$ and the positive initial density concentrates at the maximizer by Laplace's method.

## Depends on

None.

## Proof depends on

- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Phenotype-structured integro-differential model with constant cytotoxic and cytostatic doses
2. Explicit exponential representation of the densities and the role of the convergence of the total masses
3. Concentration at the unique maximizer of the fitness function by Laplace's method

## Sources

- [C. Pouchol, J. Clairambault, A. Lorz and E. Trelat, *Asymptotic analysis and optimal control of an integro-differential system modelling healthy and cancer cells exposed to chemotherapy*, J. Math. Pures Appl. 116 (2018), 268-308](https://doi.org/10.1016/j.matpur.2017.10.007)
