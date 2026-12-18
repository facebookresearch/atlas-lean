# Kirkwood Thermodynamic Integration Identity

For a smooth family of potentials $U_\lambda$, the derivative of the free energy $F(\lambda)$ equals the canonical average of $\partial_\lambda U_\lambda$, so the free-energy difference $F(1)-F(0)$ is the integral of this average over $\lambda\in[0,1]$.

Let $(X,\mathcal{A},m)$ be a measure space with $m(X)>0$, let $\beta>0$, and let $U:[0,1]\times X\to\mathbb{R}$, $(\lambda,x)\mapsto U_\lambda(x)$, be measurable in $x$ for each $\lambda$ and continuously differentiable in $\lambda$ on $[0,1]$ (one-sided derivatives at the endpoints) for each $x$. Assume there is a measurable $g:X\to[0,\infty)$ with $\int_X g\,dm < \infty$ such that for all $\lambda\in[0,1]$ and $x\in X$

$$
e^{-\beta U_\lambda(x)}\le g(x)\qquad\text{and}\qquad \left|\partial_\lambda U_\lambda(x)\right|e^{-\beta U_\lambda(x)}\le g(x).
$$

Define the partition function, the free energy and the canonical average by

$$
Z(\lambda)=\int_X e^{-\beta U_\lambda}\,dm,\qquad F(\lambda)=-\beta^{-1}\log Z(\lambda),\qquad \langle \varphi\rangle_\lambda=\frac{1}{Z(\lambda)}\int_X \varphi\, e^{-\beta U_\lambda}\,dm .
$$

Then $0 < Z(\lambda) < \infty$ for every $\lambda$, $F$ is continuously differentiable on $[0,1]$, and

$$
F'(\lambda)=\left\langle \partial_\lambda U_\lambda\right\rangle_\lambda\quad(\lambda\in[0,1]),\qquad F(1)-F(0)=\int_0^1\left\langle \partial_\lambda U_\lambda\right\rangle_\lambda\,d\lambda .
$$

## Context

Kirkwood's coupling-parameter identity is the basis of thermodynamic integration, the standard route to alchemical and solvation free energies: a ratio of partition functions, which is not itself an ensemble average, becomes a one-dimensional integral of equilibrium averages.

## Depends on

None.

## Proof depends on

None.

## Expansion

Positivity of $Z$ follows from $e^{-\beta U_\lambda}>0$ and $m(X)>0$, finiteness from the bound by $g$. By the mean value theorem the difference quotients of $\lambda\mapsto e^{-\beta U_\lambda(x)}$ are bounded by $\beta g(x)$, so dominated convergence gives $Z'(\lambda)=-\beta\int_X \partial_\lambda U_\lambda\, e^{-\beta U_\lambda}\,dm$, and a second application shows that $Z$ and $Z'$ are continuous. Since $Z$ is continuous and positive, $F=-\beta^{-1}\log Z$ is $C^1$ with $F'=-Z'/(\beta Z)$, and the fundamental theorem of calculus gives the integral form. The prerequisites are differentiation under the integral sign over a general measure space with an integrable dominating function, continuity of parametric integrals, and the chain rule for the logarithm.

## Sources

- J. G. Kirkwood, Statistical mechanics of fluid mixtures, J. Chem. Phys. 3 (1935) 300-313. [doi:10.1063/1.1749657](https://doi.org/10.1063/1.1749657)
- T. Lelievre, M. Rousset, G. Stoltz, Free Energy Computations: A Mathematical Perspective, Imperial College Press (2010). [doi:10.1142/p579](https://doi.org/10.1142/p579)
