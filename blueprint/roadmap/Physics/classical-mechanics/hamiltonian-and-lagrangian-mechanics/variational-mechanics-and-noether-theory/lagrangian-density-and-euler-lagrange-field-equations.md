# First variation and Euler–Lagrange equations on jet bundles

A $C^2$ section $\phi$ of a smooth fibered manifold is a stationary point of a first-order action functional under all compactly supported vertical variations if and only if it satisfies the covariant Euler–Lagrange field equations.

Let $M$ be an oriented smooth $m$-manifold ($m \ge 1$) with a nowhere-vanishing volume form $\mathrm{vol}$, and let $\pi : E \to M$ be a smooth fibered manifold with fiber dimension $r \ge 1$. A first-order Lagrangian density is a smooth horizontal $m$-form $\mathcal{L}$ on $J^1 E$, written in any oriented adapted chart $(x^\mu, u^a, u^a_\mu)$ with $\mathrm{vol} = dx^1 \wedge \dots \wedge dx^m$ as $\mathcal{L} = L(x, u, u_\mu)\,\mathrm{vol}$ for a smooth function $L$.

For a relatively compact open subset $U \Subset M$ and a $C^2$ section $\phi : \overline{U} \to E$, the action functional is

$$
S_U[\phi] = \int_U (j^1 \phi)^* \mathcal{L}.
$$

An admissible vertical variation of $\phi$ on $U$ is a $C^2$ one-parameter family of sections $\phi_\varepsilon : \overline{U} \to E$ ($\varepsilon \in (-\delta, \delta)$, $\delta > 0$) with $\phi_0 = \phi$ such that the set of points $x \in U$ where $\phi_\varepsilon(x) \ne \phi(x)$ for some $\varepsilon$ has compact closure contained in $U$.

**Theorem.** A $C^2$ section $\phi$ satisfies the stationarity condition

$$
\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} S_U[\phi_\varepsilon] = 0
$$

for every admissible vertical variation $\phi_\varepsilon$ on every relatively compact open subset $U \Subset M$ if and only if in every oriented adapted chart on $E$, $\phi$ satisfies the Euler–Lagrange system

$$
\mathcal{E}_a(L)(j^2 \phi) := \frac{\partial L}{\partial u^a}(j^1 \phi) - \frac{d}{dx^\mu}\!\left( \frac{\partial L}{\partial u^a_\mu}(j^1 \phi) \right) = 0, \qquad a = 1, \dots, r,
$$

with summation over $\mu = 1, \dots, m$.

When $m = 1$, $M = (a, b) \subset \mathbb{R}$, and $E = (a, b) \times \mathbb{R}$, this reduces to the classical one-dimensional Euler–Lagrange equation. The Euler–Lagrange expressions $\mathcal{E}_a(L)\,du^a \wedge \mathrm{vol}$ assemble into a global bundle morphism $\mathcal{E}(\mathcal{L}) : J^2 E \to V^* E \otimes \Lambda^m T^* M$ independent of chart choice.

## Depends on

- [First jet bundle and prolongation of sections](first-jet-bundle-and-prolongation.md)

## Proof depends on

- [First jet bundle and prolongation of sections](first-jet-bundle-and-prolongation.md)
- [Euler–Lagrange equation](../../../../Analysis/convex-analysis-and-variations/euler-lagrange-equation/euler-lagrange-equation.md)

## Sources

- P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Graduate Texts in Mathematics 107, Springer, 1993. https://doi.org/10.1007/978-1-4612-4350-2, Chapter 4, §4.1, Theorem 4.7 (variational derivative and Euler–Lagrange equations for multi-dimensional integrals).
- G. Giachetta, L. Mangiarotti and G. Sardanashvily, *Advanced Classical Field Theory*, World Scientific, 2009. https://doi.org/10.1142/7189, Chapter 1, §1.2 (Lagrangian formalism and the Euler–Lagrange operator on jet bundles).
