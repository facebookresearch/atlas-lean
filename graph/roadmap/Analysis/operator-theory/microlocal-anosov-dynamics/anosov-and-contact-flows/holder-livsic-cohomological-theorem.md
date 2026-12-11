# Livšic cohomological theorem for Hölder observables

For a topologically transitive smooth Anosov flow $\varphi_t = e^{tX}$ on a closed manifold $M$, a Hölder-continuous function $f \in C^\alpha(M; \mathbb{R})$ has vanishing integral over every periodic orbit if and only if $f = X u$ for a Hölder-continuous function $u$ differentiable along the flow.

Let $(M, g)$ be a closed smooth Riemannian manifold, let $\varphi_t = e^{tX}$ be a topologically transitive smooth Anosov flow on $M$ (meaning $M$ contains a dense orbit), and let $\alpha \in (0, 1]$. Let $f \in C^\alpha(M; \mathbb{R})$ be an $\alpha$-Hölder continuous function.

**Theorem (Livšic).** The following two conditions are equivalent:

**Zero periodic integrals.** For every periodic orbit $\gamma$ of $\varphi_t$ of period $T_\gamma > 0$,

$$
\int_0^{T_\gamma} f(\varphi_t(x_\gamma))\,dt = 0 \qquad (x_\gamma \in \gamma).
$$

**Hölder coboundary representation.** There exists a function $u \in C^\alpha(M; \mathbb{R})$ such that $t \mapsto u(\varphi_t(x))$ is $C^1$ for every $x \in M$ and

$$
X u(x) := \left.\frac{d}{dt}\right|_{t=0} u(\varphi_t(x)) = f(x) \qquad \text{for all } x \in M.
$$

When these conditions hold, the solution $u$ is unique up to an additive constant.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)

## Proof depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)
- [Anosov closing lemma for smooth flows](anosov-closing-lemma-for-flows.md)
- [Integrable coboundaries have integral zero](../../../../Dynamics/ergodic-theory/invariant-laws-and-extensions/integral-coboundary-eq-zero.md)

## Sources

- A. N. Livšic, *Cohomology of dynamical systems*, Izv. Akad. Nauk SSSR Ser. Mat. 36 (1972), 1296–1320 (Math. USSR Izv. 6 (1972), 1278–1301), Theorem 1, [DOI: 10.1070/IM1972v006n06ABEH001919](https://doi.org/10.1070/IM1972v006n06ABEH001919).
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press, 1995, Theorem 19.2.4, [DOI: 10.1017/CBO9780511809187](https://doi.org/10.1017/CBO9780511809187).
- T. Fisher and B. Hasselblatt, *Hyperbolic Flows*, Zurich Lectures in Advanced Mathematics, EMS, 2019, Theorem 6.3.2, [DOI: 10.4171/200](https://doi.org/10.4171/200).
