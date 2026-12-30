# Anosov closing lemma for smooth flows

For any smooth Anosov flow $\varphi_t$ on a closed Riemannian manifold $M$, every orbit segment that returns sufficiently close to its starting point after time $T \ge 1$ is uniformly shadowed by a closed orbit of nearby period.

Let $(M, g)$ be a closed smooth Riemannian manifold with distance $d$ and let $\varphi_t = e^{tX}$ be a smooth Anosov flow on $M$.

**Theorem (Anosov closing lemma for flows).** There exist constants $\varepsilon_0 > 0$ and $C > 0$ depending only on $(M, g, \varphi_t)$ such that whenever $x \in M$ and $T \ge 1$ satisfy $d(\varphi_T(x), x) < \varepsilon_0$, there exist $y \in M$ and a period $T' > 0$ such that $\varphi_{T'}(y) = y$,

$$
|T' - T| \le C\,d(\varphi_T(x), x),
$$

and

$$
d(\varphi_t(x), \varphi_t(y)) \le C\,d(\varphi_T(x), x) \qquad \text{for all } t \in [0, \min(T, T')].
$$

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)

## Proof depends on

- [Riemannian exponential map, injectivity radius and injectivity domain](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/README.md), for the charts along the orbit
- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)
- [Closed hyperbolic sequences of maps with one gap](../../../../Dynamics/smooth-dynamics/shadowing-lemma/closed-hyperbolic-sequences-with-one-gap.md)

## Expansion

A good expansion divides the orbit segment into $N = \lfloor T \rfloor$ parts of equal length. It applies the lemma on closed sequences with one gap to the flow in exponential charts at the $N$ points of division, with the splitting into $E_s$, $E_u$ and the direction of the flow.

## Related topics

- [Anosov–Bowen shadowing lemma](../../../../Dynamics/smooth-dynamics/shadowing-lemma/hyperbolic-has-shadowing.md)

## Sources

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press, 1995, Theorem 18.1.7, [DOI: 10.1017/CBO9780511809187](https://doi.org/10.1017/CBO9780511809187).
- T. Fisher and B. Hasselblatt, *Hyperbolic Flows*, Zurich Lectures in Advanced Mathematics, EMS, 2019, Theorem 5.3.11, [DOI: 10.4171/200](https://doi.org/10.4171/200).

The statement in this form, for all $T \ge 1$ and without a transitivity assumption, is derived here.
