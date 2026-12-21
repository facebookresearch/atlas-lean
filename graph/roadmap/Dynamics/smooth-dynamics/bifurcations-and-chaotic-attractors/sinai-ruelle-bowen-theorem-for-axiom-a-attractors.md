# Sinai–Ruelle–Bowen theorem for Axiom A attractors

Let $f : M \to M$ be a $C^2$ diffeomorphism of a compact Riemannian manifold with a topologically mixing Axiom A attractor $\Lambda$ of unstable dimension at least $1$. Then $\Lambda$ supports a unique SRB probability measure $\mu$; it is ergodic, satisfies Pesin's entropy formula, and its basin has full Riemannian volume in a neighborhood of $\Lambda$.

## Statement

Let $M$ be a compact smooth Riemannian manifold with Riemannian volume $m$, let $f : M \to M$ be a $C^2$ diffeomorphism, and let $\Lambda \subset M$ be a compact $f$-invariant set that is:

1. **uniformly hyperbolic** with $Df$-invariant continuous splitting $T_\Lambda M = E^s \oplus E^u$ and $\dim E^u \ge 1$;
2. **an attractor**: there exists an open neighborhood $U \supseteq \Lambda$ with $f(\overline{U}) \subset U$ and $\Lambda = \bigcap_{n \ge 0} f^n(U)$;
3. **topologically mixing** (a mixing basic set with dense periodic orbits).

Then there exists a unique $f$-invariant Borel probability measure $\mu$ supported on $\Lambda$ that is an SRB measure. Furthermore:

- $\mu$ is ergodic, mixing, and Bernoulli;
- $m(U \setminus B(\mu)) = 0$, so $\mu$ is the unique physical measure on $U$;
- $\mu$ satisfies the **Pesin entropy formula**

$$
h_\mu(f) = \int_\Lambda \log \bigl|\det(Df|_{E^u(x)})\bigr|\, d\mu(x) = \int_\Lambda \sum_{\lambda_i(x) > 0} m_i(x)\,\lambda_i(x)\, d\mu(x),
$$

and uniquely maximizes $h_\nu(f) - \int \log |\det(Df|_{E^u})|\, d\nu$ among all $f$-invariant probability measures $\nu$ supported on $\Lambda$, with variational pressure $0$.

## Expansion

- Markov partitions and symbolic coding of the mixing basic set
- Equilibrium states for Hölder potentials and the Bernoulli property
- Zero pressure for the negative logarithm of the unstable Jacobian
- Absolute continuity of unstable conditional measures and uniqueness of the SRB measure
- Absolute continuity of stable holonomy and full volume of the basin in $U$
- Pesin's entropy formula and the sum of the positive Lyapunov exponents with multiplicity

## Depends on

- [Physical and Sinai–Ruelle–Bowen measures](physical-srb-measure.md)
- [Lyapunov spectrum of a smooth dynamical system](lyapunov-spectrum-of-a-smooth-dynamical-system.md)

## Proof depends on

- [Physical and Sinai–Ruelle–Bowen measures](physical-srb-measure.md)
- [Which vectors grow at which rates?](../../ergodic-theory/measured-matrix-cocycles/lyapunov-flags.md)
- [Intersecting a set with one that contains almost all of it](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/intersection-with-a-relatively-conull-set.md)
- [Uniqueness of a Hausdorff limit](../../../Analysis/sequences-and-series/limits-of-real-sequences/unique-limit.md)
- [Finite measures are determined by integrals of bounded continuous functions](../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md)

## Sources

- Ya. G. Sinai, ["Gibbs measures in ergodic theory"](https://doi.org/10.1070/RM1972v027n04ABEH001383), *Russian Mathematical Surveys* 27 (1972), no. 4, 21–69.
- R. Bowen, [*Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*](https://doi.org/10.1007/BFb0081284), Lecture Notes in Mathematics 470, Springer, 1975, Chapter 4 (ergodic theory of Axiom A diffeomorphisms).
- R. Bowen and D. Ruelle, ["The ergodic theory of Axiom A flows"](https://doi.org/10.1007/BF01389848), *Inventiones Mathematicae* 29 (1975), 181–202 (flow counterpart).
- D. Ruelle, ["A measure associated with Axiom-A attractors"](https://doi.org/10.2307/2373810), *American Journal of Mathematics* 98 (1976), no. 3, 619–654, Theorem 1.1.
- L.-S. Young, ["What are SRB measures, and which dynamical systems have them?"](https://doi.org/10.1023/A:1019762724717), *Journal of Statistical Physics* 108 (2002), 733–754, Theorem 1.
