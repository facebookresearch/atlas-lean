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

This frontier umbrella theorem splits into the following modular hyperbolic-ergodic components:

- **Markov partitions and symbolic coding:** construct finite Markov partitions on a hyperbolic basic set $\Lambda$ via shadowing and local product structure, semiconjugating $f|_\Lambda$ to a mixing subshift of finite type.
- **Thermodynamic formalism and Gibbs states:** prove existence and uniqueness of the equilibrium state / Gibbs measure for Hölder-continuous potentials on a mixing subshift of finite type (Ruelle–Perron–Frobenius transfer operator).
- **Absolute continuity of stable holonomy:** prove that for $C^2$ diffeomorphisms, sliding along local stable leaves between unstable plaques is absolutely continuous with bounded Jacobian, establishing that the Gibbs state for $-\log|\det(Df|_{E^u})|$ has full-volume basin in $U$.
- **Uniqueness and Pesin identity:** prove that any SRB measure on $\Lambda$ achieves zero pressure and satisfies $h_\mu(f) = \int \log|\det(Df|_{E^u})|\,d\mu$, hence equals the unique equilibrium state.

## Depends on

- [Physical and Sinai–Ruelle–Bowen measures](physical-srb-measure.md)
- [Lyapunov spectrum of a smooth dynamical system](lyapunov-spectrum-of-a-smooth-dynamical-system.md)

## Proof depends on

- [Physical and Sinai–Ruelle–Bowen measures](physical-srb-measure.md)
- [Which vectors grow at which rates?](../../ergodic-theory/measured-matrix-cocycles/lyapunov-flags.md)

## Sources

- Ya. G. Sinai, ["Gibbs measures in ergodic theory"](https://doi.org/10.1070/RM1972v027n04ABEH001383), *Russian Mathematical Surveys* 27 (1972), no. 4, 21–69.
- R. Bowen, [*Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*](https://doi.org/10.1007/BFb0081284), Lecture Notes in Mathematics 470, Springer, 1975, Chapter 4 (ergodic theory of Axiom A diffeomorphisms).
- R. Bowen and D. Ruelle, ["The ergodic theory of Axiom A flows"](https://doi.org/10.1007/BF01389848), *Inventiones Mathematicae* 29 (1975), 181–202 (flow counterpart).
- D. Ruelle, ["A measure associated with Axiom-A attractors"](https://doi.org/10.2307/2373810), *American Journal of Mathematics* 98 (1976), no. 3, 619–654, Theorem 1.1.
- L.-S. Young, ["What are SRB measures, and which dynamical systems have them?"](https://doi.org/10.1023/A:1019762724717), *Journal of Statistical Physics* 108 (2002), 733–754, Theorem 1.
