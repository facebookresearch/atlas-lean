# Injectivity of the section map for curves over finitely generated fields

For a smooth projective geometrically connected curve $X$ of genus $g \ge 1$ over a finitely generated field $k$ of characteristic $0$, the section map $\kappa_X : X(k) \hookrightarrow \mathcal{S}_{\pi_1(X/k)}$ is injective.

Let $k$ be a finitely generated field of characteristic $0$ (in particular, any number field) and let $X$ be a smooth projective geometrically connected curve of genus $g \ge 1$ over $k$.

**Theorem.** The section map

$$\kappa_X : X(k) \longrightarrow \mathcal{S}_{\pi_1(X/k)}$$

is injective: distinct $k$-rational points $x \neq y \in X(k)$ induce non-conjugate sections $[s_x] \neq [s_y]$ of $\pi_1^{\mathrm{\acute{e}t}}(X) \to G_k$.

The proof abelianizes the geometric fundamental group to the full Tate module $T\operatorname{Jac}(X) \cong \pi_1^{\mathrm{\acute{e}t}}(X_{\bar{k}})^{\mathrm{ab}}$ and composes $\kappa_X$ with the Kummer map $\operatorname{Jac}(X)(k) \to H^1(G_k, T\operatorname{Jac}(X))$, whose kernel is the infinitely divisible subgroup $\bigcap_{n \ge 1} n\operatorname{Jac}(X)(k)$, which vanishes by the Mordell–Weil–Lang–Néron finite generation theorem.

## Depends on

- [Homotopy exact sequence for the étale fundamental group](homotopy-exact-sequence-for-etale-fundamental-group.md)
- [Section map from rational points to splittings of $\pi_1^{\mathrm{\acute{e}t}}(X)$](section-map-from-rational-points.md)

## Proof depends on

- [Section map from rational points to splittings of $\pi_1^{\mathrm{\acute{e}t}}(X)$](section-map-from-rational-points.md)
- [The Kummer sequence is exact on the étale site](../../grothendieck-topologies/cyclic-etale-coverings/kummer-sequence-is-exact.md)

## Sources

- Jakob Stix, *Rational Points and Arithmetic of Fundamental Groups: Evidence for the Section Conjecture*, Lecture Notes in Mathematics 2054, Springer, 2013 ([doi:10.1007/978-3-642-30674-7](https://doi.org/10.1007/978-3-642-30674-7)), Chapter 6, Section 6.2 and Proposition 73, pp. 82–85.
- Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138 (1999), 319–423 ([doi:10.1007/s002220050381](https://doi.org/10.1007/s002220050381)), Theorem 19.1, pp. 416–418.
