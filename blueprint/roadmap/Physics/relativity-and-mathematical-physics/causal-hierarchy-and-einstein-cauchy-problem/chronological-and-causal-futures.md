# Chronological and causal futures and the push-up property

On a time-oriented Lorentzian manifold $(M, g)$, the chronological future $I^+(p)$ is open and absorbs causal extensions via the push-up identity $I^+(J^+(p)) = J^+(I^+(p)) = I^+(p)$.

Let $(M, g)$ be a connected smooth time-oriented Lorentzian manifold of dimension $n \ge 2$ and signature $(-, +, \dots, +)$. For points $p, q \in M$:

1. $p \ll q$ ($q$ lies in the **chronological future** $I^+(p)$) if there exists a piecewise smooth future-directed timelike curve $\gamma : [0, 1] \to M$ with $\gamma(0) = p$ and $\gamma(1) = q$.
2. $p \le q$ ($q$ lies in the **causal future** $J^+(p)$) if either $p = q$ or there exists a piecewise smooth future-directed causal (timelike or null, nowhere zero) curve from $p$ to $q$.

The chronological and causal pasts $I^-(p)$ and $J^-(p)$ are defined symmetrically using past-directed curves. For any subset $S \subseteq M$, set $I^\pm(S) = \bigcup_{p \in S} I^\pm(p)$ and $J^\pm(S) = \bigcup_{p \in S} J^\pm(p)$.

These relations obey three fundamental local-to-global properties:

1. **Openness:** For every $p \in M$, $I^+(p)$ and $I^-(p)$ are open in $M$, and the chronological relation $\{(p, q) : p \ll q\}$ is open in $M \times M$.
2. **Push-up lemma:** For all $p, q, r \in M$, if $p \ll q$ and $q \le r$, or if $p \le q$ and $q \ll r$, then $p \ll r$. Equivalently, $I^+(J^+(p)) = J^+(I^+(p)) = I^+(p)$.
3. **Closure inclusions:** $I^+(p) \subseteq J^+(p) \subseteq \overline{I^+(p)}$, and $J^+(p)$ need not be closed in general (for instance, in Minkowski space with a point removed).

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Piecewise smooth future-directed timelike curves](../lorentzian-geometry-and-causal-structure/is-future-timelike-curve.md)
- [Is Future Causal](../lorentzian-geometry-and-causal-structure/is-future-causal.md)

## Proof depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Piecewise smooth future-directed timelike curves](../lorentzian-geometry-and-causal-structure/is-future-timelike-curve.md)

## Sources

- B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity*, Pure and Applied Mathematics 103, Academic Press, 1983 (ISBN 978-0-12-526740-3)., Chapter 14, Lemmas 14.1–14.3 (openness of $I^\pm$ and push-up property).
- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973. https://doi.org/10.1017/CBO9780511524646, Chapter 6, §6.2 (chronological and causal futures on spacetimes).
