# Winding under a homotopy of closed paths

Let $U\subseteq\mathbb C$ be open and let $\gamma_0,\gamma_1:[a,b]\to U$ be continuous closed paths on a compact real interval. Suppose a continuous map $H:[a,b]\times[0,1]\to U$ satisfies

$$
H(t,0)=\gamma_0(t),\quad H(t,1)=\gamma_1(t),\quad H(a,s)=H(b,s)
$$

for all $t\in[a,b]$ and $s\in[0,1]$. The common endpoint of a loop may move with $s$.

For $p\in\mathbb C\setminus U$, write $n(\gamma;p)$ for the winding number of a closed path $\gamma$ in $U$: if $\theta$ is a continuous real argument of $\gamma-p$, so $\gamma(t)-p=|\gamma(t)-p|e^{i\theta(t)}$, then

$$
n(\gamma;p)=\frac{\theta(b)-\theta(a)}{2\pi}.
$$

For every such $p$ one has $n(\gamma_0;p)=n(\gamma_1;p)$. No differentiability of the paths is required.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Homotopy of continuous maps](../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md)
- [Argument of a complex number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md)

## Proof depends on

- [Continuous arguments can be chosen uniformly close on nearby paths](continuous-arguments-can-be-chosen-uniformly-close-on-nearby-paths.md)
- [Branch values and the principal logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/branch-values-and-the-principal-logarithm.md)

## Expansion

Separate the existence and uniqueness of a continuous argument with prescribed initial value (Lebl, Lemma 4.5.3) from the homotopy step. Link uniform continuity on the compact parameter rectangle and constancy of a continuous integer-valued function on an interval.

## Sources

- J. Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=109), v1.10 (2026), §4.5, Definition 4.5.1, p. 109, Lemma 4.5.3, p. 110, Definition 4.5.4, Lemma 4.5.5 and Proposition 4.5.6 with proof, p. 111.
