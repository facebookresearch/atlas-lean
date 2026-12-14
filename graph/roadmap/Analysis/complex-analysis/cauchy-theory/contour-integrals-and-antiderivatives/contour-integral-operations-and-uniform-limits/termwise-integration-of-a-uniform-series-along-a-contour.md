# Termwise integration of a uniformly convergent series along a contour

A path $\gamma:[a,b]\to\mathbb C$ is piecewise smooth when it is continuous and some partition $a=c_0<c_1<\cdots<c_k=b$ makes it differentiable with continuous nonzero derivative on each $[c_{j-1},c_j]$, one-sided at the partition points. For $f$ continuous on its image, $\int_\gamma f(z)\,dz=\sum_{j=1}^{k}\int_{c_{j-1}}^{c_j}f(\gamma(t))\,\gamma'(t)\,dt$.

Let $f_k:G\to\mathbb C$, $k\ge1$, be continuous on $G\subseteq\mathbb C$. Suppose their series has sum $F$ on $G$, with its partial sums converging uniformly there. That is, with $S_n=\sum_{k=1}^{n}f_k$, for every $\varepsilon>0$ some $N$ satisfies $|S_n(z)-F(z)|<\varepsilon$ for all $n\ge N$ and all $z\in G$. If $\gamma$ is a piecewise smooth path with image in $G$, then the series of contour integrals converges in its given order and

$$
\int_\gamma F(z)\,dz=\sum_{k=1}^{\infty}\int_\gamma f_k(z)\,dz.
$$

## Depends on

- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the parameter determines the direction of traversal.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): each path is continuous and has a finite partition into pieces on whose interiors the velocity is continuous and nonzero, with finite one-sided limits at their ends.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity on the indicated domain with its subspace topology.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): each piece contributes the integral over its parameter interval of the integrand along the path times the velocity.

## Proof depends on

- [Complex linearity of contour integration](complex-linearity-of-contour-integration.md): the integral of each finite partial sum is the sum of its integrals.
- [Integration of a uniform limit along a contour](integration-of-a-uniform-limit-along-a-contour.md): pass to the limit of the partial sums on the same path.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=52), v1.10, §3.1, Definitions 3.1.1 and 3.1.3, pp. 52–53, for regular piecewise-$C^1$ paths and the sum of parameter integrals over their pieces.
- George Cain, [*Complex Analysis*, chapter 8](https://cain.math.gatech.edu/winter99/ch8.pdf#page=2), §8.1, printed p. 8.2, the contour limit theorem, with the sequence taken to be the ordered partial sums defined at the start of §8.2, p. 8.3; §4.1, pp. 4.2–4.3, for finite-sum linearity. David R. Wilkins, [*Course 214: Functions of a Complex Variable*](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=11), 2007–08, §9.3, proof of Proposition 9.11, pp. 96–97, states the uniformly convergent series integration rule on a bounded parameter interval and applies it to contour integration there for a triangular contour.
- See also: Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §7.3, immediately following Proposition 7.3.6, printed p. 110; Definition 7.3.1, p. 108; §1.4, Definition 1.4.11 and its footnote, pp. 13–14; §4.1, Definition 4.1.1, pp. 60–61. (not read; unverified)
