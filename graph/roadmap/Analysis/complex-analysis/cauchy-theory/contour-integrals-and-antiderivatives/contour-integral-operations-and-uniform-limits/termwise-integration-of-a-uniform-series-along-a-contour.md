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

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §7.3, immediately following Proposition 7.3.6, printed p. 110; Definition 7.3.1, p. 108; §1.4, Definition 1.4.11 and its footnote, pp. 13–14; §4.1, Definition 4.1.1, pp. 60–61.
- Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10, §3.1, Definitions 3.1.1 and 3.1.3 and the paragraph after Definition 3.1.3, pp. 52–53 (regularity on each closed piece and the parameter integral over the pieces); summing over joined paths is posed as an exercise in Exercise 3.1.11, p. 59.
- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html) (1999), §8.1, pp. 8.1–8.2 (integration of a uniformly convergent sequence on a fixed contour), applied to the ordered partial sums of §8.2, p. 8.3; §4.1, pp. 4.2–4.3 (linearity for each finite sum).
