# Integration of a uniform limit along a contour

A path $\gamma:[a,b]\to\mathbb C$ is piecewise smooth when it is continuous and some partition $a=c_0<c_1<\cdots<c_k=b$ makes it differentiable with continuous nonzero derivative on each $[c_{j-1},c_j]$, one-sided at the partition points. For $f$ continuous on its image, $\int_\gamma f(z)\,dz=\sum_{j=1}^{k}\int_{c_{j-1}}^{c_j}f(\gamma(t))\,\gamma'(t)\,dt$.

Let $G\subseteq\mathbb C$ and let $f_n:G\to\mathbb C$ be continuous for every $n\ge1$. Suppose $f_n$ converges uniformly on $G$ to $f:G\to\mathbb C$. That is, for every $\varepsilon>0$ some $N$ satisfies $|f_n(z)-f(z)|<\varepsilon$ for all $n\ge N$ and all $z\in G$. For every piecewise smooth path $\gamma$ with image in $G$,

$$
\lim_{n\to\infty}\int_\gamma f_n(z)\,dz=\int_\gamma f(z)\,dz.
$$

## Depends on

- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the parameter determines the direction of traversal.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): each path is continuous and has a finite partition into pieces on whose interiors the velocity is continuous and nonzero, with finite one-sided limits at their ends.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity on the indicated domain with its subspace topology.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): each piece contributes the integral over its parameter interval of the integrand along the path times the velocity.

## Proof depends on

- [Complex linearity of contour integration](complex-linearity-of-contour-integration.md): the difference of two contour integrals is the integral of the difference.
- [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md): continuity of the limiting integrand on $G$.
- [ML estimate for contour integrals](../norm-contour-integral-le.md): a bound on a single smooth piece; the proof uses the length estimate for the entire piecewise smooth path.

## Expansion

Attach the arc-length estimate for the entire piecewise smooth path used to bound the integral of the difference (Lebl, Proposition 3.1.8, pp. 57–58).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §7.3, Proposition 7.3.6, printed pp. 109–110, proof p. 110; §4.1, Proposition 4.1.8(a),(d), pp. 63–64; §1.4, Definition 1.4.11 and its footnote, pp. 13–14; §4.1, Definition 4.1.1, pp. 60–61.
- Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10, §3.1, Definitions 3.1.1 and 3.1.3 and the paragraph after Definition 3.1.3, pp. 52–53 (regularity on each closed piece and the parameter integral over the pieces); summing over joined paths is posed as an exercise in Exercise 3.1.11, p. 59.
- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html) (1999), §8.1, pp. 8.1–8.2 (uniform convergence, continuity of the limit and passage to the limit on a fixed contour).
- Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10, §3.1.3, Proposition 3.1.8, pp. 57–58 (length bound on the whole piecewise smooth path).
