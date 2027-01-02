# Inward normal boundary displacement

Let $\Omega$ be a bounded smooth domain in $\mathbb R^d$ with boundary $\Sigma$. Write $\nu(x)$ for the inward unit normal at $x\in\Sigma$. Let $X:(-\delta,\delta)\times\Sigma\to\mathbb R^d$ be smooth, $X(0,x)=x$, with each $X(\varepsilon,\cdot)$ an embedding bounding a smooth domain $\Omega_\varepsilon$, where $\Omega_0=\Omega$. An inward normal displacement with scalar velocity $h$ moves the boundary point $x$ along the path $x_\varepsilon=X(\varepsilon,x)$ with

$$x_0=x,\qquad \left.\frac{d}{d\varepsilon}x_\varepsilon\right|_{\varepsilon=0}=h(x)\nu(x).$$

Here $h$ is a smooth real function on the original boundary. Positive $h(x)$ means motion toward the interior at that point; it is not the outward normal speed.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Domain with `Cᵏ` boundary](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Is Outward Unit Normal](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md): reverse the outward unit normal to use the inward convention.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=373), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.1, inward normal convention after (13.1.5), p. 359; §13.1.4, normal displacement in Theorem 13.1.8, p. 363.
