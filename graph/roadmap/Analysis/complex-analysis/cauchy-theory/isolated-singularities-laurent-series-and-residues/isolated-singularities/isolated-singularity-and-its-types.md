# Isolated singularity, removable singularity, pole and essential singularity

Let $z_0 \in \mathbb{C}$ and let $f$ be a complex-valued function. For $R > 0$ write $D = \{z \in \mathbb{C} : |z - z_0| < R\}$ for the open disc and $\check{D} = D \setminus \{z_0\}$ for the punctured disc of centre $z_0$ and radius $R$. The point $z_0$ is an *isolated singularity* of $f$ if, for some $R > 0$, the function $f$ is holomorphic on $\check{D}$ (complex differentiable at each of its points) but $f$ is not holomorphic at $z_0$: there is no open disc centred at $z_0$ at each point of which $f$ is defined and complex differentiable. In that case the isolated singularity $z_0$ is called

- *removable* if some function $g$ holomorphic on $D$ agrees with $f$ at every point of $\check{D}$;
- a *pole* if $|f(z)| \to \infty$ as $z \to z_0$ with $z \neq z_0$;
- *essential* if it is neither removable nor a pole.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)

## Related topics

- [Essential isolated singularity](../great-picard-theorem/is-essential-isolated-singularity-at.md)
- [Classification of isolated singularities](../isolated-singularity-trichotomy.md)
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](riemann-removable-singularity.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Definition 9.1.1, §9.1, p. 138 (the punctured disc is introduced just before it on the same page; holomorphy at a point and on an open set: Definition 2.2.1, §2.2, p. 26).
