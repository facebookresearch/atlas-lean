# Szpiro–Ullmo–Zhang arithmetic equidistribution theorem

For any generic sequence of algebraic points $(x_n)$ with $h_{\overline{L}}(x_n) \to 0$ on a projective variety $X/K$ of height $h_{\overline{L}}(X) = 0$ equipped with a strictly positive ample Hermitian line bundle $\overline{L}$, the Galois-orbit measures converge weakly on $X(\mathbb{C})$ to $c_1(\overline{L})^d / \deg_L(X)$.

**Theorem (Szpiro–Ullmo–Zhang, 1997, Théorème 3.1; Zhang, 1998, Theorem 2.1).** Let $K$ be a number field with a fixed embedding $\sigma \colon K \hookrightarrow \mathbb{C}$, let $X$ be a geometrically integral projective variety over $K$ of dimension $d \ge 1$ with a proper flat model $\mathcal{X}/\mathcal{O}_K$, and let $\overline{L}$ be a relatively semipositive Hermitian line bundle on $\mathcal{X}$ with ample generic fiber $L_K$, smooth Hermitian metric whose curvature form $c_1(\overline{L}_\sigma)$ is strictly positive on $X_\sigma(\mathbb{C})$ (so $\deg_L(X) = \int_{X_\sigma(\mathbb{C})} c_1(\overline{L})^d > 0$), and vanishing Arakelov height $h_{\overline{L}}(X) = 0$. Suppose $(x_n)_{n \ge 1}$ is a generic sequence of points in $X(\overline{K})$ with $\lim_{n \to \infty} h_{\overline{L}}(x_n) = 0$. For each $n$, let $O(x_n) \subset X_\sigma(\mathbb{C})$ denote the finite $G_K$-orbit of $x_n$ under $\sigma$, and define the probability measure

$$
\delta_{O(x_n)} := \frac{1}{|O(x_n)|} \sum_{y \in O(x_n)} \delta_y.
$$

Then as $n \to \infty$, the sequence $(\delta_{O(x_n)})$ converges weakly (in the dual of $C^0(X_\sigma(\mathbb{C}))$) to the normalized curvature probability measure: for every continuous function $f \in C^0(X_\sigma(\mathbb{C}))$,

$$
\lim_{n \to \infty} \frac{1}{|O(x_n)|} \sum_{y \in O(x_n)} f(y) = \frac{1}{\deg_L(X)} \int_{X_\sigma(\mathbb{C})} f\,c_1(\overline{L})^d.
$$

## Expansion

The remaining inputs are the comparison of heights on a proper flat model
with the projective model and place normalisation used in the variation
formula, the change in point height in terms of the Galois-orbit average,
and Zhang's lower bound for the essential minimum under sufficiently small
conjugation-compatible perturbations of either sign.

## Depends on

- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [Zhang's theorem on successive minima](../neron-tate-heights-and-faltings-theory/zhang-theorem-on-successive-minima.md)
- [Geometric degrees as integrals of first Chern forms](../../../arakelov-geometry/arithmetic-intersection-theory/geometric-degrees-as-integrals-of-chern-forms.md)
- [Positivity of hermitian line bundles](../../../arakelov-geometry/arithmetic-positivity-and-volumes/positivity-of-hermitian-line-bundles.md)
- [Height of a cycle](../../../arakelov-geometry/arithmetic-intersection-theory/height-of-a-cycle.md)

## Proof depends on

- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [Smooth tests for weak convergence at an archimedean place](smooth-tests-for-weak-convergence.md)
- [First variation of an arithmetic self-intersection](first-variation-of-arithmetic-self-intersection.md)
- [Zhang's theorem on successive minima](../neron-tate-heights-and-faltings-theory/zhang-theorem-on-successive-minima.md)
- [Geometric degrees as integrals of first Chern forms](../../../arakelov-geometry/arithmetic-intersection-theory/geometric-degrees-as-integrals-of-chern-forms.md)

## Sources

- Lucien Szpiro, Emmanuel Ullmo, and Shou-Wu Zhang, *Équirépartition des petits points*, Inventiones Mathematicae 127 (1997), no. 2, 337–347, Théorème 3.1, <https://doi.org/10.1007/s002220050123>.
- Shou-Wu Zhang, *Equidistribution of small points on abelian varieties*, Annals of Mathematics (2) 147 (1998), no. 1, 159–165, Theorem 2.1, <https://doi.org/10.2307/120986>.
