# Normaliser of the tropical Laplace density

The tropical Laplace law is an ambient law on the tropical projective torus. It models equidistant trees scattered around a centre tree. This page answers which constant normalises its density.

Equidistant (ultrametric) trees on $m$ leaves are encoded by their vectorised pairwise distances in $\mathbb{R}^e$, $e = \binom{m}{2}$, and viewed in the **tropical projective torus** $\mathbb{R}^e/\mathbb{R}\mathbf{1}$, the quotient of $\mathbb{R}^e$ that identifies two vectors when they differ by a multiple of the all-ones vector $\mathbf{1} = (1, \dots, 1)$, where the space of ultrametrics is a tropical linear space. The **tropical metric** (generalised Hilbert projective metric) is

$$d_{\mathrm{tr}}(v, w) = \max_i (v_i - w_i) - \min_i (v_i - w_i),$$

for $v = (v_1, \dots, v_e)$ and $w = (w_1, \dots, w_e)$, a well-defined metric on $\mathbb{R}^e/\mathbb{R}\mathbf{1}$. The law below is an **ambient** law: its density is taken with respect to Lebesgue measure $dx$ on the whole torus $\mathbb{R}^e/\mathbb{R}\mathbf{1} \cong \mathbb{R}^{e-1}$ (a class $x$ is identified with $(x_1 - x_e, \dots, x_{e-1} - x_e)$), in which the ultrametrics form a lower-dimensional, Lebesgue-null subset, so trees are points at which the density is evaluated, not its support. The centre $\omega$ is a point of $\mathbb{R}^e/\mathbb{R}\mathbf{1}$, the scale $\sigma$ is a positive real number, and $e! = 1 \cdot 2 \cdots e$.

**Proposition (normalising constant).** The tropical Laplace density with centre $\omega$ and scale $\sigma > 0$,

$$f(x) = \frac{1}{\Lambda}\exp\!\Big(-\frac{d_{\mathrm{tr}}(x, \omega)}{\sigma}\Big), \qquad x \in \mathbb{R}^e/\mathbb{R}\mathbf{1},$$

has $\Lambda = \int_{\mathbb{R}^e/\mathbb{R}\mathbf{1}} \exp(-d_{\mathrm{tr}}(x, \omega)/\sigma)\,dx = e!\,\sigma^{e-1}$, the integral being over the whole torus.

The normaliser does not transfer to a law on the space of ultrametric trees, which is not translation invariant: for three leaves the torus is two-dimensional while the ultrametrics are three rays from a common origin, along which the integral of $\exp(-d_{\mathrm{tr}}/\sigma)$ scales as $\sigma$ rather than $\sigma^2$. An intrinsic tree-space law needs its own reference measure and normaliser.

## Depends on

- [Ultrametrics are dated tree metrics](../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-ultrametric-iff-is-dated-tree-metric.md)

## Proof depends on

- [Gamma distance law for homogeneous densities](gamma-distance-law-for-homogeneous-densities.md)

## Expansion

The tropical unit ball in $\mathbb{R}^e/\mathbb{R}\mathbf{1}$ has volume $e$, so a ball of radius $r$ has volume $e\,r^{e-1}$ and surface area $e(e-1)r^{e-2}$; integrating $e^{-r}$ against this area gives $e(e-1)\Gamma(e-1) = e!$, and scaling by $\sigma$ contributes $\sigma^{e-1}$.

## Sources

- G. Aliatimis, R. Yoshida, B. Boyacı, J. A. Grant, *Tropical logistic regression model on space of phylogenetic trees*, Bull. Math. Biol. 86 (2024), 99 (Proposition 3). <https://doi.org/10.1007/s11538-024-01327-8> (PMCID: PMC11219468)
