# Gamma distance law for homogeneous densities

This page asks how far a random point lies from the centre of a density built from a positively homogeneous function. It applies the answer to the tropical and Euclidean Laplace and normal laws that model gene trees around a species tree.

Equidistant (ultrametric) trees on $m$ leaves are encoded by their vectorised pairwise distances in $\mathbb{R}^e$, $e = \binom{m}{2}$, and viewed in the **tropical projective torus** $\mathbb{R}^e/\mathbb{R}\mathbf{1}$, the quotient of $\mathbb{R}^e$ that identifies two vectors when they differ by a multiple of the all-ones vector $\mathbf{1} = (1, \dots, 1)$; it is identified with $\mathbb{R}^{e-1}$ by sending a class $x$ to $(x_1 - x_e, \dots, x_{e-1} - x_e)$. The **tropical metric** (generalised Hilbert projective metric) is

$$d_{\mathrm{tr}}(v, w) = \max_i (v_i - w_i) - \min_i (v_i - w_i),$$

for $v = (v_1, \dots, v_e)$ and $w = (w_1, \dots, w_e)$, a well-defined metric on $\mathbb{R}^e/\mathbb{R}\mathbf{1}$. Throughout, $\sigma > 0$ is a scale. For a centre $\omega \in \mathbb{R}^e/\mathbb{R}\mathbf{1}$, the **tropical Laplace** law has density proportional to $\exp(-d_{\mathrm{tr}}(x, \omega)/\sigma)$ and the **tropical normal** law has density proportional to $\exp(-d_{\mathrm{tr}}(x, \omega)^2/(2\sigma^2))$, both with respect to Lebesgue measure on the whole torus. Their **Euclidean analogues** on $\mathbb{R}^e$, with a centre $\omega \in \mathbb{R}^e$, use the Euclidean distance $\|x - \omega\| = \big(\sum_{j=1}^e (x_j - \omega_j)^2\big)^{1/2}$ in place of $d_{\mathrm{tr}}(x, \omega)$, with respect to Lebesgue measure on $\mathbb{R}^e$. Here $n$ is a positive integer, $d : \mathbb{R}^n \to \mathbb{R}$ is a function, $\mathbb{N} = \{1, 2, \dots\}$, "density proportional to" means that the expression is integrable and is normalised to a probability density, $\mathrm{Gamma}(k)$ is the Gamma distribution with shape $k > 0$ and scale $1$, $c\,\mathrm{Gamma}(k)$ is the law of $c$ times such a variable, and $Y \sim L$ means that $Y$ has law $L$.

**Proposition (distance law).** Let $d$ be positively homogeneous on $\mathbb{R}^n$ ($d(\alpha x) = \alpha d(x)$ for $\alpha \ge 0$), and let $X$ have density proportional to $\exp\!\big(-d(x)^i/(i\sigma^i)\big)$ for some $i \in \mathbb{N}$. Then $d(X)^i \sim i\sigma^i\,\mathrm{Gamma}(n/i)$. Consequently, under the tropical Laplace ($i = 1$) or tropical normal ($i = 2$) law on $\mathbb{R}^e/\mathbb{R}\mathbf{1} \cong \mathbb{R}^{e-1}$, $d_{\mathrm{tr}}(X, \omega)^i \sim i\sigma^i\,\mathrm{Gamma}\big((e-1)/i\big)$, whereas under the Euclidean analogues in $\mathbb{R}^e$, $\|X - \omega\|^i \sim i\sigma^i\,\mathrm{Gamma}(e/i)$.

The Gamma law does not transfer to a law on the space of ultrametric trees, which is not translation invariant. An intrinsic tree-space law needs its own reference measure and normaliser.

## Depends on

- [Ultrametrics are dated tree metrics](../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-ultrametric-iff-is-dated-tree-metric.md)

## Proof depends on

None.

## Expansion

Homogeneity gives $C_\alpha = C_1\alpha^{-n}$ for the normaliser at precision $\alpha = 1/\sigma$, and the moment generating function of $d(X)^i$ at $z$ is then $(1 - i\sigma^i z)^{-n/i}$, the Gamma one. The source notes, before its Proposition 4, that this argument does not apply to distributions on the space of ultrametric trees. Comparing empirical distances of gene trees to the species tree with these ambient Gamma laws is how the source checks that tropical rather than Euclidean noise fits multispecies-coalescent samples.

## Sources

- G. Aliatimis, R. Yoshida, B. Boyacı, J. A. Grant, *Tropical logistic regression model on space of phylogenetic trees*, Bull. Math. Biol. 86 (2024), 99 (Proposition 4, Corollary 1). <https://doi.org/10.1007/s11538-024-01327-8> (PMCID: PMC11219468)
