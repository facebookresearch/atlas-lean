# Gubinelli–Imkeller–Perkowski commutator lemma for paraproducts

The GIP commutator $C(f, g, h) = (f \prec g) \circ h - f (g \circ h)$ gains regularity whenever $\alpha + \beta + \gamma > 0$ even if $\beta + \gamma < 0$, allowing singular products of paracontrolled distributions to be reduced to a precomputed resonant product $g \circ h$.

Let $\alpha \in (0, 1)$ and $\beta, \gamma \in \mathbb{R}$ satisfy

$$
\beta + \gamma < 0 \qquad \text{and} \qquad \alpha + \beta + \gamma > 0.
$$

For smooth functions $f, g, h \in C^\infty(\mathbb{T}^d)$ (or $\mathcal{S}(\mathbb{R}^d)$), define the trilinear **paraproduct–resonant commutator**

$$
C(f, g, h) := (f \prec g) \circ h - f\, (g \circ h).
$$

**Lemma (GIP commutator estimate).** Under $\alpha \in (0, 1)$, $\beta + \gamma < 0$, and $\alpha + \beta + \gamma > 0$, the trilinear operator $C$ extends uniquely (by weak-star continuity from smooth triples) to a continuous trilinear map $C : \mathcal{C}^\alpha \times \mathcal{C}^\beta \times \mathcal{C}^\gamma \to \mathcal{C}^{\alpha + \beta + \gamma}$ satisfying

$$
\|C(f, g, h)\|_{\mathcal{C}^{\alpha + \beta + \gamma}} \lesssim \|f\|_{\mathcal{C}^\alpha} \|g\|_{\mathcal{C}^\beta} \|h\|_{\mathcal{C}^\gamma}.
$$

In particular, although neither $(f \prec g) \circ h$ nor $g \circ h$ is classically bounded when $\beta + \gamma < 0$, once $g \circ h \in \mathcal{C}^{\beta + \gamma}$ is supplied externally (for instance, by stochastic renormalization), the identity $(f \prec g) \circ h = f(g \circ h) + C(f, g, h)$ defines $(f \prec g) \circ h \in \mathcal{C}^{\beta + \gamma}$ continuously.

## Depends on

- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)

## Proof depends on

- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)

## Sources

- M. Gubinelli, P. Imkeller, and N. Perkowski, *Paracontrolled distributions and singular PDEs*, Forum Math. Pi 3 (2015), e6, Section 2.3, Lemma 2.4, [Cambridge](https://doi.org/10.1017/fmp.2015.2).
