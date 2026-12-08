# Convolution-equivalent distributions

Let `$\alpha \ge 0$` and let `$G$` be a distribution function on `$[0, \infty)$`, represented by the CDF of a real probability measure giving mass one to `$[0,\infty)$`, with tail `$\bar G = 1 - G$`. Nonlattice means no translate `$b+h\mathbb Z$`, with `$h>0$`, has full mass. Lattice of span `$1$` means a translate of `$\mathbb Z$` has full mass and every translate `$b+h\mathbb Z$` of full mass with `$h>0$` has `$h\le1$`. Then `$G$` belongs to the class `$\mathcal L(\alpha)$` if `$\bar G(x) > 0$` for every `$x \ge 0$` and

$$\lim_{u \to \infty} \frac{\bar G(u - x)}{\bar G(u)} = e^{\alpha x} \quad \text{for every } x \in \mathbb R \text{ if } G \text{ is nonlattice}, \qquad \lim_{n \to \infty} \frac{\bar G(n - 1)}{\bar G(n)} = e^{\alpha} \text{ if } G \text{ is lattice of span } 1.$$

Here `$u$` ranges over `$\mathbb R$` and `$n$` over `$\mathbb N$`, with subtraction performed in `$\mathbb R$`.

The distribution function `$G$` is convolution equivalent, and belongs to the class `$\mathcal S(\alpha)$`, if `$G \in \mathcal L(\alpha)$` and, for some real `$M < \infty$`,

$$\lim_{u \to \infty} \frac{\overline{G^{*2}}(u)}{\bar G(u)} = 2M,$$

where `$u$` ranges over `$\mathbb R$`, `$G^{*2}$` is the convolution of `$G$` with itself and `$\overline{G^{*2}} = 1 - G^{*2}$`. The class `$\mathcal S(0)$` is the class of subexponential distributions. For `$a \in \mathbb R$` such that `$u \mapsto e^{au}$` is integrable over `$[0,\infty)$` against `$G$` (so the integral is finite), `$\delta_a(G) = \int_{[0, \infty)} e^{au}\, G(du)$` is the moment generating function of `$G$`.

## Expansion

Statement prerequisites:

None. The statement uses only distribution functions and convolution.

Proof prerequisites:

This page gives a definition; there is no proof.

## Sources

- C. Klüppelberg, A. E. Kyprianou and R. A. Maller, "Ruin probabilities and overshoots for general Lévy insurance risk processes", *Annals of Applied Probability* 14(4):1766–1801, 2004, <https://doi.org/10.1214/105051604000000927>, Section 3, Definitions 3.1, 3.2 and 3.3.
