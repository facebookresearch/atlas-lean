# Young's inequality for the convolution of an integrable and a square-integrable function on the real line

Let $h : \mathbb{R} \to \mathbb{C}$ be Lebesgue integrable, and let $u : \mathbb{R} \to \mathbb{C}$ be Lebesgue measurable with $\int_{\mathbb{R}} |u(s)|^2 \, ds < \infty$. Write $\|h\|_1 = \int_{\mathbb{R}} |h(s)| \, ds$ and $\|u\|_2 = \left( \int_{\mathbb{R}} |u(s)|^2 \, ds \right)^{1/2}$. Then:

1. for almost every $t \in \mathbb{R}$ the function $s \mapsto h(t - s) \, u(s)$ is Lebesgue integrable on $\mathbb{R}$;
2. the function $h * u$, defined at each such $t$ by

    $$(h * u)(t) = \int_{\mathbb{R}} h(t - s) \, u(s) \, ds,$$

    is square-integrable, and $\|h * u\|_2 \le \|h\|_1 \, \|u\|_2$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): $|(h * u)(t)| \le \int |h(t - s)| \, |u(s)| \, ds$.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): Schwarz's inequality, the case $p = q = 2$.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md): the inversion of the order of integration, applied to $(t, s) \mapsto |u(s)|^2 \, |h(t - s)|$.
- [Almost everywhere strong measurability of the convolution integrand on the product](../../../../../MeasureTheory/integration/convolution/aestrongly-measurable-convolution-integrand.md): with $\mu = \nu$ Lebesgue measure, $f = |u|^2$, $g = |h|$ and $L$ the multiplication of $\mathbb{R}$, the function $(t, s) \mapsto |u(s)|^2 \, |h(t - s)|$ to which Tonelli's theorem is applied is almost everywhere measurable for the product measure, as Tonelli's page requires.
- [Translation invariance of Lebesgue measure](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md)
- [Invariance of the lower Lebesgue integral under $x \mapsto g - x$](../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/lintegral-sub-left-eq-self.md)
- [Invariance of the lower Lebesgue integral under $x \mapsto x - g$](../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/lintegral-sub-right-eq-self.md)
- [Almost everywhere strong measurability of the convolution integrand at a point](../../../../../MeasureTheory/integration/convolution/aestrongly-measurable-convolution-integrand-swap-snd.md): with $f = h$, $g = u$ and $L$ the multiplication of $\mathbb{C}$, for every $t$ the function $s \mapsto h(t - s) \, u(s)$ is almost everywhere strongly measurable, which integrability in clause 1 includes; with $L$ the multiplication of $\mathbb{R}$, $f = |h|^{1/2}$ and $g = |u|$ or $g = 1$, it gives the measurability of the two functions to which Schwarz's inequality is applied.
- [Almost everywhere measurability of the convolution of nonnegative functions](../../../../../MeasureTheory/integration/convolution/aemeasurable-lconvolution.md): with $f = |u|$ and $g = |h|$, the function $t \mapsto \int |h(t - s)| \, |u(s)| \, ds$ is almost everywhere measurable, as the next page requires.
- [A nonnegative function with finite integral is finite almost everywhere](../../../../../Probability/concentration-inequalities/markov-s-inequality/ae-lt-top.md): the steps above bound the integral of the square of $t \mapsto \int |h(t - s)| \, |u(s)| \, ds$ by $\|h\|_1^2 \, \|u\|_2^2$, so that function is finite almost everywhere, which with the measurability of $s \mapsto h(t - s) \, u(s)$ above gives clause 1.
- [Almost everywhere strong measurability of a convolution](../../../../../MeasureTheory/integration/convolution/aestrongly-measurable-convolution.md): with $f = u$, $g = h$ and $L$ the multiplication of $\mathbb{C}$, $u \star_L h$ equals $h * u$ wherever $h * u$ is defined, so $h * u$ is almost everywhere strongly measurable, as square-integrability in clause 2 requires.

## Sources

- B. K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=278), UC San Diego lecture notes, June 9, 2003, §11.1, Proposition 11.12, printed p. 264 (not read; unverified), stated on $\mathbb{R}^n$ for $p \in [1, \infty]$; the page takes $n = 1$ and $p = 2$. Definition 11.9 on the same page defines $f * g(x) = \int f(x - y) g(y) \, dy$ whenever the integral is defined, that is, when $y \mapsto f(x - y) g(y)$ is integrable or nonnegative, and notes that integrability is equivalent to $|f| * |g|(x) < \infty$.
- E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, 2nd ed., Clarendon Press, Oxford, 1948, §3.13, p. 91, the paragraph after the proof of Theorem 65: for $f$ square-integrable and $g$ integrable on $(-\infty, \infty)$, the resultant $\int f(y) g(x - y) \, dy$ is square-integrable, proved by Schwarz's inequality and an inversion of the order of integration, with $\int |h|^2 \le \int |f|^2 \left( \int |g| \right)^2$. Copy read: the Internet Archive scan of the 1948 edition.
