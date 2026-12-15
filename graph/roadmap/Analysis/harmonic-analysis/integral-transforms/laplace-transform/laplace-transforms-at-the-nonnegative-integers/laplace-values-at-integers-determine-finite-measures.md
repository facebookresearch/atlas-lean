# Laplace transforms at the nonnegative integers determine a finite measure on the half-line

Let $\mu$ and $\nu$ be finite measures on the Borel σ-algebra of $[0, \infty)$, that is, measures with
$\mu([0, \infty)) < \infty$ and $\nu([0, \infty)) < \infty$, such that

$$\int_{[0, \infty)} e^{-k x} \, \mu(dx) = \int_{[0, \infty)} e^{-k x} \, \nu(dx) \qquad (k = 0, 1, 2, \dots).$$

Then $\mu = \nu$.

## Depends on

- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Change of variables for image measures](integral-map.md)
- [Compactly supported measures are determined by their moments](../../moment-problem-for-compactly-supported-measures/ext-of-forall-integral-pow-eq-of-compl-i.md)
- [Image measures along a measurable embedding determine the measure](map-injective.md)
- [Measurable embeddings from measurable left inverses](of-measurable-inverse.md)
- [Continuous maps are Borel measurable](../../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Measurability of the real logarithm](measurable-log.md)

## Expansion

The statement still needs a settled source in this form. A good expansion adds one of:

- a settled source that states the theorem for finite Borel measures on $[0, \infty)$ at an exact locator;
- a page for the passage from normalized functions of bounded variation on $[0, \infty)$ to finite Borel measures
  on $[0, \infty)$, which carries Widder's Theorem 6.2 (see the Remarks) to this statement.

Leads: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley, 1971,
Chapter XIII; and the
[construction of measures on ℝ from distribution functions](../../../../../Probability/foundations/probability-measures-from-distribution-functions/stieltjes-measure-construction.md).

## Remarks

The source's claims beyond the statement above. Theorem 6.2, pp. 61–62: "If $s_0$ is a point in the region of
convergence of §6(1) and $l$ is a positive number, if $\alpha(t)$ is normalized, and if
$f(s_0 + nl) = \int_0^\infty e^{-(s_0 + nl) t} \, d\alpha(t) = 0$ $(n = 0, 1, 2, \cdots)$, then $\alpha(t) = 0$
$(0 \le t < \infty)$." Its footnote, p. 61: "Compare Definition 8 of Chapter I. Here we mean, of course, that
$\alpha(t)$ is normalized in the interval $(0, R)$ for every positive $R$". Chapter II, §6, equation (1), p. 59:
"$f(s) = \int_0^\infty e^{-s t} \, d\alpha(t)$." Chapter I, §8, Definition 8, p. 13: "If $\alpha(x)$ is of bounded
variation in $a \le x \le b$, it is said to be normalized there if $\alpha(a) = 0$,
$\alpha(x) = \frac{\alpha(x+) + \alpha(x-)}{2}$ $(a < x < b)$." Chapter II, §1, p. 35: "Let $\alpha(t)$ be a complex
function of the real variable $t$ defined on the interval $0 \le t < \infty$"; "Let $\alpha(t)$ be of bounded
variation in the interval $0 \le t \le R$ for every positive $R$"; "We now define the improper integral
$\int_0^\infty e^{-s t} \, d\alpha(t) = \lim_{R \to \infty} \int_0^R e^{-s t} \, d\alpha(t)$."

## Sources

- D. V. Widder, *The Laplace Transform*, Princeton Mathematical Series 6, Princeton University Press, 1941, Chapter I,
  §8, Definition 8, p. 13, Chapter II, §1, p. 35, §6, equation (1), p. 59, and §6.2, Theorem 6.2, pp. 61–62; read in
  the second printing (1946), [Internet Archive copy](https://archive.org/details/dli.ernet.206074).
