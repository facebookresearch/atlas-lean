# Pólya smoothing bound for two distribution functions

Let $F$ and $G$ be the distribution functions of real random variables, with characteristic functions $f(t)=\int_{\mathbb R}e^{itx}\,dF(x)$ and $g(t)=\int_{\mathbb R}e^{itx}\,dG(x)$. Suppose $G$ is differentiable everywhere and $\|G'\|_\infty<\infty$. Then for each $T>0$,

$$
\|F-G\|_\infty\le\frac{1}{\pi}\int_{[-T,T]\setminus\{0\}}\frac{|f(t)-g(t)|}{|t|}\,dt+\frac{24}{\pi T}\|G'\|_\infty.
$$

Here $\|u\|_\infty=\sup_{x\in\mathbb R}|u(x)|$. The nonnegative Lebesgue integral may be infinite.

## Depends on

- [Characteristic function of a random variable](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md)
- [Properties of the distribution function of a random variable](../../../../../Probability/distributions/distribution-functions/properties-of-distribution-functions/distribution-function-properties.md)
- [Inversion of a distribution function difference with an integrable quotient](inversion-of-a-cdf-difference-with-integrable-quotient.md): apply to the smoothed laws when the displayed integral is finite.

## Proof depends on

- [Pólya's distribution](polya-distribution.md)
- [Convolution of probability measures](../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/conv.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): identify each smoothed distribution function by integrating the indicator of a half-line under the product law.
- [Characteristic function of a sum of independent random vectors](../../../../../Probability/characteristic-functions/independence-and-characteristic-functions/char-fun-map-add-eq-mul.md): multiply each characteristic function by the triangular cutoff.
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Smoothing by Pólya's distribution and the distance between distribution functions](smoothing-by-polya-distribution.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), first edition, Cambridge University Press (2009), §IX.4.2, p. 639 (characteristic function) and Theorem IX.5 with the constants in its proof, p. 641. The reference there is W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, second edition, Wiley (1971), Chapter XVI, §3, p. 538 (not read; unverified).
- S. G. Bobkov, [*Proximity of probability distributions in terms of Fourier–Stieltjes transforms*](https://www-users.cse.umn.edu/~bobko001/papers/2016_Rus.Math.Surveys_Smoothing.pdf), Russian Mathematical Surveys 71:6 (2016), 1021–1079, §1, (1.2)–(1.3), p. 1022 and the convolution formula on p. 1023; §2, the estimate for the smoothed laws following (2.3), p. 1024.
- Rick Durrett, [*Probability: Theory and Examples*](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), fifth edition, Cambridge University Press (2019), author’s version 5 of 11 January 2019, §3.4.4, Lemma 3.4.18, p. 158 (smoothing comparison), and the bound just before (3.4.1), p. 159. The inversion used here is Bobkov’s (1.2), not the mean-zero Lemma 3.4.19.
