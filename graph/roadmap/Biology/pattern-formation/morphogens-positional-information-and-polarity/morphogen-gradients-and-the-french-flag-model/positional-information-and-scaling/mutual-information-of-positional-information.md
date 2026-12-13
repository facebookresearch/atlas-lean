# Information-theoretic positional information of a morphogen readout

Positional information is the average, over position in an embryo, of the information that a noisy vector of morphogen or gene-expression levels carries about that position, written as a nested integral of the readout densities.

Let $k$ be a natural number and $L$ a real number, let $p_X : \mathbb{R} \to \mathbb{R}$ be a prior density of position, and let $P(g \mid x)$, for $x \in \mathbb{R}$ and $g \in \mathbb{R}^k$, be a conditional readout density, with [marginal readout density](marginal-density.md) $P(g) = \int_{[0, L]} P(g \mid x)\, p_X(x)\, dx$. The **positional information**, in bits, is

$$I = \int_{[0, L]} p_X(x) \int_{\mathbb{R}^k} P(g \mid x)\, \log_2 \frac{P(g \mid x)}{P(g)}\, dg\, dx,$$

where $\log_2 t$ means $\log_2 |t|$ for $t \ne 0$ and $\log_2 0 = 0$, a quotient with denominator $0$ is $0$, and the integral of a non-integrable function is $0$.

## Remarks

**The source's claims beyond the statement above.** Dubuis, Tkačik, Wieschaus, Gregor and Bialek, section "Quantifying Information", after Eq. 5: "This average information is called the mutual information between g and x." (italics not reproduced) Tkačik and Gregor, Box 1: "Despite its unusual notation, I(X;Y) is not a function but a single non-negative number, the units of which are ‘bits’ (see Box 4)." (italics not reproduced) After Eqn 1: "Angular brackets indicate an average over all locations x, assuming that cells or nuclei are uniformly distributed over the coordinate x." (italics not reproduced)

## Related topics

- [Small-noise Gaussian approximation to positional information](small-noise-gaussian-approximation-to-positional-information.md)
- [Measure-theoretic mutual information](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)

## Sources

- J. O. Dubuis, G. Tkačik, E. F. Wieschaus, T. Gregor, and W. Bialek, "Positional information, in bits", *Proceedings of the National Academy of Sciences* 110(41) (2013), 16301–16308, section "Quantifying Information", Eqs. 4–6. <https://doi.org/10.1073/pnas.1315642110>
- G. Tkačik and T. Gregor, "The many bits of positional information", *Development* 148(2) (2021), dev176065, Box 1 and Eqn 1. <https://doi.org/10.1242/dev.176065>
