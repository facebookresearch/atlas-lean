# Information-theoretic positional information of a morphogen readout

Positional information is defined quantitatively as the Shannon mutual information $I(X; G)$ between embryonic position $X$ and the noisy vector of morphogen or downstream gene-expression levels $G$, unifying precision across arbitrary nonlinear and multi-gene patterning channels.

**Definition.** Let an embryo be parametrized by position $X \in [0, L]$ ($L > 0$) distributed with prior density $p_X(x)$ (conventionally uniform $p_X(x) = 1/L$ for evenly spaced nuclei), and let $G \in \mathbb{R}^k$ ($k \ge 1$) be a random vector of morphogen or target-gene concentrations specified by a conditional density $P(g \mid x)$ with marginal density $P(g) = \int_0^L P(g \mid x)\, p_X(x)\, dx$.

1. **Positional information (in bits):** When the joint law is absolutely continuous with respect to $p_X \otimes P$ and the integral converges,

$$I(X; G) = \int_0^L p_X(x) \int_{\mathbb{R}^k} P(g \mid x)\, \log_2 \frac{P(g \mid x)}{P(g)}\, dg\, dx \ge 0.$$

2. **Small-noise Gaussian approximation:** For $k = 1$, a strictly monotone smooth mean profile $\bar{g}(x)$, uniform prior $p_X = 1/L$, and small local Gaussian noise $\sigma_g(x) \ll |\bar{g}'(x)| L$ inducing positional error $\sigma_x(x) = \sigma_g(x) / |\bar{g}'(x)|$, the **small-noise Gaussian positional-information approximation** is

$$I_{\mathrm{Gauss}}(X; G) = \log_2 L - \frac{1}{L} \int_0^L \log_2\!\bigl(\sqrt{2\pi e}\, \sigma_x(x)\bigr)\, dx.$$

## Depends on

- [Measure-theoretic mutual information](../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Positional error and optimal decay length of a morphogen gradient](positional-error-of-exponential-morphogen-gradient.md)

## Proof depends on

None.

## Sources

- J. O. Dubuis, G. Tkačik, E. F. Wieschaus, T. Gregor, and W. Bialek, "Positional information, in bits", *Proceedings of the National Academy of Sciences* 110(41) (2013), 16301–16308, Eqs. (1)–(4). <https://doi.org/10.1073/pnas.1315642110>
- G. Tkačik and T. Gregor, "The many bits of positional information", *Development* 148(2) (2021), dev176065, Box 1. <https://doi.org/10.1242/dev.176065>
