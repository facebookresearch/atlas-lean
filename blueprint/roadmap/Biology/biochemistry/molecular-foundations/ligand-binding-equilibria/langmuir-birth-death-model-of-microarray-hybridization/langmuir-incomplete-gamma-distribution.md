# Langmuir–incomplete gamma distribution

The Langmuir–incomplete gamma distribution $LIG(\alpha, \beta)$ on $(0, 1]$ is a mixture of a gamma distribution truncated to $(0, 1)$ and a point mass at the saturated state $1$, with mean $\alpha / \beta$.

**Definition.** Let $\alpha, \beta \in \mathbb{R}$ satisfy $\beta > \alpha > 0$. Define the lower incomplete gamma function

$$
\Gamma(\alpha, \beta) = \int_0^\beta s^{\alpha - 1} e^{-s}\,ds > 0.
$$

Let $IG(\alpha, \beta, 1)$ denote the probability distribution on $(0, 1)$ with Lebesgue density

$$
f_{\alpha, \beta}(x) = \Gamma(\alpha, \beta)^{-1}\,\beta^\alpha x^{\alpha - 1} e^{-\beta x}, \qquad x \in (0, 1),
$$

and $f_{\alpha, \beta}(x) = 0$ for $x \notin (0, 1)$, and let $F_{\alpha, \beta}$ be its cumulative distribution function. Define the boundary atom weight

$$
\pi_{\alpha, \beta} = \frac{\beta^\alpha}{\beta^\alpha + \Gamma(\alpha, \beta)(\beta - \alpha) e^{\beta}} \in (0, 1).
$$

The **Langmuir–incomplete gamma distribution** $LIG(\alpha, \beta)$ is the probability distribution on $(0, 1]$ whose cumulative distribution function is the mixture

$$
G = (1 - \pi_{\alpha, \beta}) F_{\alpha, \beta} + \pi_{\alpha, \beta}\,\delta_1,
$$

where $\delta_1$ is the cumulative distribution function of the unit point mass concentrated at $1$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source denotes the **lower** incomplete gamma integral $\int_0^\beta s^{\alpha - 1} e^{-s}\,ds$ by $\Gamma(\alpha, \beta)$ (whereas other texts write $\gamma(\alpha, \beta)$ for the lower and $\Gamma(\alpha, \beta)$ for the upper incomplete gamma function).

## Expansion

Changing variables $s = \beta x$ confirms $\int_0^1 f_{\alpha, \beta}(x)\,dx = 1$, and $\beta > \alpha > 0$ ensures $\Gamma(\alpha, \beta) > 0$, $\beta - \alpha > 0$, and $\pi_{\alpha, \beta} \in (0, 1)$.

## Related topics

- [Moment recursion for the Langmuir–incomplete gamma distribution](moment-recursion-for-the-langmuir-incomplete-gamma-distribution.md) derives the linear moment recurrence and mean $\alpha / \beta$ of $LIG(\alpha, \beta)$.
- [Limit theorem for stationary distributions of Langmuir birth–death processes](limit-theorem-for-stationary-langmuir-birth-death-processes.md) obtains $LIG(a, b)$ as the large-$N$ stationary limit of $M_1$ and $LIG(b - a, b)$ as the limit of $1 - Y_N^{(2)}$ for $M_2$.

## Sources

- Grzegorz A. Rempala and Iwona Pawlikowska, "Limit theorems for hybridization reactions on oligonucleotide microarrays", *Journal of Multivariate Analysis* 99(9) (2008), 2082–2095, <https://doi.org/10.1016/j.jmva.2008.02.014>; section and definition locators verified in the authors' manuscript arXiv:0802.1192v1 (2008), Section 3 (Definition 3.1), <https://doi.org/10.48550/arXiv.0802.1192>.
