# Causal inference in multisensory perception: common cause versus segregation

A sound and a light might come from the same location or from two different sources. A Bayesian observer weights the fused and separate location estimates by the posterior probability of each account.

**Theorem.** Fix $\sigma_V, \sigma_A, \sigma_P > 0$, $\mu_P \in \mathbb{R}$ and $p_c \in (0,1)$. A visual measurement $x_V$ and an auditory measurement $x_A$ are generated as follows. A cause variable $C$ takes the value $1$ (common cause) with probability $p_c$ and $2$ (separate causes) otherwise. If $C = 1$, a single source location $s \sim N(\mu_P, \sigma_P^2)$ is drawn and $s_V = s_A = s$; if $C = 2$, the locations $s_V, s_A$ are drawn independently from $N(\mu_P, \sigma_P^2)$. Given the locations, $x_V \sim N(s_V, \sigma_V^2)$ and $x_A \sim N(s_A, \sigma_A^2)$ independently. Put

$$
D = \sigma_V^2 \sigma_A^2 + \sigma_V^2 \sigma_P^2 + \sigma_A^2 \sigma_P^2 .
$$

Then:

1. The likelihood of a common cause is

    $$
    p(x_V, x_A \mid C = 1) = \frac{1}{2\pi\sqrt{D}} \exp\!\left( -\frac{(x_V - x_A)^2 \sigma_P^2 + (x_V - \mu_P)^2 \sigma_A^2 + (x_A - \mu_P)^2 \sigma_V^2}{2D} \right).
    $$

2. The likelihood of separate causes is the product of the $N(\mu_P, \sigma_V^2 + \sigma_P^2)$ density at $x_V$ and the $N(\mu_P, \sigma_A^2 + \sigma_P^2)$ density at $x_A$.

3. The posterior probability of a common cause is

    $$
    p(C = 1 \mid x_V, x_A) = \frac{p_c\, p(x_V, x_A \mid C = 1)}{p_c\, p(x_V, x_A \mid C = 1) + (1 - p_c)\, p(x_V, x_A \mid C = 2)}.
    $$

4. The posterior mean of $s_A$ (the estimate minimizing expected squared error) is

    $$
    \hat s_A = p(C = 1 \mid x_V, x_A)\, \hat s_{C=1} + \bigl(1 - p(C = 1 \mid x_V, x_A)\bigr)\, \hat s_{A, C=2},
    $$

    where the fused and segregated estimates are

    $$
    \hat s_{C=1} = \frac{x_V/\sigma_V^2 + x_A/\sigma_A^2 + \mu_P/\sigma_P^2}{1/\sigma_V^2 + 1/\sigma_A^2 + 1/\sigma_P^2}, \qquad \hat s_{A, C=2} = \frac{x_A/\sigma_A^2 + \mu_P/\sigma_P^2}{1/\sigma_A^2 + 1/\sigma_P^2},
    $$

    and the posterior mean of $s_V$ is the same with $V$ and $A$ exchanged.

## Derivation

Given $C = 1$, $(x_V, x_A)$ is bivariate normal with mean $(\mu_P, \mu_P)$, variances $\sigma_V^2 + \sigma_P^2$ and $\sigma_A^2 + \sigma_P^2$, and covariance $\sigma_P^2$. Its covariance determinant is $D$, and with $u = x_V - \mu_P$, $v = x_A - \mu_P$ the quadratic form of the inverse covariance is

$$
\frac{(\sigma_A^2 + \sigma_P^2) u^2 - 2\sigma_P^2 uv + (\sigma_V^2 + \sigma_P^2) v^2}{D} = \frac{\sigma_P^2 (u - v)^2 + \sigma_A^2 u^2 + \sigma_V^2 v^2}{D},
$$

which gives item 1 because $u - v = x_V - x_A$. Given $C = 2$, $x_V$ and $x_A$ are independent sums of independent normals, which gives item 2. Item 3 is Bayes' rule. For item 4, given $C$ and the measurements the posterior of each location is normal, being proportional to a product of normal densities, and its mean is the precision-weighted average of the measurements and the prior mean that bear on that location; averaging over $C$ with the law of total expectation gives the formula.

## Remarks

The two limits are the classical models: $p_c \to 1$ gives forced fusion ($\hat s_A = \hat s_{C=1}$), which, in the subsequent diffuse-prior limit ($\sigma_P \to \infty$), is the [maximum-likelihood combination of cues](maximum-likelihood-cue-combination.md); $p_c \to 0$ gives full segregation ($\hat s_A = \hat s_{A,C=2}$). For $0 < p_c < 1$ the weight $p(C = 1 \mid x_V, x_A)$ depends nonlinearly on the measurements, so $\hat s_A$ is not a linear combination of $x_V$ and $x_A$: the probability of fusion depends on the actual measurements, not just the cue variances.

## Example

Take $\sigma_V = 1$, $\sigma_A = 2$, $\sigma_P = 10$, $\mu_P = 0$ and $p_c = 1/2$. With $x_V = 0$ and $x_A = 1$, the posterior probability of a common cause is about $0.81$; the fused estimate is $\hat s_{C=1} \approx 0.198$, the segregated one $\hat s_{A,C=2} \approx 0.962$, and $\hat s_A \approx 0.347$, so the sound is pulled strongly toward the light. With $x_V = 0$ and $x_A = 8$, the posterior probability falls to about $0.010$ and $\hat s_A \approx 7.63$, close to the segregated estimate $7.69$ rather than the fused estimate $1.59$.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. P. Körding, U. Beierholm, W. J. Ma, S. Quartz, J. B. Tenenbaum and L. Shams, "Causal inference in multisensory perception", *PLoS ONE* 2(9) (2007), e943: Results, "Causal Bayesian inference" and Figure 1 (common-cause and separate-cause structures); Methods, "Generative model" (prior mean $0$, so $\mu_P = 0$ there, while Equations 4, 11 and 12 carry a general prior mean $\mu_P$), "Estimating the probability of a common cause", Equations 1–6, and "Optimally estimating the position", Equations 7–12 (squared-error cost, posterior-mean estimates as a mixture of the fused and segregated estimates, nonlinearity of the combined estimate).

- [Source text or publication record](https://doi.org/10.1371/journal.pone.0000943).
