# Power-distributed catastrophe impacts

In the [multiple-catastrophe model](multiple-catastrophe-model-and-willingness-to-pay.md), with $\eta > 1$, suppose that for each type $i$ the fraction of consumption remaining after a catastrophe, $z_i = e^{-\varphi_{i,1}} \in (0, 1]$, has the power density

$$
b_i(z) = \beta_i z^{\beta_i - 1}, \qquad 0 < z \le 1,
$$

with parameter $\beta_i > 0$.

**Theorem.**

1. Each $b_i$ is a probability density on $(0, 1]$, with $\mathbb{E}\, z_i = \beta_i/(\beta_i + 1)$ and

    $$
    \operatorname{Var} z_i = \beta_i/\big((\beta_i + 2)(\beta_i + 1)^2\big).
    $$

2. For real $\theta$, $\mathbb{E}\, e^{-\theta\varphi_{i,1}} = \beta_i/(\beta_i + \theta)$ if $\beta_i + \theta > 0$, and $= +\infty$ if $\beta_i + \theta \le 0$.
3. If $\beta_i > \eta - 1$ for every type $i$, then

    $$
    \kappa(1 - \eta) = g(1 - \eta) - \sum_{i=1}^N \frac{\lambda_i (1 - \eta)}{\beta_i - \eta + 1},
    $$

    with a term with $\lambda_i = 0$ read as $0$, and welfare is finite exactly when this value is less than $\delta$.

4. If $\lambda_i > 0$ and $\beta_i \le \eta - 1$ for some $i$, then $\kappa(1 - \eta) = +\infty$ and welfare is not finite. So the standing assumption $\delta - \kappa(1 - \eta) > 0$ forces $\beta_i > \eta - 1$ for every type with $\lambda_i > 0$: catastrophes cannot be too fat-tailed.
5. If $\lambda_i > 0$, the type-$i$ term $\lambda_i(\eta - 1)/(\beta_i - \eta + 1)$ of $\kappa(1-\eta)$ tends to $+\infty$ as $\eta \uparrow \beta_i + 1$.

**Proof.** *The power integral.* For real $s$, let $g_s(z) = z^{s-1}$ for $z \in (0, 1]$ and $g_s(z) = 0$ otherwise, and write

$$
I(s) = \int_{(0, 1]} z^{s-1}\, dz = \int_{\mathbb{R}} g_s\, dz \in [0, \infty]
$$

for the [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md) of the nonnegative function $g_s$ with respect to Lebesgue measure on $\mathbb{R}$. If $s > 0$, then $r = s - 1 > -1$, so by [derivatives and integrals of power laws](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md) the function $z^{s-1}$ is interval integrable on $[0, 1]$ and $\int_0^1 z^{s-1}\, dz = 1/s$. The interval integral from $0$ to $1$ is the integral over $(0, 1]$, that is, $\int_{\mathbb{R}} g_s$. For a nonnegative integrable function the integral defined on the Lebesgue integral page as $\int f^+ - \int f^-$ has $f^- = 0$, so it is the integral in $[0, \infty]$. Hence

$$
I(s) = \frac{1}{s} \qquad (s > 0).
$$

If $s \le 0$, fix $t \in (0, 1]$. For $z \in (0, 1]$ we have $s - 1 \le t - 1$ and $0 < z \le 1$, so $z^{s-1} \ge z^{t-1}$. For $z \notin (0, 1]$ both $g_s(z)$ and $g_t(z)$ are $0$. So $g_s \ge g_t$ at every point of $\mathbb{R}$, and by [monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md), $I(s) \ge I(t) = 1/t$. Letting $t \downarrow 0$ gives $I(s) = +\infty$.

*Scaling by $\beta_i$.* For $c > 0$ put

$$
J_c(s) = \int_{(0,1]} c\, z^{s-1}\, dz = \int_{\mathbb{R}} c\, g_s\, dz.
$$

If $s > 0$, the function $g_s$ is integrable, so by [homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md) $J_c(s) = c/s$. If $s \le 0$, then $c\, g_s \ge c\, g_t$ at every point for each $t \in (0, 1]$, as above, so by monotonicity $J_c(s) \ge c/t$ for every such $t$, and $J_c(s) = +\infty$.

*Part 1.* Since $b_i(z) = \beta_i z^{\beta_i - 1}$, $\int_{(0,1]} b_i = J_{\beta_i}(\beta_i) = \beta_i/\beta_i = 1$. Likewise

$$
\mathbb{E}\, z_i^k = \int_{(0,1]} z^k b_i(z)\, dz = J_{\beta_i}(\beta_i + k),
$$

and $k = 1, 2$ give $\mathbb{E}\, z_i = \beta_i/(\beta_i + 1)$ and $\mathbb{E}\, z_i^2 = \beta_i/(\beta_i + 2)$. Hence

$$
\operatorname{Var} z_i = \frac{\beta_i}{\beta_i + 2} - \frac{\beta_i^2}{(\beta_i + 1)^2} = \frac{\beta_i\big((\beta_i + 1)^2 - \beta_i(\beta_i + 2)\big)}{(\beta_i + 2)(\beta_i + 1)^2} = \frac{\beta_i}{(\beta_i + 2)(\beta_i + 1)^2}.
$$

*Part 2.* $e^{-\theta\varphi_{i,1}} = z_i^\theta$, so

$$
\mathbb{E}\, e^{-\theta\varphi_{i,1}} = \int_{(0,1]} \beta_i z^{\beta_i + \theta - 1}\, dz = J_{\beta_i}(\beta_i + \theta).
$$

This is $\beta_i/(\beta_i + \theta)$ if $\beta_i + \theta > 0$, and $+\infty$ otherwise.

*Part 3.* At $\theta = 1 - \eta$, a type with $\lambda_i > 0$ has $\beta_i + \theta = \beta_i - \eta + 1 > 0$, so its term is

$$
\lambda_i\Big(\frac{\beta_i}{\beta_i - \eta + 1} - 1\Big) = \frac{\lambda_i(\eta - 1)}{\beta_i - \eta + 1} = -\frac{\lambda_i(1 - \eta)}{\beta_i - \eta + 1}.
$$

The finiteness criterion is that of the model page: welfare is finite exactly when $\delta - \kappa(1-\eta) > 0$.

*Part 4.* Here the type-$i$ term is $\lambda_i \cdot (+\infty - 1) = +\infty$ by part 2. Every other term is at least $-\lambda_j > -\infty$, because $\mathbb{E}\, e^{-\theta\varphi_{j,1}} > 0$. So $\kappa(1 - \eta) = +\infty$, and by the model page welfare is not finite.

*Part 5.* As $\eta \uparrow \beta_i + 1$, the numerator $\lambda_i(\eta - 1)$ tends to $\lambda_i\beta_i > 0$ and the denominator $\beta_i - \eta + 1$ decreases to $0$ through positive values.

## Depends on

- [Multiple-catastrophe consumption model and willingness to pay](multiple-catastrophe-model-and-willingness-to-pay.md)

## Proof depends on

- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Derivatives and integrals of power laws](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)
- [Monotonicity of the Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Homogeneity of the Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section V (Some Rough Numbers): the power distribution (25) for $z_i = e^{-\varphi_i}$ with $\beta_i > 0$, $\mathbb{E}(e^{-\varphi_i\theta}) = \beta_i/(\beta_i + \theta)$, the CGF (26), its blow-up as $\eta \to 1 + \min_i \beta_i$, the requirement $\beta_i > \eta - 1$, and footnote 18 (mean and variance of $z_i$) (accepted manuscript, PDF page 30, printed page 28). The calibration in Table 1 and the numerical results are not stated. The source's requirement $\beta_i > \eta - 1$ for all $i$ is the hypothesis of part 3.
