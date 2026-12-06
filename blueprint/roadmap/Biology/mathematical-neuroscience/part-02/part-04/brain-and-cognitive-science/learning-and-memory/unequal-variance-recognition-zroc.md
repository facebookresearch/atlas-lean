# Linear zROC of the unequal-variance recognition model

In the unequal-variance signal-detection model of recognition memory, new and old items produce Gaussian memory-strength distributions with potentially different variances. Moving the old/new criterion traces an ROC whose $z$-transform is an exact straight line, with slope $1/\sigma$ and intercept $\mu/\sigma$.

## Setting and conventions

- $\Phi:\mathbb{R}\to(0,1)$ is the standard normal cumulative distribution function. It is continuous and strictly increasing, so its inverse $z=\Phi^{-1}:(0,1)\to\mathbb{R}$ exists.
- Memory strength $X$ of a **new** (lure) item has distribution $N(0,1)$. This fixes the origin and unit of the strength axis.
- Memory strength $X$ of an **old** (studied) item has distribution $N(\mu,\sigma^2)$, with $\mu\in\mathbb{R}$ and finite variance $\sigma^2$, where $\sigma>0$. The old-item variance $\sigma^2$ need not equal the new-item variance $1$.
- A response uses one fixed criterion $c\in\mathbb{R}$. The participant says "old" exactly when $X>c$. In a rating experiment, each confidence boundary $c_1<c_2<\dots<c_k$ is a separate fixed criterion, and each gives one ROC point.
- The false-alarm rate is $F(c)=P(X>c\mid\text{new})$. The hit rate is $H(c)=P(X>c\mid\text{old})$.

## Theorem

Assume the setting above, with $\sigma>0$ and $c\in\mathbb{R}$ finite. Then

$$
F(c)=\Phi(-c),\qquad H(c)=\Phi\!\left(\frac{\mu-c}{\sigma}\right).
$$

Both rates lie strictly in $(0,1)$, so $z(F(c))$ and $z(H(c))$ are finite. They satisfy

$$
z(H)=\frac{\mu}{\sigma}+\frac{1}{\sigma}\,z(F)
$$

for every criterion $c\in\mathbb{R}$.

As $c$ ranges over $\mathbb{R}$, the $z$-transformed ROC is the entire line with slope $1/\sigma>0$ and intercept $\mu/\sigma$. The slope therefore recovers the ratio of standard deviations, new to old. The intercept is the mean separation measured in old-item standard deviations.

Two consequences follow:

- $\sigma=1/\text{slope}$.
- $\mu=\text{intercept}/\text{slope}$.

The [equal-variance observer](../perception/yes-no-sensitivity-and-bias.md) is the special case $\sigma=1$. There the zROC has unit slope and intercept $d'=\mu$.

**Endpoints.** The limits $c\to\pm\infty$ send $(F,H)$ to $(0,0)$ or $(1,1)$, where $z$ is undefined. These endpoints are not points of the zROC line. The statement is about finite criteria only.

## Proof

For a new item, $X\sim N(0,1)$. Therefore

$$
F(c)=1-\Phi(c)=\Phi(-c).
$$

This uses the symmetry $1-\Phi(t)=\Phi(-t)$.

For an old item, $(X-\mu)/\sigma\sim N(0,1)$. Because $\sigma>0$, dividing by $\sigma$ preserves the inequality, so

$$
H(c)=P\!\left(\frac{X-\mu}{\sigma}>\frac{c-\mu}{\sigma}\right)=\Phi\!\left(\frac{\mu-c}{\sigma}\right).
$$

Since $c$ is finite and $\sigma>0$, both arguments of $\Phi$ are finite real numbers. Hence $F,H\in(0,1)$. Applying $z=\Phi^{-1}$ gives

$$
z(F)=-c,\qquad z(H)=\frac{\mu-c}{\sigma}.
$$

Substitute $c=-z(F)$ into the second equation:

$$
z(H)=\frac{\mu}{\sigma}+\frac{z(F)}{\sigma}.
$$

The map $c\mapsto z(F)=-c$ is a bijection of $\mathbb{R}$. So every point of the line arises from exactly one criterion.

## Worked example: two criteria

Take $\mu=1.5$ and $\sigma=1.25$, so $\sigma^2=1.5625$. The predicted slope and intercept are:

- slope $1/\sigma=0.8$;
- intercept $\mu/\sigma=1.2$.

Use two fixed criteria, $c_1=0.5$ (lenient) and $c_2=1.0$ (strict).

| Criterion | $z(F)=-c$ | $F=\Phi(-c)$ | $z(H)=(\mu-c)/\sigma$ | $H$ |
|---|---|---|---|---|
| $c_1=0.5$ | $-0.5$ | $0.3085$ | $0.8$ | $0.7881$ |
| $c_2=1.0$ | $-1.0$ | $0.1587$ | $0.4$ | $0.6554$ |

**Slope.** The slope through the two $z$-points is

$$
\frac{0.8-0.4}{-0.5-(-1.0)}=\frac{0.4}{0.5}=0.8.
$$

**Intercept.** Each point satisfies the predicted line:

- $1.2+0.8\cdot(-0.5)=0.8$;
- $1.2+0.8\cdot(-1.0)=0.4$.

So the intercept is $1.2$.

**Inverting the fit.** The slope and intercept recover the model parameters:

- $\sigma=1/0.8=1.25$;
- $\mu=1.2/0.8=1.5$.

Here the old-item distribution is wider than the new-item distribution ($\sigma^2=1.5625>1$), and this shows up as a slope below $1$. An analysis that assumed equal variances would read $d'$ off a single point. It would get $z(H)-z(F)=1.3$ at $c_1$ but $1.4$ at $c_2$. Within this Gaussian family, the difference reflects the unequal variances.

## Remarks

- The [symmetric two-high-threshold model](old-new-recognition.md) gives a straight line in *ordinary* hit/false-alarm coordinates as guessing bias varies with detection fixed. The unequal-variance Gaussian model gives a straight line after the normal-score transform instead.

- **Alternative normalizations.** The normalization of new items to $N(0,1)$ is a convention. If new items are $N(\mu_N,\sigma_N^2)$ and old items are $N(\mu_O,\sigma_O^2)$, with $\sigma_N,\sigma_O>0$, the same argument gives slope $\sigma_N/\sigma_O$ and intercept $(\mu_O-\mu_N)/\sigma_O$.
- **What the model does and does not imply.** The theorem says only that the zROC is linear and how the line encodes the model parameters. It does not predict any particular slope. Observed recognition zROC slopes are empirical, and they vary across studies, materials and participants.
- **Fit to data.** A departure from linearity beyond sampling uncertainty challenges this Gaussian model; curvature in a finite sample alone is not a population-level contradiction.

## Expansion

Statement prerequisites:

- [Standard normal cumulative distribution](../../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

Proof prerequisites:

- [Standard normal cumulative distribution](../../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

## Sources

- H. Stanislaw and N. Todorov, [“Calculation of signal detection theory measures”](https://doi.org/10.3758/BF03207704), *Behavior Research Methods, Instruments, & Computers* 31 (1999), pp. 141–143, normal-score ROC and standard-deviation ratio.
- J. J. Starns et al., [“Evaluating the unequal-variance and dual-process explanations of zROC slopes with response time data and the diffusion model”](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257827/), *Cognitive Psychology* (2012), “Accuracy Models and ROCs,” Fig. 1 and the description of the unequal-variance model: normalization to lure strengths and the slope $1/\sigma$.
