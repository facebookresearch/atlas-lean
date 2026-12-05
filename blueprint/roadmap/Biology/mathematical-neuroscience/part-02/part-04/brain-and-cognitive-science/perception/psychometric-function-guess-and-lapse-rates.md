# Psychometric function with guess and lapse rates

Guessing and lapses shift the lower and upper asymptotes of a behavioral response curve. A threshold must say whether it refers to the underlying sigmoid or to observed performance.

**Definition.** Let $F(\,\cdot\,; \alpha, \beta) : \mathbb{R} \to [0,1]$ be a sigmoid, continuous and strictly increasing on the part of its domain mapping onto $(0,1)$, differentiable at the threshold, with location parameter $\alpha$ and slope parameter $\beta$ (for example a cumulative Gaussian, logistic, Weibull or Gumbel distribution function). For a guess rate $\gamma \ge 0$ and a lapse rate $\lambda \ge 0$ with $\gamma + \lambda < 1$, the *psychometric function* with guess and lapse rates is

$$
\psi(x; \alpha, \beta, \gamma, \lambda) = \gamma + (1 - \gamma - \lambda)\, F(x; \alpha, \beta),
$$

the probability of a correct (forced-choice) or positive (yes/no) response at stimulus intensity $x$. Its *threshold* at performance level $p \in (0,1)$ is $F^{-1}(p; \alpha, \beta)$ and its *slope* there is the derivative of $F$ at that point; when no level is named, $p = 0.5$.

## Remarks

If $F$ has limits $0$ and $1$, then $\psi$ increases from the lower asymptote $\gamma$ to the upper asymptote $1 - \lambda$. In an $n$-alternative forced-choice task $\gamma$ is usually fixed at $1/n$; in a yes/no task it is the lower asymptote of the positive-response probability. The upper bound $1 - \lambda$ allows stimulus-independent errors (lapses) at arbitrarily high intensity; in a yes/no task $\lambda$ is the limiting miss probability at very high stimulus intensity, not the miss probability at every intensity.

Threshold and slope are defined through $F$, not $\psi$, so they describe the shape of the underlying sigmoid separately from guessing and lapsing. For 2AFC ($\gamma = 1/2$) the threshold $F^{-1}(0.5)$ is the intensity where $\psi = 0.75 - \lambda/2$, close to the 75%-correct point when $\lambda$ is small.

In the method of constant stimuli, with $n_i>0$ trials and observed proportion $y_i$ at intensity $x_i$ for $i = 1, \dots, K$, and responses modeled as independent Bernoulli trials, the log-likelihood used to fit $\theta = (\alpha, \beta, \gamma, \lambda)$ is, up to a term not depending on $\theta$,

$$
\ell(\theta) = \sum_{i=1}^{K} \Bigl[ n_i y_i \log \psi(x_i; \theta) + n_i (1 - y_i) \log\bigl(1 - \psi(x_i; \theta)\bigr) \Bigr].
$$

In the log score use the continuous convention $0\log 0=0$ for a zero count; a positive count with zero model probability gives log-likelihood $-\infty$.

Wichmann and Hill report that fixing $\lambda = 0$ when the observer does lapse biases maximum-likelihood estimates of threshold and slope, by an amount that depends on the sampling scheme, and that a free but tightly constrained $\lambda$ corrects this at little cost in parameter variability (their simulations use a flat prior on $0 \le \lambda \le 0.06$).

## Example

For a 2AFC task with $\gamma = 1/2$, $\lambda = 0.02$ and $F$ the cumulative Gaussian with mean $\alpha$ and standard deviation $\beta$, the curve rises from $0.5$ to $0.98$, the threshold is $x = \alpha$, and $\psi(\alpha) = 0.5 + 0.48 \cdot 0.5 = 0.74$. The slope of $F$ at threshold is $1/(\beta\sqrt{2\pi})$, while the slope of $\psi$ there is smaller by the factor $1 - \gamma - \lambda = 0.48$.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. A. Wichmann and N. J. Hill, "The psychometric function: I. Fitting, sampling, and goodness of fit", *Perception & Psychophysics* 63(8) (2001), 1293–1313: abstract and introduction (lapse bias and its correction by a constrained extra parameter), p. 1293; section "Fitting psychometric functions", Background, Equation 1 (the four-parameter form) and the interpretation of $\gamma$, $\lambda$, threshold and slope, p. 1294; Equation 2 (binomial log-likelihood), the prior on $\lambda$, and "Avoiding bias caused by observers' lapses", p. 1295.

- [Source text or publication record](https://pubmed.ncbi.nlm.nih.gov/11800458/).
