# Threshold-normalized 2AFC psychometric function

This page concerns the 2AFC psychometric function of an observer who passes each stimulus through a transducer and adds internal noise. It asks how this function can be written in terms of the threshold, so that the gain of the transducer and the spread of the noise need not be known.

**Model.** In a 2AFC task a pedestal stimulus of value $x$ and a target of value $x + \Delta x$, $\Delta x \ge 0$, are presented; the observer transduces each by a strictly increasing function $f$, adds internal noise and picks the larger internal value. The difference of the two noisy internal values is $f(x + \Delta x) - f(x)$ plus a noise sample with an even-symmetric density, whose CDF is $G$, and $G^{-1}$ denotes the inverse of $G$. The probability of a correct response is

$$P(\Delta x) = G\big(f(x+\Delta x) - f(x)\big),$$

which rises from $1/2$ at $\Delta x = 0$. Let the threshold $\Delta x_\theta > 0$ be the stimulus difference at which $P(\Delta x_\theta) = p_\theta$ for a chosen performance level $p_\theta \in (1/2, 1)$.

**Theorem.** (1) The psychometric function can be written
$$P(\Delta x) = G\!\left(G^{-1}(p_\theta)\,\frac{f(x+\Delta x) - f(x)}{f(x+\Delta x_\theta) - f(x)}\right).$$
(2) Replacing $f$ by $kf$, $k > 0$ (transducer gain), leaves this expression unchanged. (3) Replacing $G(z)$ by $G(z/k)$, $k > 0$ (noise spread), leaves it unchanged. With zero pedestal and $f(0) = 0$ it reduces to $P(\Delta x) = G\big(G^{-1}(p_\theta)\,f(\Delta x)/f(\Delta x_\theta)\big)$.

## Expansion

Evaluating the model at threshold gives $G^{-1}(p_\theta) = f(x + \Delta x_\theta) - f(x)$, so multiplying the argument of $G$ by $G^{-1}(p_\theta)/(f(x+\Delta x_\theta) - f(x)) = 1$ gives part (1). A gain $k$ cancels in the ratio, and rescaling the noise multiplies $G^{-1}$ by $k$ and divides the argument by $k$, which gives (2)–(3); hence any standard form of $f$ and $G$ can be used once the threshold is fixed. For a linear observer the psychometric function on a linear abscissa traces the positive half of the noise CDF.

## Sources

- K. A. May and J. A. Solomon, "Four theorems on the psychometric function", PLoS ONE 8(10) (2013) e74815, Theorem 1, <https://doi.org/10.1371/journal.pone.0074815>, PMCID PMC3790801.
