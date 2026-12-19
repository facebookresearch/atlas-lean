# Imbens-Newey control-variable identification in nonseparable triangular models

Imbens and Newey showed that in triangular models with a first stage strictly monotone in a scalar disturbance, the conditional CDF of the endogenous regressor given the instrument is a control variable, identifying average and quantile structural functions without additivity.

**Setting.** $y=g(x,\varepsilon)$ and $x=h(z,\eta)$ with $x$ scalar and continuously distributed, $h(z,\cdot)$ strictly increasing in a scalar continuously distributed $\eta$, $\varepsilon$ of arbitrary dimension, and $(\varepsilon,\eta)$ independent of $z$. Define $V=F_{X\mid Z}(x\mid z)$. For identification at $P_X$-almost every $x$, assume the marginal uniform law of $V$ is absolutely continuous with respect to $P_{V\mid X=x}$ at those $x$ and $E|g(x,\varepsilon)|<\infty$ for the mean formula. Identification at a specified null-probability $x$ additionally requires conditions that identify the needed conditional-law version there, such as continuity and local overlap.

**Theorem (Imbens and Newey 2009).** $V=F_\eta(\eta)$ is uniformly distributed on $[0,1]$, and $x$ is independent of $\varepsilon$ conditional on $V$. Consequently, at any $x$ satisfying common support, the average structural function is identified as

$$
\mu(x)=\int g(x,e)\,dF_\varepsilon(e)=\int_0^1\mathbb{E}[y\mid X=x,V=v]\,dv,
$$

the quantile structural function $q(\tau,x)$, the $\tau$-quantile of $g(x,\varepsilon)$, is identified by inverting $y\mapsto\int_0^1\Pr(Y\le y\mid X=x,V=v)\,dv$, and derivatives are identified where the functions are identified on a neighborhood and differentiability and valid differentiation conditions hold (including a positive density at a differentiable quantile). Without common support, the known CDF contribution can be bounded by assigning conditional probabilities between zero and one on the missing region; analogous finite mean bounds require known finite outcome bounds there.

## Expansion

- Show $F_{X\mid Z}(h(z,\eta)\mid z)=F_\eta(\eta)$ by strict monotonicity and independence, so $V$ is a one-to-one function of $\eta$.
- Deduce conditional independence of $x$ and $\varepsilon$ given $V$ from independence of $(\varepsilon,\eta)$ and $z$.
- Integrate conditional means and CDFs over the marginal of $V$ under common support to identify the structural functions.

## Depends on

- [Nonadditive model with a monotone unobservable](../../nonseparable-and-quantile-models/nonadditive-random-functions/nonadditive-model.md)

## Proof depends on

None.

## Sources

- [G. W. Imbens and W. K. Newey, Identification and Estimation of Triangular Simultaneous Equations Models Without Additivity, Econometrica 77 (2009), 1481-1512](https://doi.org/10.3982/ecta7108)
