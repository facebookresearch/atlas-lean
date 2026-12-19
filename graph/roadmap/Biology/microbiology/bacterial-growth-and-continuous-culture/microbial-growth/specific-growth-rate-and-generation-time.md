# Specific growth rate of exponential growth is ln 2 over the generation time

Let $I$ be a nonempty open time interval and $t_0\in I$. Let $N(t)=N_0 2^{(t-t_0)/g}$ with $N_0>0$ and $g>0$ be a population in
[exponential growth with generation time](generation-time.md) $g$ on $I$. Then $N$ is
differentiable on $I$ and its specific (per-capita) growth rate is constant,

$$\frac{1}{N(t)} \frac{dN}{dt}(t) = \mu = \frac{\ln 2}{g} \qquad (t \in I).$$

Conversely, if $N:I\to(0,\infty)$ is differentiable and satisfies $dN/dt=\mu N$ for a constant $\mu>0$, then for every
$t_0\in I$ it has the form $N(t)=N(t_0)2^{(t-t_0)/g}$ on $I$, with $g=\ln 2/\mu$. In particular,
$N(t+g)=2N(t)$ whenever $t,t+g\in I$.

The relation holds during balanced exponential growth with a positive, constant per-capita rate. Other phases of a
[batch culture](growth-phases-of-a-batch-culture.md) need not satisfy that assumption: the rate may vary, a stationary population
may have zero net growth, and an exponentially declining population has a negative constant rate rather than a positive
doubling rate. No positive generation time is defined by this model in those cases.

## Depends on

- [Generation time in exponential growth](generation-time.md), for $N(t)=N(t_0)2^{(t-t_0)/g}$

## Proof depends on

## Sources

- N. Parker, M. Schneegurt, A.-H. Thi Tu, P. Lister and B. M. Forster, *Microbiology*, OpenStax, 2016: Section 9.1, How Microbes Grow, "Generation Time" and "The Log Phase" ($N_n = N_0 2^n$; constant growth rate during the log phase; semilogarithmic plot of log-phase growth is linear), <https://openstax.org/books/microbiology/pages/9-1-how-microbes-grow>.
