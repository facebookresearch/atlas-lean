# Neutral Wright–Fisher laws at cycle ends

Let $Y$ be the continuous neutral Wright–Fisher diffusion on $[0,1]$ started
at $x\in[0,1]$, with generator $L_0 f(y)=\tfrac12 y(1-y)f''(y)$. Let the
relative population size $\nu : [0,\infty)\to(0,\infty)$ be continuous with
period $T_0>0$. With $A(t)=\int_0^t ds/\nu(s)$ and $\nu_H=T_0/A(T_0)$,
compare the time-changed diffusion $X_t=Y_{A(t)}$ with the diffusion
$Z_t=Y_{t/\nu_H}$ at constant relative size $\nu_H$.

The entire sequences of allele frequencies at cycle ends have the same
law on $[0,1]^{\{0,1,2,\ldots\}}$ with its product Borel $\sigma$-algebra:

$$(X_{kT_0})_{k\ge 0}\ \overset{d}{=}\ (Y_{kT_0/\nu_H})_{k\ge 0}.$$

For $0<x<1$, the marginal laws of $X_t$ and $Z_t$ at a time $t\ge 0$
agree exactly when $A(t)=t/\nu_H$. They agree at every time in $[0,T_0]$
if and only if $\nu$ is constant.

For heterozygosity $H(y)=2y(1-y)$ and $0<x<1$, the long-run exponential
decay rates of its expectations agree, even when measured in continuous time:

$$\lim_{t\to\infty}-\frac{1}{t}\log \mathbb E[H(X_t)]
=\lim_{t\to\infty}-\frac{1}{t}\log \mathbb E[H(Z_t)]
=\frac{1}{\nu_H}.$$

For $x=0$ or $x=1$ both expectations vanish at every time.

## Depends on

- [Harmonic-mean clock for a periodic population](periodic-size-harmonic-mean-clock.md)
- [Time-changed neutral diffusion under deterministic population-size change](../../diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/time-changed-neutral-diffusion-under-determinist.md)

## Proof depends on

- [The neutral Wright–Fisher realization solves the martingale problem](../../diffusion-theory/construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/is-wright-fisher-solution-zero-modified.md)
- [Decay of heterozygosity under the neutral generator](../../diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-heterozygosity.md)

## Sources

The comparison of laws and decay rates is derived here, with the clock and
normalization of the linked neutral diffusion. For the genealogical notion
of effective size, see [random population-size fluctuations](../../effective-population-size/coalescent-effective-size-under-random-population-size-fluctuations.md).
