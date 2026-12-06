# Schottky shot-noise formula

A filtered current of independent charge carriers arriving as a Poisson stream has mean $q r \int g$ and variance $q^2 r \int g^2$; for a filter of unit DC gain and equivalent noise bandwidth $B$ this variance is $2q\bar I B$.

Let $q \ne 0$ be the carrier charge and $r > 0$ the mean arrival rate. Fix an observation time $t$ and a memory $T > 0$. Arrival times in $[t - T, t]$ form a [Poisson point process](../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md) $\eta$ with intensity $r$ times Lebesgue measure on that interval. A causal linear filter with measurable impulse response $g \ge 0$, vanishing outside $[0, T]$, with $0 < \int_0^T g < \infty$ and $\int_0^T g^2 < \infty$, produces the output

$$
X(t) = q \sum_{s \in \eta} g(t - s) = q\int g(t - s)\, \eta(ds).
$$

Let $\bar I = qr$ be the mean current, and define the equivalent noise bandwidth $B = \int_0^T g^2 \big/ \big(2(\int_0^T g)^2\big)$.

**Theorem.**

1. $\mathbb E[X(t)] = qr\int_0^T g$ (Campbell);
2. $\operatorname{Var}[X(t)] = q^2 r\int_0^T g^2$;
3. if $\int_0^T g = 1$ (unit DC gain), then $\mathbb E[X(t)] = \bar I$ and $\operatorname{Var}[X(t)] = 2q\bar I B$.

For the boxcar average $g = \mathbf 1_{[0, T]}/T$, $B = 1/(2T)$ and the variance is $q^2 r/T$. $B$ is the bandwidth of an ideal low-pass filter passing the same white-noise power, by Parseval. Carriers are assumed independent (no space-charge smoothing or correlations).

## Expansion

Part 1 is Campbell's formula applied to $s \mapsto q\,g(t - s)$ (for $q < 0$, to $|q|\,g$ and then a sign). Part 2 uses the second-moment identity $\mathbb E[\eta(f)^2] = \int f^2\,d\mu + (\int f\,d\mu)^2$ for a Poisson process with intensity $\mu$, which the Mecke equation gives through the second factorial moment measure $\mu \otimes \mu$; subtracting the squared mean leaves $\int f^2\,d\mu$. Part 3 is algebra: $q^2 r\int g^2 = 2q(qr)\cdot\tfrac12\int g^2$.

Statement prerequisites:

- [Poisson point process with finite intensity](../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)

Proof prerequisites:

- [Campbell's formula](../../../Probability/point-processes/poisson-point-processes/lintegral-lintegral.md)
- [Mecke equation](../../../Probability/point-processes/poisson-point-processes/lintegral-lintegral-mecke.md)

## Sources

- G. Last and M. Penrose, *Lectures on the Poisson Process*, version of 21 August 2017, [author's copy](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf), Proposition 2.7 (Campbell's formula), Theorem 4.1 (Mecke equation) and Eq. (4.26).
- MIT Department of Physics, *Johnson Noise and Shot Noise* (Junior Lab lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp43/), Eq. (16), $d\langle I^2\rangle = 2eI_{av}\,df$.
- W. Schottky, *Über spontane Stromschwankungen in verschiedenen Elektrizitätsleitern*, Annalen der Physik 362(23), 541–567 (1918), [doi:10.1002/andp.19183622304](https://doi.org/10.1002/andp.19183622304).
