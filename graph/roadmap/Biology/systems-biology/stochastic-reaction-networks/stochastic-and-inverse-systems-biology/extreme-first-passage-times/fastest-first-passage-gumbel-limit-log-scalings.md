# Fastest first passage Gumbel limit, log scalings

Many independent searchers share one first passage time distribution. This page asks whether the fastest arrival time, as the number of searchers grows, can be centred and scaled by elementary expressions in logarithms and iterated logarithms of that number.

Let $\tau_1, \tau_2, \dots$ be independent and identically distributed nonnegative random variables (first passage times of independent diffusive searchers) with survival function $S(t) = \mathbb{P}(\tau_1 > t)$, and let

$$T_N = \min\{\tau_1, \dots, \tau_N\}$$

be the fastest first passage time among $N$ searchers. Assume the short-time behaviour

$$1 - S(t) \sim A\, t^{p}\, e^{-C/t} \quad \text{as } t \to 0^+,$$

for constants $A > 0$, $C > 0$ and $p \in \mathbb{R}$, where $f \sim g$ means $f/g \to 1$.

Say $X \sim \mathrm{Gumbel}(b, a)$ (location $b \in \mathbb{R}$, scale $a > 0$) when $\mathbb{P}(X > x) = \exp(-\exp((x - b)/a))$ for all $x \in \mathbb{R}$.

**Theorem (Lawley 2020, Theorem 2).** Under these assumptions, for every $p \in \mathbb{R}$,

$$\frac{T_N - b_N'}{a_N'} \xrightarrow{d} X \sim \mathrm{Gumbel}(0, 1) \quad \text{as } N \to \infty,$$

with the elementary rescalings

$$a_N' = \frac{C}{(\ln N)^2}, \qquad b_N' = \frac{C}{\ln N} + \frac{C p \ln(\ln N)}{(\ln N)^2} - \frac{C \ln(A C^{p})}{(\ln N)^2}.$$

## Depends on

None.

## Proof depends on

- [Fastest first passage Gumbel limit, Lambert W](fastest-first-passage-gumbel-limit-lambert-w.md)

## Expansion

Because the $\tau_n$ are independent, $\mathbb{P}(T_N > t) = S(t)^N$. The location $b_N$ solves $N(1 - S(b_N)) \approx 1$, i.e. $A b_N^{p} e^{-C/b_N} = 1/N$; expanding this equation for large $N$ gives the iterated-logarithm rescalings.

## Sources

- S. D. Lawley, "Distribution of extreme first passage times of diffusion", Journal of Mathematical Biology 80 (2020), 2301–2325, Theorem 2, <https://doi.org/10.1007/s00285-020-01496-9>.
