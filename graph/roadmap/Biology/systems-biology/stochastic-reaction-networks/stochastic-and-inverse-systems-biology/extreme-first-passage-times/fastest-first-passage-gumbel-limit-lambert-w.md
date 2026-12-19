# Fastest first passage Gumbel limit, Lambert W

Many independent searchers share one first passage time distribution. This page asks how the fastest arrival time behaves as the number of searchers grows, once it is centred and scaled by constants written with the Lambert $W$ function.

Let $\tau_1, \tau_2, \dots$ be independent and identically distributed nonnegative random variables (first passage times of independent diffusive searchers) with survival function $S(t) = \mathbb{P}(\tau_1 > t)$, and let

$$T_N = \min\{\tau_1, \dots, \tau_N\}$$

be the fastest first passage time among $N$ searchers. Assume the short-time behaviour

$$1 - S(t) \sim A\, t^{p}\, e^{-C/t} \quad \text{as } t \to 0^+,$$

for constants $A > 0$, $C > 0$ and $p \in \mathbb{R}$, where $f \sim g$ means $f/g \to 1$.

Say $X \sim \mathrm{Gumbel}(b, a)$ (location $b \in \mathbb{R}$, scale $a > 0$) when $\mathbb{P}(X > x) = \exp(-\exp((x - b)/a))$ for all $x \in \mathbb{R}$.

**Theorem (Lawley 2020, Theorem 1).** Under these assumptions,

$$\frac{T_N - b_N}{a_N} \xrightarrow{d} X \sim \mathrm{Gumbel}(0, 1) \quad \text{as } N \to \infty,$$

where, if $p = 0$,

$$b_N = \frac{C}{\ln(AN)}, \qquad a_N = \frac{b_N}{\ln(AN)},$$

and, if $p \neq 0$,

$$b_N = \frac{C}{p\, W}, \qquad a_N = \frac{b_N}{p\,(1 + W)}, \qquad W = \begin{cases} W_0\!\left(\tfrac{C}{p} (AN)^{1/p}\right), & p > 0,\\[2pt] W_{-1}\!\left(\tfrac{C}{p} (AN)^{1/p}\right), & p < 0,\end{cases}$$

with $W_0$ and $W_{-1}$ the principal and lower branches of the Lambert $W$ function: for $x > -e^{-1}$, $W_0(x)$ is the unique $y > -1$ with $y e^y = x$, and for $-e^{-1} \le x < 0$, $W_{-1}(x)$ is the unique $y \le -1$ with $y e^y = x$. For $p < 0$ the argument $\tfrac{C}{p}(AN)^{1/p}$ is negative and tends to $0$, so it lies in $[-e^{-1}, 0)$ for all large $N$, and $b_N$, $a_N$ are defined for those $N$.

## Depends on

- [Principal-branch preimages of the Lambert map](../../../../../Analysis/special-functions/elementary-transcendental-functions/lambert-w-function/exists-unique-lambert-map-preimage.md)
- [Lower-branch preimages of the Lambert map](../../../../../Analysis/special-functions/elementary-transcendental-functions/lambert-w-function/exists-unique-lambert-map-lower-preimage.md)

## Proof depends on

None.

## Expansion

Because the $\tau_n$ are independent, $\mathbb{P}(T_N > t) = S(t)^N$. Since $1 - S(t) = e^{-C/t + \ln(A t^p) + o(1)}$ as $t \to 0^+$, the minimum is governed by the extreme left tail of $\tau_1$. The tail lies in the Gumbel domain of attraction for minima, and the location $b_N$ solves $N(1 - S(b_N)) \approx 1$, i.e. $A b_N^{p} e^{-C/b_N} = 1/N$; solving this equation in closed form gives the Lambert $W$ expressions.

## Sources

- S. D. Lawley, "Distribution of extreme first passage times of diffusion", Journal of Mathematical Biology 80 (2020), 2301–2325, Theorem 1, <https://doi.org/10.1007/s00285-020-01496-9>.
