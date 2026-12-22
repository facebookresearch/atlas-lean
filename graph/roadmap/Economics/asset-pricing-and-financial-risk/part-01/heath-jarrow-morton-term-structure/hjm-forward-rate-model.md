# Heath–Jarrow–Morton forward-rate model

Let $(\Omega,\mathcal{F},(\mathcal{F}_t)_{t\ge 0},P)$ be a filtered probability space carrying a $d$-dimensional standard Brownian motion $W$, with $(\mathcal{F}_t)$ the augmented filtration of $W$, and fix a final date $\tau>0$. A forward-rate model is a family of processes $f(t,T)$, $0\le t\le T\le\tau$, with

$$
f(t,T)=f(0,T)+\int_0^t\alpha(s,T)\,ds+\int_0^t\sigma_f(s,T)\cdot dW_s,
$$

where the initial curve $T\mapsto f(0,T)$ is deterministic and continuous on $[0,\tau]$, and the drift $\alpha(s,T)$ and the $\mathbb{R}^d$-valued volatility $\sigma_f(s,T)$ are jointly measurable in $(s,T,\omega)$, adapted in $s$ for each $T$, and satisfy

$$
\int_0^T|\alpha(s,T)|\,ds<\infty,\qquad\int_0^T|\sigma_f(s,T)|^2\,ds<\infty\qquad\text{almost surely, for every }T\in[0,\tau].
$$

It is further required that, almost surely, $u\mapsto f(t,u)$ is integrable on $[t,\tau]$ for every $t$ and $t\mapsto f(t,t)$ is integrable on $[0,\tau]$. The price at time $t$ of the zero-coupon bond paying one unit at $T$, the short rate and the money-market account are

$$
p(t,T)=\exp\Bigl(-\int_t^T f(t,u)\,du\Bigr),\qquad r(t)=f(t,t),\qquad B(t)=\exp\Bigl(\int_0^t r(s)\,ds\Bigr).
$$

An equivalent martingale measure is a probability measure $Q$ on $\mathcal{F}_\tau$ equivalent to $P$ under which every discounted bond price $p(t,T)/B(t)$, $0\le t\le T$, is a martingale.

## Depends on

- [Multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Itô processes and their quadratic variation](../../../../Probability/stochastic-calculus/it-s-formula/ito-processes-and-their-quadratic-variation.md)

## Sources

- David Heath, Robert Jarrow and Andrew Morton, "Bond pricing and the term structure of interest rates: a new methodology for contingent claims valuation", *Econometrica* 60(1):77–105, 1992, [doi:10.2307/2951677](https://doi.org/10.2307/2951677).
