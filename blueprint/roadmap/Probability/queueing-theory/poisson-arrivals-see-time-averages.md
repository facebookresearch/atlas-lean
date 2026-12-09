# Poisson arrivals see time averages

Let $N$ be a Poisson process of rate $\lambda > 0$ with arrival times $0 < t_1 < t_2 < \cdots$, and let $X$ be a process on the same probability space with values in a metric space $S$, such as $\mathbb{R}^d$, whose paths are right-continuous with left limits. Assume the lack-of-anticipation condition: for every $t > 0$ the future increments $\{N(t+s) - N(t) : s \ge 0\}$ are independent of the joint past $\{(N(u), X(u)) : 0 \le u \le t\}$. Then for every bounded measurable $f : S \to \mathbb{R}$, almost surely

$$
\lim_{n \to \infty} \frac1n \sum_{k=1}^n f(X(t_k-)) = \lim_{t \to \infty} \frac1t \int_0^t f(X(s))\,ds,
$$

in the sense that if either limit exists then so does the other and they are equal. The arrivals see the left limits $X(t_k-)$, the state just before each arrival, and the statement is about them only: the process equal to $1$ exactly at the arrival epochs and $0$ elsewhere satisfies the independence condition and has $X(t_k-) = 0$, in agreement with its time average $0$, but $X(t_k) = 1$ for every $k$, so sampling the state at the arrival epochs themselves (for a process that is not right-continuous) can fail.

## Depends on

- [Poisson process](../point-processes/poisson-processes/is-poisson-process.md): Poisson processes.

## Proof depends on

- [Predictable integrals against a compensated Poisson process](compensated-poisson-integral.md)
- [Strong law for a compensated Poisson integral](compensated-poisson-integral-strong-law.md)
- [Elementary renewal theorem](../point-processes/renewal-processes/elementary-renewal-theorem.md)
- [Functional law of large numbers for the unit Poisson process](../point-processes/poisson-processes/functional-lln-and-clt-for-the-unit-poisson-proc.md)

## Proof sketch

Use the joint past of $N$ and $X$ as the filtration. Lack of anticipation makes $N$ a Poisson process relative to this filtration. The pre-arrival integrand is $H_s=f(X(s-))$: the left-limit process is adapted and left-continuous, hence predictable, and a measurable function of it is still predictable. This does not require $f(X)$ to have left limits. Since a càdlàg path has at most countably many jumps, $H_s=f(X(s))$ for Lebesgue-almost every $s$ on each path.

Write $B_t=t^{-1}\int_0^t f(X(s))\,ds$. The compensated integral is $M_t=\sum_{k=1}^{N(t)}f(X(t_k-))-\lambda tB_t$, and the strong law gives $M_t/t\to0$ almost surely. The renewal count law gives $N(t)/t\to\lambda$ (equivalently, rescale the unit-rate Poisson law). Once $N(t)>0$,

$$
\frac{1}{N(t)}\sum_{k=1}^{N(t)}f(X(t_k-))-B_t
=\frac{M_t/t}{N(t)/t}+\left(\frac{\lambda}{N(t)/t}-1\right)B_t\longrightarrow 0
\qquad\text{almost surely},
$$

because $|B_t|\le\|f\|_\infty$. No limit for $B_t$ was assumed. If the arrival averages converge, use $N(t)\to\infty$; if the time averages converge, evaluate at $t=t_n$, where $N(t_n)=n$.

## Sources

- K. Sigman, [*Continuous-time Markov chains*](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-CTMC.pdf), Columbia University, 2009, §1.15, Theorem 1.3, pp. 22–24 (lack of anticipation and the bounded-observable PASTA statement; proof omitted there).
- O. Kella and O. Boxma, [*Useful martingales for stochastic storage processes with Lévy-type input*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FEA409971092AE26F7D4EC674888E3F8/S0021900200119631a.pdf/useful-martingales-for-stochastic-storage-processes-with-levy-type-input.pdf), *Journal of Applied Probability* 50 (2013), §4, Lemma 4, (5), and Remark 2, pp. 447–448 (the change of normalization for bounded càdlàg observables).
