# Normal approximation for binomial counts in the moderate-deviation range

Let $0 < p < 1$ and $q = 1 - p$, and for each $N \ge 1$ let $z_N$ be the sum of $N$ independent random variables, each equal to $1$ with probability $p$ and to $0$ with probability $q$. Let $B(N) > 0$ satisfy $B(N)/N^{2/3} \to 0$ as $N \to \infty$; when $p = 1/2$ it is enough that $B(N)/N^{3/4} \to 0$. Write $a_N \sim b_N$ when $a_N / b_N \to 1$.

**Lemma.** As $N \to \infty$:

1. (local form) uniformly over the integers $k$ with $|k - Np| < B(N)$,

    $$
    P(z_N = k) \sim \frac{1}{\sqrt{2\pi p q N}} \int_{k - Np - 1/2}^{k - Np + 1/2} \exp\Big(-\frac{t^2}{2pqN}\Big)\, dt ;
    $$

2. (tail form) for real numbers $u = u(N)$ with $|u - Np| < B(N)$,

    $$
    P(z_N \ge u) \sim \frac{1}{\sqrt{2\pi p q N}} \int_{u - Np}^{\infty} \exp\Big(-\frac{t^2}{2pqN}\Big)\, dt ;
    $$

3. (sums of signs) if $\zeta_N$ is the sum of $N$ independent random variables, each equal to $1$ or $-1$ with probability $1/2$, and $v = v(N)$ are real numbers with $v(N)/N^{3/4} \to 0$, then $P(\zeta_N \ge v) \sim Q(v/\sqrt{N})$, where $Q(x) = \frac{1}{\sqrt{2\pi}} \int_x^\infty e^{-t^2/2}\, dt$ is the standard normal upper tail.

## Depends on

None.

## Proof depends on

- [The leading asymptotic of the factorial](../../../Analysis/asymptotic-analysis/factorial-binomial-and-catalan-asymptotics/stirling-s-factorial-asymptotic/the-leading-asymptotic-of-the-factorial.md)

## Remarks

Other pages state these related results. The [local De Moivre–Laplace theorem for $p = 1/2$](../../../Probability/central-limit-theorems/local-de-moivre-laplace-theorem/local-de-moivre-laplace-half.md) is the central-range case, with $k - N/2$ of order $\sqrt{N}$.

## Sources

- R. J. McEliece, E. C. Posner, E. R. Rodemich and S. S. Venkatesh, The capacity of the Hopfield associative memory, IEEE Trans. Inform. Theory 33 (1987), no. 4, 461–482, Section VII, Lemmas A, B and B′, (7.1)–(7.3), pp. 470–471, where Lemma B′ is derived from Lemma B with $p = 1/2$. <https://doi.org/10.1109/TIT.1987.1057328> <https://authors.library.caltech.edu/records/q92rz-95p89>
