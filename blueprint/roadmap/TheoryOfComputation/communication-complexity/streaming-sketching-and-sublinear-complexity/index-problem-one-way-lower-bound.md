# One-way randomized lower bound for the Indexing problem

For every integer `$n \ge 1$` and real error bound `$0 \le \varepsilon < 1/2$`, the total Indexing function `$\mathrm{INDEX}_n(x, i) = x_i$`, with `$x \in \{0,1\}^n$` and indices `$i \in \{0,\dots,n-1\}$`, has worst-case public-coin one-way randomized communication complexity `$R_{\varepsilon}^{\to}(\mathrm{INDEX}_n) \ge (1 - H_2(\varepsilon)) n$`, measured in Alice's bits, where `$H_2(\varepsilon) = [-\varepsilon\ln\varepsilon-(1-\varepsilon)\ln(1-\varepsilon)]/\ln 2$` with the convention `$0\ln 0=0$`.

## Statement

For $n \ge 1$, define $\mathrm{INDEX}_n : \{0,1\}^n \times \{1, \dots, n\} \to \{0,1\}$ by $\mathrm{INDEX}_n(x, i) = x_i$. For every $0 \le \varepsilon < 1/2$, let $H_2(\varepsilon)$ denote the binary entropy function (with $0 \log_2 0 = 0$):

$$
H_2(\varepsilon) = -\varepsilon \log_2 \varepsilon - (1 - \varepsilon) \log_2(1 - \varepsilon).
$$

Then

$$
R_{\varepsilon}^{\to}(\mathrm{INDEX}_n) \ge \bigl(1 - H_2(\varepsilon)\bigr) n.
$$

In particular, for $\varepsilon = 1/3$, $R_{1/3}^{\to}(\mathrm{INDEX}_n) = \Omega(n)$, whereas if Bob speaks first he can send $i$ using only $\lceil \log_2 n \rceil$ bits.

## Proof

Let $X$ be uniform on $\{0,1\}^n$ and let $I$ be independent and uniform on $\{1, \dots, n\}$. By the averaging (easy) direction of Yao's minimax principle, fix a deterministic one-way protocol with message $M = E(X) \in \{0,1\}^c$ achieving distributional error at most $\varepsilon$ under this product distribution. Because $M$ has bit-length $c$, its Shannon entropy satisfies $H(M) \le c$. By the chain rule for mutual information and independence of the bits $X_1, \dots, X_n$,

$$
c \ge I(X; M) = \sum_{i=1}^{n} I(X_i; M \mid X_{<i}) \ge \sum_{i=1}^{n} I(X_i; M) = n - \sum_{i=1}^{n} H(X_i \mid M).
$$

Let $\varepsilon_i = \Pr[G(M, i) \ne X_i]$, so $\frac{1}{n} \sum_{i=1}^n \varepsilon_i \le \varepsilon$. By Fano's inequality for binary random variables, $H(X_i \mid M) \le H_2(\varepsilon_i)$, and concavity of $H_2$ gives

$$
\frac{1}{n} \sum_{i=1}^{n} H(X_i \mid M) \le \frac{1}{n} \sum_{i=1}^{n} H_2(\varepsilon_i) \le H_2(\varepsilon),
$$

whence $c \ge (1 - H_2(\varepsilon)) n$.

## Expansion

Statement prerequisites:

- [Randomized one-way complexity $R_\varepsilon^{\to}(f, D)$](one-way-rand-complexity.md)

Proof prerequisites:

- [Randomized one-way complexity $R_\varepsilon^{\to}(f, D)$](one-way-rand-complexity.md)
- [Yao's minimax principle for communication complexity](../randomized-communication-protocols/rand-complexity-eq-i-sup-dist-complexity.md)
- [Fano's inequality](../../../InformationTheory/information-inequalities/fano-s-inequality/fano-inequality.md)

## Sources

- F. Ablayev, "Lower bounds for one-way probabilistic communication complexity and their application to space complexity", *Theoretical Computer Science* 157(2):139–159, 1996, [https://doi.org/10.1016/0304-3975(95)00157-3](https://doi.org/10.1016/0304-3975(95)00157-3).
- I. Kremer, N. Nisan, and D. Ron, "On randomized one-round communication complexity", *Computational Complexity* 8(1):21–49, 1999, Theorem 3.2, [https://doi.org/10.1007/s000370050018](https://doi.org/10.1007/s000370050018).
