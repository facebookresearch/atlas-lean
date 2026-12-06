# Error amplification for the inner-product equality protocol

Repeating the one-bit inner-product equality protocol independently $k = \lceil \log_2(1/\varepsilon) \rceil$ times achieves one-sided error $2^{-k} \le \varepsilon$ for every $\varepsilon \in (0, 1/2]$ using $k$ bits from Alice (depth $k + 1$) and $k n$ shared random bits.

## Statement

Let $n \ge 1$ and $0 < \varepsilon \le 1/2$, and set $k = \lceil \log_2(1/\varepsilon) \rceil \ge 1$. Consider the $k$-fold public-coin protocol $\Pi_{\mathrm{IP}, n}^{(k)}$ with shared random matrix $R = (r^{(1)}, \dots, r^{(k)}) \sim \mathrm{Unif}((\{0,1\}^n)^k)$: Alice sends the $k$-bit vector $a(x)$ with $t$-th bit $\langle x, r^{(t)} \rangle \bmod 2$, and Bob outputs $1$ if and only if $a(x)$ matches the $k$-bit vector $b(y)$ with $t$-th bit $\langle y, r^{(t)} \rangle \bmod 2$. Then:

1. For $x = y$, the error probability of $\Pi_{\mathrm{IP}, n}^{(k)}$ is $0$.
2. For every $x \ne y$, the error probability of $\Pi_{\mathrm{IP}, n}^{(k)}$ is exactly $2^{-k} \le \varepsilon$.
3. The protocol tree has depth $k + 1 = \lceil \log_2(1/\varepsilon) \rceil + 1$ ($k$ bits sent by Alice and $1$ decision bit by Bob) and uses only $k n$ shared random bits.

## Proof

When $x = y$, every coordinate matches with probability $1$, so Bob always outputs $1$. When $x \ne y$, the $k$ shared vectors $r^{(1)}, \dots, r^{(k)}$ are independent and uniform on $\{0,1\}^n$. By the exact one-bit error theorem, each trial independently produces a collision with probability $1/2$. Bob falsely accepts if and only if all $k$ trials collide, which occurs with probability

$$
\left(\frac{1}{2}\right)^k = 2^{-\lceil \log_2(1/\varepsilon) \rceil} \le 2^{-\log_2(1/\varepsilon)} = \varepsilon.
$$

Each run has depth $k + 1$ and draws $k n$ shared random bits.

## Depends on

- [One-bit inner-product public-coin protocol for equality](inner-product-public-coin-equality-protocol.md)
- [Error probability of a public-coin protocol](../randomized-communication-protocols/error-prob.md)

## Proof depends on

- [Exact one-sided error of the one-bit inner-product equality protocol](inner-product-equality-one-bit-error.md)
- [Error probability of a public-coin protocol](../randomized-communication-protocols/error-prob.md)

## Background

- [Randomized communication complexity of equality](../randomized-communication-protocols/rand-complexity-eq-fn-le.md): The resulting bound $R_{2^{-k}}(\mathrm{EQ}_n) \le k + 1$ matches the random-hash upper bound while reducing shared randomness from $k \cdot 2^n$ to $k n$ bits.
- [Randomized communication complexity](../randomized-communication-protocols/rand-complexity.md): Randomized public-coin communication complexity $R_\varepsilon(f)$.

## Sources

- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 3.2, [https://doi.org/10.1017/CBO9780511574948](https://doi.org/10.1017/CBO9780511574948).
- A. Rao and A. Yehudayoff, *Communication Complexity and Applications*, Cambridge University Press, 2020, Chapter 3, Section 3.1, [https://doi.org/10.1017/9781108671644](https://doi.org/10.1017/9781108671644).
