# Exact one-sided error of the one-bit inner-product equality protocol

For every $n \ge 1$, the one-bit inner-product public-coin protocol for $\mathrm{EQ}_n$ has zero error when $x = y$ and detects every unequal pair $x \ne y$ with probability exactly $1/2$.

## Statement

Let $n \ge 1$ and let $x, y \in \{0,1\}^n$. For $r$ drawn uniformly from $\{0,1\}^n$, the one-bit inner-product public-coin protocol $\Pi_{\mathrm{IP}, n}$ satisfies:

1. If $x = y$, then $\Pr_r[\Pi_{\mathrm{IP}, n}(x, y; r) = 1] = 1$ (error probability $0$).
2. If $x \ne y$, then

$$
\Pr_{r \sim \mathrm{Unif}(\{0,1\}^n)}[\langle x, r \rangle \not\equiv \langle y, r \rangle \pmod{2}] = \frac{1}{2},
$$

so the false-accept error probability on every $x \ne y$ is exactly $1/2$.

## Proof

When $x = y$, $\langle x, r \rangle = \langle y, r \rangle$ identically for every $r \in \{0,1\}^n$, so the protocol always outputs $1 = \mathrm{EQ}_n(x, y)$.

Now suppose $x \ne y$. Then there exists at least one coordinate $i \in \{1, \dots, n\}$ such that $x_i \ne y_i$, i.e. $x_i - y_i \equiv 1 \pmod 2$. Let $d = x - y \in \mathbb{F}_2^n$, so $d_i = 1$. The collision condition $\langle x, r \rangle \equiv \langle y, r \rangle \pmod 2$ is equivalent to $\langle d, r \rangle \equiv 0 \pmod 2$, that is,

$$
r_i \equiv -\sum_{j \ne i} d_j r_j \pmod{2}.
$$

For every fixed choice of the $n - 1$ coordinates $(r_j)_{j \ne i} \in \{0,1\}^{n-1}$, the right-hand side takes a unique value in $\{0,1\}$, so exactly one of the two choices $r_i \in \{0,1\}$ causes a collision and the other causes detection. Summing over all $2^{n-1}$ assignments to $(r_j)_{j \ne i}$, exactly $2^{n-1}$ of the $2^n$ strings $r$ satisfy $\langle d, r \rangle \equiv 1 \pmod 2$, yielding detection probability $2^{n-1} / 2^n = 1/2$.

## Depends on

- [One-bit inner-product public-coin protocol for equality](inner-product-public-coin-equality-protocol.md)
- [Error probability of a public-coin protocol](../randomized-communication-protocols/error-prob.md)

## Proof depends on

- [One-bit inner-product public-coin protocol for equality](inner-product-public-coin-equality-protocol.md)
- [Error probability of a public-coin protocol](../randomized-communication-protocols/error-prob.md)

## Sources

- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 3.2, [https://doi.org/10.1017/CBO9780511574948](https://doi.org/10.1017/CBO9780511574948).
- A. Rao and A. Yehudayoff, *Communication Complexity and Applications*, Cambridge University Press, 2020, Chapter 3, Section 3.1, [https://doi.org/10.1017/9781108671644](https://doi.org/10.1017/9781108671644).
