# Erdős and Lichtman–Pomerance universal upper bound on $f(A)$

For every primitive set $A \subseteq \mathbb{Z}_{\ge 2}$, the Erdős sum $f(A) = \sum_{a \in A} \frac{1}{a \log a}$ converges and is uniformly bounded above by $e^\gamma \approx 1.78107$, where $\gamma$ is the Euler–Mascheroni constant.

For every primitive set $A \subseteq \mathbb{Z}_{\ge 2}$,

$$
f(A) = \sum_{a \in A} \frac{1}{a \log a} < e^\gamma,
$$

where $\gamma$ is the Euler–Mascheroni constant. In particular, $\sup\{f(A) : A \subseteq \mathbb{Z}_{\ge 2} \text{ primitive}\} < \infty$ (Erdős 1935), refined to the Mertens-constant threshold $e^\gamma$ by Lichtman and Pomerance (2019) via the disjoint rough-multiple sets $L_a$ (and later sharpened to the optimal bound $f(\mathbb{P}) \approx 1.6366$ by Lichtman 2023).

## Proof sketch

For each $a \in A$, let $P^+(a)$ be the largest prime factor of $a$ and define its rough-multiple set

$$
L_a := \{b a : b \in \mathbb{Z}_{\ge 1},\; \forall q \text{ prime},\; q \mid b \implies q \ge P^+(a)\}.
$$

Because $A$ is primitive, the sets $\{L_a : a \in A\}$ are pairwise disjoint: if $b_1 a_1 = b_2 a_2$ with $P^+(a_1) \le P^+(a_2)$, then every prime factor of $b_2$ is at least $P^+(a_2) \ge P^+(a_1)$, forcing $a_1 \mid a_2$ and hence $a_1 = a_2$. Each $L_a$ has natural density

$$
d(L_a) = \frac{1}{a} \prod_{p < P^+(a)} \left(1 - \frac{1}{p}\right),
$$

so disjointness yields $\sum_{a \in A} d(L_a) \le 1$. By Rosser–Schoenfeld's explicit form of Mertens' product theorem, $\prod_{p < P^+(a)} (1 - 1/p) \ge \frac{e^{-\gamma}}{\log P^+(a)}$ for all sufficiently large $P^+(a)$, and handling small $P^+(a)$ explicitly (Lichtman–Pomerance 2019, Theorem 1.1) gives $\frac{1}{a \log a} \le \frac{1}{a \log P^+(a)} \le e^\gamma d(L_a)$ on average, yielding $f(A) < e^\gamma$.

## Depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets/is-primitive.md)
- [Erdős primitive-set sum $f(A)$ and prime-factor partition](erdos-primitive-set-sum.md)

## Proof depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets/is-primitive.md)
- [Erdős primitive-set sum $f(A)$ and prime-factor partition](erdos-primitive-set-sum.md)
- [Explicit bounds for the Mertens product $\prod_{p \le x} (1 - 1/p)$](../prime-number-theorem/explicit-bounds-for-the-prime-counting-function/prod-one-sub-inv-prime-bounds.md)

## Sources

- P. Erdős, *Note on sequences of integers no one of which is divisible by any other*, [J. London Math. Soc. (1) 10 (1935), 126–128](https://doi.org/10.1112/jlms/s1-10.1.126).
- J. D. Lichtman and C. Pomerance, *The Erdős conjecture for primitive sets*, [Proc. Amer. Math. Soc. Ser. B 6 (2019), 1–14](https://doi.org/10.1090/bproc/42), Theorem 1.1.
- J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, [Forum of Mathematics, Pi 11 (2023), e18, 1–21](https://doi.org/10.1017/fmp.2023.16), Section 1.1, equation (4).
