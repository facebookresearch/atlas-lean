
# The single-type process is a geometric product

In the [Markov multiplicative process with reset](markov-multiplicative-process-with-reset.md) with one type, $N = 1$, write $\upsilon \in (0, 1)$ for the survival probability, $G$ for the gross growth rate and $\psi(z) = \mathbb E[G^z]$. Let $G_1, G_2, \dots$ be i.i.d. copies of $G$ and $K$ an independent random variable with $\mathbb P(K = k) = (1 - \upsilon) \upsilon^k$ for $k \ge 0$. Then:

1. the law of $\prod_{j=1}^K G_j$ (equal to $1$ when $K = 0$) is the unique stationary distribution of $S_t$;
2. for a stationary $S$ and real $z$,

    $$\mathbb E[S^z] = \frac{1 - \upsilon}{1 - \upsilon \psi(z)} \quad \text{if } \upsilon \psi(z) < 1, \qquad \mathbb E[S^z] = \infty \quad \text{if } \upsilon \psi(z) \ge 1.$$

## Depends on

- [Markov multiplicative process with reset](markov-multiplicative-process-with-reset.md)

## Proof depends on

The proof is a direct computation with geometric sums; it cites no outside theorem.

*Stationarity.* If $S = \prod_{j \le K} G_j$, then the next value equals $G' S$ with probability $\upsilon$ and $1$ otherwise, which is the product over $K'$ i.i.d. growth rates. Here $K' = K + 1$ with probability $\upsilon$ and $K' = 0$ otherwise, and $\mathbb P(K' = k + 1) = \upsilon (1 - \upsilon) \upsilon^k$ and $\mathbb P(K' = 0) = 1 - \upsilon$, so $K'$ has the law of $K$.

*Uniqueness.* From any initial law, the time since the last reset at date $t$ equals $k < t$ with probability $(1 - \upsilon)\upsilon^k$, and no reset has occurred with probability $\upsilon^t$. So

$$\mathcal L(S_t) = \sum_{k < t} (1 - \upsilon) \upsilon^k\, \mathcal L\Bigl(\prod_{j \le k} G_j\Bigr) + \upsilon^t\, \mathcal L\Bigl(S_0 \prod_{j \le t} G_j\Bigr),$$

which is within total variation $2\upsilon^t$ of the law in item 1. A stationary law equals $\mathcal L(S_t)$ for every $t$, so it is that law.

*Moments.* By independence and Tonelli's theorem, $\mathbb E[S^z] = \sum_{k \ge 0} (1 - \upsilon) \upsilon^k \psi(z)^k$. This sum is $(1 - \upsilon)/(1 - \upsilon\psi(z))$ when $\upsilon\psi(z) < 1$, and diverges otherwise.

## Sources
- B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models driven by Markov multiplicative processes", *Econometrica* 90(4):1811–1833, 2022, <https://doi.org/10.3982/ECTA17984> (version read: the typeset journal article): Section 4, Proposition 3 and Proposition 4 specialized to $N = 1$, where $A(z) = \upsilon \psi(z)$, $r = 1 - \upsilon$ and $\varpi = 1$. The direct proof for one type is written out on this page; the source proves the general case through its Lemma 2.
