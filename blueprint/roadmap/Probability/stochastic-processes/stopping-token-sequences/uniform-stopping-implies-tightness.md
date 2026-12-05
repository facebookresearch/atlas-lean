# A uniform stopping chance gives a law on finite strings

A fixed positive lower bound on the probability of the next token being a stop is enough to make the completed finite strings carry all the mass. It need not be the same distribution after every prefix.

Let $V,q,r,p$ be as in [prefix and completed-string weights](prefix-and-completed-string-weights.md). Suppose that some real $\delta$ satisfies $0<\delta\le 1$ and $q(e\mid u)\ge\delta$ for every finite prefix $u\in V^*$. Then the model is tight:

$$
\sum_{k=0}^{\infty}\ \sum_{w\in V^k} p(w)=1.
$$

The series is the limit of the finite sums by length and includes the empty string. The hypothesis is sufficient, not necessary.

## Why no mass remains at infinity

Write $S_n=\sum_{u\in V^n}r(u)$. From each prefix at most a fraction $1-\delta$ continues, so $S_{n+1}\le(1-\delta)S_n$ with $S_0=1$. The bound $S_n\le(1-\delta)^n$ tends to zero (when $\delta=1$, $S_n=0$ for every $n\ge1$). Apply the [finite-horizon mass identity](stopped-and-surviving-mass.md) before taking the limit. There is no assumption that successive stop decisions are independent.

## When the hypothesis is dropped

With the one-word vocabulary *again*, suppose the first prediction stops with probability $1/2$, but after one or more words the next prediction is always *again*. Every row still sums to one. Only the empty string can complete, so the total completed mass is $1/2$, not $1$. Contrast a stop probability of $1/2$ at **every** prefix, which gives total completed mass $1$.

## Depends on

- [Prefix and completed-string weights](prefix-and-completed-string-weights.md).

## Proof depends on

- [Prefix and completed-string weights](prefix-and-completed-string-weights.md).
- [Stopped and surviving mass at a token horizon](stopped-and-surviving-mass.md).

## Sources

- L. Du et al., [*A Measure-Theoretic Characterization of Tight Language Models*, Proposition 4.3 and its proof in Appendix D.2](https://aclanthology.org/2023.acl-long.543.pdf). This is the constant lower-bound case $f(t)=\delta$ of the proposition; the geometric bound uses the same conditional stop inequality.
