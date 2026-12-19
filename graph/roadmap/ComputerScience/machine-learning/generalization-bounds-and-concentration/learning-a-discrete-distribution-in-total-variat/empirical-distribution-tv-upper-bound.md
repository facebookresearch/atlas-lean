# High-probability total variation bound for the empirical distribution

**Theorem (Canonne, Section 1, Theorem 1, first proof, p. 2).** Let $k$ be a positive integer, let $p$ be a probability distribution on $[k]=\{1,\dots,k\}$, and let $\hat p_n$ be the empirical distribution of $n$ independent samples from $p$. For distributions $q,r$ on $[k]$, write $d_{TV}(q,r)=\tfrac12\sum_{i=1}^k |q(i)-r(i)|$. If $0<\varepsilon\le 1$, $0<\delta<1$, and the positive integer $n$ satisfies

$$n\ge \max\left\{\frac{k}{\varepsilon^2},\frac{2}{\varepsilon^2}\ln\frac{2}{\delta}\right\},$$

then $\Pr[d_{TV}(\hat p_n,p)\le\varepsilon]\ge 1-\delta$, where the probability is over the samples.

## Proof

Set $Z=d_{TV}(\hat p_n,p)$. The expected $L^1$ error bound gives $\mathbb{E}Z\le \tfrac12\sqrt{k/n}\le \varepsilon/2$. Replacing one observation changes $Z$ by at most $1/n$, since it moves at most $1/n$ of the empirical mass. McDiarmid's inequality for the independent samples gives

$$\Pr[|Z-\mathbb{E}Z|\ge\varepsilon/2]\le 2\exp(-n\varepsilon^2/2)\le\delta.$$

If $Z>\varepsilon$, then $Z-\mathbb{E}Z>\varepsilon/2$, so the probability of failure is at most $\delta$.

## Depends on

- [Empirical frequency of a value in a sample](emp-freq.md)

## Proof depends on

- [Expected L¹ error of the empirical frequencies](emp-freq-l1-expectation.md)

## Sources

- C. L. Canonne, *A short note on learning discrete distributions*, arXiv:2002.11457v3, Section 1, equation (1) (p. 1) and Theorem 1, first proof (p. 2). <https://arxiv.org/abs/2002.11457>
