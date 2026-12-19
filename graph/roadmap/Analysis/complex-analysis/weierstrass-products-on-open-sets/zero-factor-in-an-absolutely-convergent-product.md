# A zero limit of an absolutely convergent complex product requires a zero factor

**Lemma (Lebl, §8.1, Proposition 8.1.4, p. 197).** Let $(a_n)_{n\ge 1}$ be a sequence of complex numbers, and suppose the partial products $\prod_{n=1}^{m}(1+|a_n|)$ converge to a finite limit as $m\to\infty$. If the partial products $\prod_{n=1}^{m}(1+a_n)$ converge to zero, then $a_n=-1$ for some $n$.

Expanding the real partial products gives $1+\sum_{n=1}^{m}|a_n|\le\prod_{n=1}^{m}(1+|a_n|)$. Thus the increasing partial sums of $\sum_{n=1}^{\infty}|a_n|$ are bounded, so the series converges and $a_n\to 0$.

The principal logarithm $\operatorname{Log}$ has value zero and derivative one at $1$, so $|\operatorname{Log}(1+w)|\le 2|w|$ for all sufficiently small complex $w$. Choose $N\ge 1$ so that for every $n\ge N$, $\operatorname{Re}(1+a_n)>0$ and this bound applies to $w=a_n$. Then $\sum_{n=N}^{\infty}\operatorname{Log}(1+a_n)$ converges absolutely, and

$$
\prod_{n=N}^{m}(1+a_n)=\exp\!\left(\sum_{n=N}^{m}\operatorname{Log}(1+a_n)\right)\longrightarrow\exp\!\left(\sum_{n=N}^{\infty}\operatorname{Log}(1+a_n)\right)\ne 0.
$$

Since the full partial products converge to zero, multiplying this nonzero tail limit by the fixed prefix $\prod_{n=1}^{N-1}(1+a_n)$ must give zero. Hence the prefix contains a zero factor.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §8.1, Proposition 8.1.2, p. 196, and Propositions 8.1.3–4, p. 197.
