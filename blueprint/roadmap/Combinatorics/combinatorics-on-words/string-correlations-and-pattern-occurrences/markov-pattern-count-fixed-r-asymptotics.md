# Fixed-count asymptotics from the first pattern-count pole

Use the [overlapping Markov pattern-count generating functions](markov-pattern-count-generating-functions.md), with a fixed pattern of positive probability. Suppose the rational denominator $D_H$ has a unique complex zero $\rho_H$ of smallest modulus, and $\rho_H$ is real, greater than $1$ and simple. For each fixed $r\ge0$, the probability series $T^{(r)}(z)$ has a pole of order $r+1$ at $\rho_H$. Write its principal part as $\sum_{j=1}^{r+1} b_j(1-z/\rho_H)^{-j}$, with $b_{r+1}\ne0$. Then for some $\rho'>\rho_H$,

$$
\Pr(O_n=r)=\rho_H^{-n}\sum_{j=1}^{r+1} b_j\binom{n+j-1}{j-1}+O((\rho')^{-n}).
$$

Thus a fixed positive count has a polynomial factor of degree $r$, not just a simple exponential. For a fair binary text and the one-letter pattern $a$, $D_H(z)=1-z/2$ and $T^{(1)}(z)=(z/2)/(1-z/2)^2$, with coefficient $n/2^n$.

## Depends on

- [Generating functions for overlapping Markov pattern counts](markov-pattern-count-generating-functions.md)

## Sources

- M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian Sequence*, Algorithmica 22 (1998), 631–649, Theorem 2.2(ii), equations (20)–(22) and §3.3B, <https://doi.org/10.1007/PL00009244> ([author copy](https://www.cs.purdue.edu/homes/spa/papers/frequency.ps)). The binomial coefficient is the coefficient of $(1-z/\rho_H)^{-j}$ in the proof of §3.3B; the estimate assumes the stated unique simple dominant zero.
