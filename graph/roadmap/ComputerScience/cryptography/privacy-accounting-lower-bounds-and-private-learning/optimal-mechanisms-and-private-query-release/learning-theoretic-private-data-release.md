# Learning-theoretic approach to non-interactive private data release

Blum, Ligett and Roth showed that a differentially private algorithm can release a synthetic database that is simultaneously accurate for every query in a class of counting queries, with sample size governed by the class's VC dimension and the logarithm of the universe size.

**Theorem (Blum–Ligett–Roth, 2013).** Let $X$ be a finite data universe, a database a multiset $D \in X^n$ of $n$ rows, two databases neighbouring if they differ in one row, and for a predicate $c : X \to \{0,1\}$ let $c(D) = \frac{1}{n} \sum_{x \in D} c(x)$. Let $\mathcal{C}$ be a class of predicates with Vapnik–Chervonenkis dimension $\mathrm{VC}(\mathcal{C}) \ge 1$, and let $\varepsilon > 0$ and $\alpha, \beta \in (0, 1/2)$. There is an $\varepsilon$-differentially private algorithm that, on every database $D \in X^n$ with

$$
n \ge C \cdot \Big( \frac{\mathrm{VC}(\mathcal{C}) \log \lvert X \rvert \log(1/\alpha)}{\alpha^3 \varepsilon} + \frac{\log(1/\beta)}{\alpha \varepsilon} \Big)
$$

for an absolute constant $C$, outputs with probability at least $1 - \beta$ a synthetic database $\hat D \in X^m$ such that $\lvert c(\hat D) - c(D) \rvert \le \alpha$ simultaneously for all $c \in \mathcal{C}$. The algorithm is the exponential mechanism over databases of size $m = O(\mathrm{VC}(\mathcal{C}) \log(1/\alpha)/\alpha^2)$ with score $-\max_{c \in \mathcal{C}} \lvert c(\hat D) - c(D) \rvert$, and it is not computationally efficient in general.

## Expansion

By the uniform convergence theorem for classes of bounded VC dimension (the $\alpha$-approximation theorem), every database $D$ has a subsample $\hat D$ of size $m = O(\mathrm{VC}(\mathcal{C}) \log(1/\alpha)/\alpha^2)$ that answers every query in $\mathcal{C}$ within $\alpha/2$. The score function has sensitivity $1/n$, so the exponential mechanism with parameter $\varepsilon$ over the $\lvert X \rvert^m$ candidate databases is $\varepsilon$-differentially private and, with probability $1 - \beta$, outputs a candidate whose score is within $O\big((m \log \lvert X \rvert + \log(1/\beta))/(\varepsilon n)\big)$ of the best, which is at least $-\alpha/2$. Requiring this loss to be at most $\alpha/2$ gives the bound on $n$.

Key unstated prerequisites needed before this node is ready for formalization:

- Counting queries, VC dimension and the uniform convergence ($\alpha$-approximation) theorem.
- The exponential mechanism, its privacy and its utility guarantee with sensitivity $1/n$.
- Synthetic data as the output format of a private release mechanism.

## Depends on

- [Differential privacy](../../differential-privacy/differentially-private.md)

## Proof depends on

- [Differential privacy](../../differential-privacy/differentially-private.md)

## Sources

- A. Blum, K. Ligett and A. Roth, "A learning theory approach to noninteractive database privacy", *Journal of the ACM* 60(2) (2013), Article 12, [https://doi.org/10.1145/2450142.2450148](https://doi.org/10.1145/2450142.2450148) (the release mechanism for classes of bounded VC dimension and its usefulness theorem).
