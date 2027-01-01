# Non-interactive private query release for classes of finite VC dimension

For any nonempty class of counting queries of VC dimension $d$, an $\varepsilon$-differentially private mechanism releases a synthetic database answering all queries within $\alpha$, given about $\max(1,d)\log|X|\log(1/\alpha)/(\alpha^3\varepsilon)$ records.

Let $X$ be a finite universe with $|X| \ge 2$, a database $D \in X^n$, and $\mathcal{C}$ a nonempty class of predicates $c : X \to \{0,1\}$ of VC dimension $d \ge 0$, inducing counting queries $c(D) = \frac1n\sum_{x \in D}c(x)$. A mechanism $M$ is $\varepsilon$-differentially private if $\Pr[M(D) \in S] \le e^\varepsilon\Pr[M(D') \in S]$ for all databases $D, D'$ differing in one row and all events $S$.

**Theorem (Blum-Ligett-Roth).** There is an absolute constant $C$ such that for $\varepsilon > 0$ and $\alpha, \beta \in (0, 1/2)$, with

$$
m = \Big\lceil \frac{C\max(1, d)\log(1/\alpha)}{\alpha^{2}} \Big\rceil,
$$

the mechanism that samples a database $\hat D \in X^m$ from the exponential mechanism with utility $-\max_{c \in \mathcal{C}}|c(D) - c(\hat D)|$ is $\varepsilon$-differentially private, and with probability at least $1 - \beta$ it satisfies $\max_{c \in \mathcal{C}}|c(D) - c(\hat D)| \le \alpha$ whenever

$$
n \ge C\Big( \frac{m\log|X|}{\alpha\varepsilon} + \frac{\log(1/\beta)}{\alpha\varepsilon} \Big),
$$

independently of the number $|\mathcal{C}|$ of queries. The size $m$ is chosen so that some database of size $m$ is an $\alpha/2$-approximation of $D$ for all queries in $\mathcal{C}$ simultaneously (by the VC $\varepsilon$-approximation theorem, and by Hoeffding's inequality when $d = 0$).

## Expansion

By the $\varepsilon$-approximation theorem for VC classes (or Hoeffding's inequality when $d = 0$), some database of size $m = \lceil C\max(1,d)\log(1/\alpha)/\alpha^2\rceil$ approximates $D$ within $\alpha/2$ on all queries. The exponential mechanism over the at most $|X|^m$ candidate small databases, with utility of sensitivity $1/n$, outputs one whose maximum error is within $O(m\log|X|/(\varepsilon n) + \log(1/\beta)/(\varepsilon n))$ of optimal, and the stated lower bound on $n$ makes this at most $\alpha/2$. A good expansion adds pages for synthetic data release and the exponential mechanism over small databases.

## Depends on

- [Pure differential privacy for discrete mechanisms](../../../../cryptography/differential-privacy/is-dp.md)
- [The exponential mechanism is differentially private](../../../../cryptography/laplace-and-exponential-mechanisms/exp-mechanism-differentially-private.md)

## Proof depends on

- [Sharp utility bound for the exponential mechanism](../../../../cryptography/discrete-privacy-mechanisms/exp-mech-utility-opt.md)
- [The exponential mechanism is differentially private](../../../../cryptography/laplace-and-exponential-mechanisms/exp-mechanism-differentially-private.md)
- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)

## Sources

- Avrim Blum, Katrina Ligett, Aaron Roth, *A learning theory approach to noninteractive database privacy*, Journal of the ACM 60(2) (2013), Theorem 3.9 and Section 3 (non-interactive release for classes of bounded VC dimension). <https://doi.org/10.1145/2450142.2450148>
