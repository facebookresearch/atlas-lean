# Fingerprinting codes give sample-complexity lower bounds for approximate differential privacy

Let $n \ge 1$ and $d \ge 0$ be integers and $\xi \in (0, 1]$, and suppose that there is an $(n, d)$-fingerprinting code with security $\xi$, as [Fingerprinting codes](../differential-privacy/fingerprinting-codes.md) defines it. Take databases to be $n$-tuples $D = (x_1, \dots, x_n)$ of rows $x_i \in \{0, 1\}^d$, neighbouring when they differ in at most one row ([Neighbouring row databases](../differential-privacy/hamming-adj.md)). The *1-way marginals* are the $d + 1$ queries $q_S$ for $S \subseteq [d]$ with $|S| \le 1$, where $q_S(D)$ is the fraction of the rows $x_i$ with $x_{ij} = 1$ for every $j \in S$: so $q_\emptyset(D) = 1$, and $q_{\{j\}}(D)$ is the fraction of the rows with a $1$ in column $j$. A mechanism $A$, giving each database $D$ the law of a vector $a = (a_S)$ of real answers, one for each 1-way marginal, is *$1/3$-accurate for the 1-way marginals* if for every database $D$, with probability at least $2/3$, $|a_S - q_S(D)| \le 1/3$ for every $S$. Then, for all $\varepsilon \ge 0$ and $\delta \ge 0$ with

$$
e^{-\varepsilon}\, \frac{2/3 - \xi}{n} - \delta > \xi ,
$$

no mechanism that is $1/3$-accurate for the 1-way marginals is $(\varepsilon, \delta)$-differentially private ([Differential privacy](../differential-privacy/differentially-private.md)).

## Proof sketch

Take the database to be the codebook $C$ that the code's generator draws, and let an adversary that knows the key round each answer $a_{\{j\}}$ to the nearer of $0$ and $1$ and run the tracing algorithm on the rounded word. When the answers are $1/3$-accurate, the rounded word is feasible for the coalition of all $n$ users, so with probability at least $2/3 - \xi$ the adversary accuses some user, and some user $i$ with probability at least $(2/3 - \xi)/n$. Replacing row $i$ of $C$ by a fixed row gives a neighbouring database whose answers depend only on the codewords of the other users, so on it the adversary accuses user $i$ with probability at most $\xi$. Privacy, through post-processing by the adversary, bounds the first probability by $e^{\varepsilon}$ times the second plus $\delta$, which the inequality above rules out.

## Remarks

- In particular, as Bun, Ullman and Vadhan note after their Theorem 3.5, a code with security $\xi = o(1/n)$ rules out mechanisms that are $1/3$-accurate for the 1-way marginals and $(O(1), o(1/n))$-differentially private. With [Tardos's fingerprinting codes](tardos-s-fingerprinting-codes.md) they obtain that such a mechanism needs $n = \tilde\Omega(\sqrt{d})$ rows (their Theorem 1.1 and Corollary 3.6). Corollary 3.6 states it for answers accurate on all but a $1/75$ fraction of the marginals, which needs codes robust to that fraction of errors (their Theorem 3.4).

## Depends on

- [Fingerprinting codes](../differential-privacy/fingerprinting-codes.md)
- [Differential privacy](../differential-privacy/differentially-private.md)
- [Neighbouring row databases](../differential-privacy/hamming-adj.md)

## Proof depends on

- [Post-processing by a Markov kernel](../differential-privacy/bind.md)

## Sources

- M. Bun, J. Ullman and S. Vadhan, "Fingerprinting codes and the price of approximate differential privacy", *SIAM Journal on Computing* 47(5):1888–1938, 2018, <https://arxiv.org/abs/1311.3158> (version 3): Theorem 3.5 with $\beta = 0$ and its proof (Section 3.2), which give a $(\xi, \xi)$-re-identifiable distribution from $1/3$-accurate answers to the 1-way marginals, and Lemma 2.11 (Section 2.4), which turns it into the statement above; Definitions 2.1, 2.3, 2.4 and 2.10 give differential privacy, accuracy, the monotone $k$-way marginals and re-identifiable distributions. Lemma 2.11 writes its condition with $\ge$; the argument before it gives the strict inequality used here.
