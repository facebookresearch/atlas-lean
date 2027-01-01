# Agnostic generalization bound for two-index nearest-neighbor compression

**Lemma (Hanneke–Kontorovich–Sabato–Weiss, Lemma 3.1).** Let $(\mathcal X,\rho)$ be a metric space and $P$ a Borel probability distribution on $\mathcal X\times\{0,1\}$. Let $S_n$ be a sample of $n\ge 2$ independent draws from $P$. For a distinct-center compression $C$, let $h_C$ be the 1-nearest-neighbor classifier induced by its labeled centers, using a fixed measurable total order on $\mathcal X$ to break distance ties. Write $L(h)=\Pr(h(X)\ne Y)$ for the risk on an independent test pair $(X,Y)$ drawn from $P$.

For $\alpha\in[0,1]$, $\delta\in(0,1)$, and $0\le t\le n-2$, define

$$
B(t)=t\ln(2en/t)+\ln(2n/\delta),\qquad q(t)=\frac{n\alpha}{n-t}+\sqrt{\frac{8\bigl(\frac{n}{n-t}\bigr)\alpha B(t)}{n-t}}+\frac{9B(t)}{n-t},
$$

where $t\ln(2en/t)$ is extended by continuity to have value $0$ at $t=0$. For each even size $m\in\{2,4,\ldots,2n\}$, set

$$
Q(n,\alpha,m,\delta)=\begin{cases}
q(m) & m\le n-2,\\
\max\{1,q(n-2)\} & m>n-2.
\end{cases}
$$

The function $q$ is defined independently of the even-size restriction so that the second branch applies when $n-2$ is odd or zero. The bound has three properties:

1. With probability at least $1-\delta$ over $S_n$, every $(\alpha,m)$-compression $C$ of $S_n$ with distinct centers satisfies $L(h_C)\le Q(n,\alpha,m,\delta)$, simultaneously for all admissible $\alpha$ and $m$.
2. For fixed $n$ and $\delta$, $Q$ is nondecreasing in $\alpha$ and in $m$.
3. There is a sequence $\delta_n\in(0,1)$ with $\sum_{n=1}^{\infty}\delta_n<\infty$ such that, for every admissible sequence of sizes $m_n$ with $m_n/n\to 0$,

$$
\lim_{n\to\infty}\sup_{\alpha\in[0,1]}\bigl(Q(n,\alpha,m_n,\delta_n)-\alpha\bigr)=0.
$$

For a one-observation sample, set $Q(1,\alpha,2,\delta)=1$ as an editorial convention, not as part of Lemma 3.1 or (3.2). This uses the trivial risk bound.

When $m\le n-2$, the two index tuples together use at most $m$ distinct observations. The proof outline following Lemma 3.1 applies Bernstein's inequality to the remaining observations, of which there are at least $n-m$, and then takes a union bound over the compression choices. When $m>n-2$, the bound follows from $L(h_C)\le 1$. The simultaneous guarantee lets the learner select a compression using the same sample on which it measures empirical error.

## Depends on

- [Two-index nearest-neighbor sample compression](two-index-nearest-neighbor-sample-compression.md)

## Sources

- S. Hanneke, A. Kontorovich, S. Sabato and R. Weiss, *Universal Bayes consistency in metric spaces*, Annals of Statistics 49(4) (2021), §2, p. 2132 (risk and nearest-neighbor tie-breaking), and §3, p. 2134 (properties Q1, Q2, Q3′) and p. 2135 (Lemma 3.1, (3.2), and the proof outline). <https://doi.org/10.1214/20-AOS2029>
