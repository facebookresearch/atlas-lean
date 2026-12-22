# Succinct dictionaries

For each $n \in \mathbb{N}$, let $U_n$ be a finite universe and
$s_n \in \mathbb{N}$ the number of bits that a structure uses to store subsets $S \subseteq U_n$
with $|S| = n$. The structures are succinct when their redundancy
$r_n = s_n - \mathcal{B}(U_n, n)$ is $o(\mathcal{B}(U_n, n))$ as $n \to \infty$: for every
$\varepsilon > 0$, $|r_n| \le \varepsilon \, \mathcal{B}(U_n, n)$ for all large enough $n$.
Here $\mathcal{B}(U_n, n)$ is the information-theoretic space bound: the least $k \in \mathbb{N}$
with $\binom{|U_n|}{n} \le 2^k$, which is $\lceil \log_2 \binom{|U_n|}{n} \rceil$ for
$n \le |U_n|$ and $0$ for $n > |U_n|$. The source's form of the condition is a space of
$(1 + o(1))$ times the information-theoretic optimum.

## Sources

- Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini, *Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6) (2023), arXiv:2109.04548v3 (the version read), §1.2, item on Section 7 (p. 5).
