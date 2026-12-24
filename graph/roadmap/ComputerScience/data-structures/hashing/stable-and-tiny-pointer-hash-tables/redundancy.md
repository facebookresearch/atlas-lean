# Redundancy of a dictionary

For a finite universe $U$ and $n, s \in \mathbb{N}$, a
structure that stores subsets $S \subseteq U$ with $|S| = n$ in $s$ bits has redundancy
$r = s - \mathcal{B}(U, n) \in \mathbb{Z}$, so that it uses $\mathcal{B}(U, n) + r$ bits; $r$ is
negative when $s < \mathcal{B}(U, n)$. Here $\mathcal{B}(U, n)$ is the information-theoretic
space bound: the least $k \in \mathbb{N}$ with $\binom{|U|}{n} \le 2^k$, which is
$\lceil \log_2 \binom{|U|}{n} \rceil$ for $n \le |U|$ and $0$ for $n > |U|$.

## Sources

- Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini, *Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6) (2023), arXiv:2109.04548v3 (the version read): §1.2, item on Section 7 (p. 5), for counting the bits used beyond the information-theoretic optimum, and §7, opening paragraph (p. 30), for the bound.
