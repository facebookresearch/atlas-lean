# Information-theoretic space bound of a dictionary

For a finite universe $U$ and
$n \in \mathbb{N}$, $\mathcal{B}(U, n)$ is the least $k \in \mathbb{N}$ with
$\binom{|U|}{n} \le 2^k$, where $\binom{|U|}{n}$ is the number of subsets $S \subseteq U$ with
$|S| = n$. For $n \le |U|$ this is $\mathcal{B}(U, n) = \lceil \log_2 \binom{|U|}{n} \rceil$; for
$n > |U|$ there is no such subset, $\binom{|U|}{n} = 0$ and $\mathcal{B}(U, n) = 0$. The sources
give the bound as $\log_2 \binom{|U|}{n}$ bits, without rounding up.

## Remarks

Other pages state these related results.

- [Information-theoretic lower bound for dictionaries](info-bound-le.md): a dictionary that stores each subset $S \subseteq U$ with $|S| = n$ in a memory of $s$ bits and answers membership queries from that memory alone has $\mathcal{B}(U, n) \le s$.
- [Redundancy of a dictionary](redundancy.md): a structure that stores these subsets in $s$ bits has redundancy $s - \mathcal{B}(U, n)$.
- [Succinct dictionaries](is-succinct.md): structures indexed by the number $n$ of stored keys are succinct when their redundancy is $o(\mathcal{B}(U_n, n))$ as $n \to \infty$.
- [Information-theoretic space bound for a polynomial universe](is-big-o-info-bound-sub-of-card-eq-rpow.md): for a real constant $c > 1$, $\mathcal{B}(U_n, n) = (c - 1)\, n \log_2 n + O(n)$ as $n \to \infty$ along the $n$ with $|U_n| = n^c$.

## Sources

- Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini, *Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6) (2023), arXiv:2109.04548v3 (the version read), §7, opening paragraph (p. 30).
- Erik D. Demaine, Friedhelm Meyer auf der Heide, Rasmus Pagh, Mihai Pătraşcu, *De Dictionariis Dynamicis Pauco Spatio Utentibus*, LATIN (2006), arXiv:cs/0512081v1 (the version read), §1 (p. 2).
