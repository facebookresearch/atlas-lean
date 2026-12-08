# Negation of Erdős Problem 690, as a statement

There is a natural number $k \ge 1$ such that the $k$-th
prime-factor density $d_k$ is not unimodal on the primes, that is, there is no prime $p_0$ such
that $d_k(p) \le d_k(q)$ for all primes $p$ and $q$ with $p \le q \le p_0$ and
$d_k(q) \le d_k(p)$ for all primes $p$ and $q$ with $p_0 \le p \le q$. Here $d_k(p)$ is the
natural density of the set of natural numbers whose $k$-th smallest prime factor is $p$ (an
unspecified real number if this density does not exist).

S. Cambie's Theorem 5 states: "For every $k \in \{1, 2, 3\}$, the sequence $d_k(p)$ is unimodular.
The sequence $d_k(p)$ is not unimodular for every $4 \le k \le 20$." (numbering of
arXiv:2501.10333v1), and erdosproblems.com/690 states: "Cambie [Ca25] has shown that $d_k(p)$ is
unimodular for $1\leq k\leq 3$ and is not unimodular for $4\leq k\leq 20$." For example,
$d_4(13) = 31/5005 > d_4(17) = 206/36465 < d_4(19) = 1308/230945$ (from the proof of Cambie's
Theorem 5, read in arXiv:2501.10333v1).

As of 7 December 2026, the Lean statement `conjecture_refuted` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
Its refereed source, in the form quoted above, is S. Cambie, J. Number Theory 280 (2026), 271–277,
Theorem 5 (numbering of arXiv:2501.10333v1), https://doi.org/10.1016/j.jnt.2025.08.014.

## Sources

- S. Cambie, Resolution of Erdős' problems about unimodularity, J. Number Theory 280 (2026), 271–277, https://doi.org/10.1016/j.jnt.2025.08.014, Theorem 5 (numbering of arXiv:2501.10333v1); T. F. Bloom, Erdős Problems, Problem #690, https://www.erdosproblems.com/690 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 12948–12952, informal status "solved", last update 2025-08-31).
