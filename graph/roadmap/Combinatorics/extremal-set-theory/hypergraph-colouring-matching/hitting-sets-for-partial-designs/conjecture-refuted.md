# Negation of Erdős Problem 664 on hitting sets of partial designs, as a statement

It is not true that for
every real $c$ with $0 < c < 1$ there is a natural number $C$ such that for every natural number
$n$ and every family $\mathcal{B}$ of subsets of $\{0, \dots, n - 1\}$ in which each member has more
than $c\sqrt{n}$ elements and any two distinct members share at most one element, some set
$B \subseteq \{0, \dots, n - 1\}$ meets every member of $\mathcal{B}$ in at least $1$ and at most
$C$ elements.

Alon answered the question negatively in the source report (Oberwolfach Report 42/2025,
pp. 2249-2250, Theorem 3; also Theorem 2.1 of his note 'Blocking partial designs and
block-compatible sequences'), recorded on erdosproblems.com/664 (listed as "disproved (Lean)" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 7 December 2026): for large prime
powers $q$ and $n = m = q^2 + q + 1$ there is a partial design of $m$ blocks of size
$> 0.4\sqrt{n}$ on $n$ points such that every set meeting all blocks meets some block in at least
$0.1 \log n$ points, so no constant $C$ works for $c \le 0.4$.

## Sources

- Noga Alon, On designs and partial designs, extended abstract in Oberwolfach Report 42/2025 (Combinatorics, Probability and Computing), pp. 2249-2250, Theorem 3, https://doi.org/10.4171/owr/2025/42; Noga Alon, Blocking partial designs and block-compatible sequences, note, Theorem 2.1, https://web.math.princeton.edu/~nalon/PDFS/remark191.pdf; T. F. Bloom, Erdős Problem #664, erdosproblems.com (listed as "disproved (Lean)" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 7 December 2026), https://www.erdosproblems.com/664.
