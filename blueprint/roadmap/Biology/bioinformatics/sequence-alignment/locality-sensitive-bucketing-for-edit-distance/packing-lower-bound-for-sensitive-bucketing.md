# Packing lower bound for sensitive bucketing

This page bounds from below how many buckets a locality-sensitive bucketing function for the edit distance must give one sequence. The bound depends on how many mutually distant sequences lie near that sequence.

**Setting.** Fix an alphabet $\Sigma$ with $|\Sigma| > 1$ and $n \ge 1$, and let $S_n = \Sigma^n$ with the Levenshtein (edit) distance $\operatorname{edit}$. For a set $B$ of buckets, a bucketing function is a map $f : S_n \to \mathcal{P}(B)$, where $\mathcal{P}(B)$ is the power set of $B$. So $f(s)$ is the set of buckets that hold $s$, and $|f(s)|$ is their number. For integers $0 \le d_1 < d_2$, $f$ is **$(d_1, d_2)$-sensitive** if for all $s, t \in S_n$

$$\operatorname{edit}(s,t) \le d_1 \Rightarrow f(s) \cap f(t) \neq \emptyset, \qquad \operatorname{edit}(s,t) \ge d_2 \Rightarrow f(s) \cap f(t) = \emptyset.$$

Write $N^d_n(s) = \{t \in S_n : \operatorname{edit}(s,t) \le d\}$ for the $d$-neighbourhood of $s \in S_n$.

**Lemma.** Let $s \in S_n$ and let $x$ be a natural number. If $N^{d_1}_n(s)$ contains $x$ sequences with pairwise edit distance at least $d_2$, then every $(d_1,d_2)$-sensitive $f$ has $|f(s)| \ge x$.

## Sources

- K. Chen, M. Shao, "Locality-sensitive bucketing functions for the edit distance", Algorithms for Molecular Biology 18 (2023) 7, Lemma 1, <https://doi.org/10.1186/s13015-023-00234-2>, PMCID PMC10367278.
