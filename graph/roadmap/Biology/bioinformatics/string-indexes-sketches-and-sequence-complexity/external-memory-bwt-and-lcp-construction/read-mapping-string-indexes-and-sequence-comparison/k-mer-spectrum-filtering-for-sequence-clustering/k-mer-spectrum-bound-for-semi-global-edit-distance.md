# k-mer spectrum bound for semi-global edit distance

**Definitions.** Let $\Sigma$ be a finite (possibly empty) alphabet with decidable equality; strings are finite sequences of letters of $\Sigma$, the empty string included. For a natural number $k$ ($k = 0$ included) and a string $s = s_0 s_1 \cdots s_{n-1}$, the [$k$-mer spectrum](../../spectrum.md) $\mathrm{spectrum}_k(s)$ is the integer vector indexed by the words $w$ of length $k$ over $\Sigma$ whose entry at $w$ is the number of occurrences of $w$ in $s$: the number of offsets $i$ with $i + k \le n$ at which the window $s_i s_{i+1} \cdots s_{i+k-1}$ is $w$. For an integer vector $v$ indexed by the words of length $k$, let $\mathrm{pos}(v)$ be the sum of its positive entries and $\mathrm{neg}(v)$ the sum of its negative entries. Write $\mathrm{ed}(x, y)$ for the distance that the [edit distance algorithm](../../../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md) returns on strings $x$ and $y$, the least number of unit-cost substitutions, insertions and deletions that transform $x$ into $y$, and call $x$ a substring of $y$ when $y = u x v$ for some strings $u$ and $v$.

**Theorem.**

1. **(Count.)** For every natural number $k$ and every string $s$ of length $n \ge k$, $\mathrm{pos}(\mathrm{spectrum}_k(s)) = n - k + 1$.
2. **(Observation 1, edit distance.)** For all strings $s_1$ and $s_2$ with $\mathrm{ed}(s_1, s_2) = d$ and every $k \ge 1$,

    $$\mathrm{pos}\big(\mathrm{spectrum}_k(s_1) - \mathrm{spectrum}_k(s_2)\big) \le k d, \qquad \mathrm{neg}\big(\mathrm{spectrum}_k(s_1) - \mathrm{spectrum}_k(s_2)\big) \ge -k d.$$

3. **(Observation 2, substrings.)** For all strings $s_1$ and $s_2$ such that $s_1$ is a substring of $s_2$, and every natural number $k$, $\mathrm{neg}\big(\mathrm{spectrum}_k(s_2) - \mathrm{spectrum}_k(s_1)\big) = 0$.
4. **(Lemma, semi-global bound.)** For all strings $s_1$, $s_2$ and $s^*$ such that $s^*$ is a substring of $s_2$ and $\mathrm{ed}(s_1, s^*) = d$, and every $k \ge 1$,

    $$\mathrm{pos}\big(\mathrm{spectrum}_k(s_1) - \mathrm{spectrum}_k(s_2)\big) \le k d.$$

5. **(Filter.)** For all strings $q$ and $s$ and every natural number $d$, if $\mathrm{pos}(\mathrm{spectrum}_k(q) - \mathrm{spectrum}_k(s)) > k d$ for some $k \ge 1$, then no substring $s^*$ of $s$ has $\mathrm{ed}(q, s^*) \le d$. That is, no semi-global alignment of $q$ into $s$, one that aligns all of $q$ with a substring of $s$ at unit cost per substitution, insertion and deletion while leaving the rest of $s$ unaligned at no cost, has edit distance at most $d$.

## Expansion

A single substitution, insertion or deletion touches at most $k$ of the $k$-mer windows of a string, so it can remove at most $k$ occurrences from the spectrum (and add at most $k$); $d$ edits remove at most $kd$, giving Observation 1. A substring's $k$-mers all occur in the superstring, so passing from $s^*$ to $s_2$ only adds counts (Observation 2). Combining, $\mathrm{spectrum}_k(s_1) - \mathrm{spectrum}_k(s_2) \le \mathrm{spectrum}_k(s_1) - \mathrm{spectrum}_k(s^*)$ entrywise, whose positive part is at most $kd$. Because the bound is monotone under taking superstrings, sums of spectra over a subtree of a binary search tree give a valid test that discards whole groups of candidate centroids at once.

## Sources

- M. Ghodsi, B. Liu, M. Pop, "DNACLUST: accurate and efficient clustering of phylogenetic marker genes", BMC Bioinformatics 12:271 (2011), Results, section "Algorithm", subsection "Word-based Filter": the $k$-mer spectrum, $\mathrm{pos}$ and $\mathrm{neg}$, the count $n - k + 1$, Observations 1 and 2, Lemma 1 and the filter stated after it; Additional file 1, part 2, "Proof of the word-based filter lemmas": the proofs of Observation 1 and Lemma 1, <https://doi.org/10.1186/1471-2105-12-271>, PMCID PMC3213679.
