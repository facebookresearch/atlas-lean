# The SWIFT hit for an ε-match contains an ε-core

This page concerns the SWIFT q-gram filter, which reports regions of two sequences that may hold an ε-match. It asks whether, when the q-gram length equals the seed length $s_{\min}$, the hit SWIFT reports for an ε-match holds a starting point (an ε-core) for verification.

**ε-matches.** A pairwise local alignment of length $n$ is a sequence of $n$ columns, each a match or an error (substitution, insertion or deletion); its error rate is the number of error columns divided by $n$. For $\varepsilon > 0$ and a minimal length $n_0$, an *ε-match* is a local alignment with error rate at most $\varepsilon$ and length $n \ge n_0$.

**Seed length and ε-cores.** Let

$$l(n,\varepsilon) = \left\lceil \frac{n - \lfloor \varepsilon n\rfloor}{\lfloor \varepsilon n \rfloor + 1} \right\rceil , \qquad s_{\min} = \min\big(l(n_0,\varepsilon),\ l(n_1,\varepsilon)\big),$$

where $n_1$ is the smallest length greater than $n_0$ that allows one more error than $n_0$. Score matches $+1$ and errors $p = 1 - 1/\varepsilon$. An *ε-core* of an ε-match is a segment of it whose score is at least $s_{\min}$; every error-free segment of length at least $s_{\min}$ is an ε-core.

**SWIFT.** A *$q$-hit* of an alignment is a run of $q$ consecutive match columns, a diagonal stretch of $q$ matches in the dotplot of the two sequences. A *$w \times e$ parallelogram* is the intersection of $e + 1$ consecutive diagonals and $w + 1$ consecutive columns of the dotplot. The SWIFT filter slides over one sequence, looks up its $q$-grams in a $q$-gram index of the other, counts the $q$-hits in bins of consecutive diagonals, and outputs as a *SWIFT hit* each closed parallelogram whose bin counter has reached the threshold $\tau$.

**Lemma.** Run the SWIFT q-gram filter with $q = s_{\min}$ and with parallelogram parameters $(w, e, \tau)$ derived from $\varepsilon$ and $n_0$. Then every ε-match $M$ is overlapped by a SWIFT hit whose intersection with $M$ contains at least $\tau$ $q$-hits of $M$ lying in one $w \times e$ parallelogram, and this intersection contains an error-free segment of length at least $s_{\min}$, hence an ε-core of $M$.

The source states this lemma for "the intersection of a SWIFT hit with an ε-match". Read for an arbitrary hit this fails, since a SWIFT hit disjoint from $M$ contains no part of $M$; its proof uses the hit that SWIFT guarantees for $M$, which is the form stated here.

For example, $n_0 = 20$ and $\varepsilon = 0.1$ give $l(20, 0.1) = \lceil 18/3 \rceil = 6$ and $l(30, 0.1) = \lceil 27/4\rceil = 7$, so $q = s_{\min} = 6$.

## Depends on

- [q-gram filtering lemma for approximate matching](../../../../sequence-alignment/q-gram-filtering-lemma-for-approximate-matching.md)

## Proof depends on

- [q-gram filtering lemma for approximate matching](../../../../sequence-alignment/q-gram-filtering-lemma-for-approximate-matching.md)

## Expansion

SWIFT guarantees, for suitable parallelogram parameters $(w, e, \tau)$ derived from $\varepsilon$ and $n_0$, at least one hit overlapping every ε-match $M$, and the overlap contains at least $\tau$ $q$-hits of $M$ interspersed by at most $e$ errors. Each $q$-hit is a run of $q$ consecutive match columns of $M$, so it is an error-free segment of length $q = s_{\min}$, which scores $s_{\min}$ and is therefore an ε-core of $M$.

## Sources

- B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, Definition and existence of ε-cores, Lemma 2, <https://doi.org/10.1186/1471-2105-12-S9-S15>, PMCID PMC3283304.
