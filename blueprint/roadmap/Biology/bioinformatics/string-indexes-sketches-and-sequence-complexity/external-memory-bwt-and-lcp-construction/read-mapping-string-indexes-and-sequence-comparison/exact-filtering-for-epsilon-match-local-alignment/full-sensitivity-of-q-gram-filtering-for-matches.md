# Full sensitivity of q-gram filtering for ε-matches

This page concerns the STELLAR local aligner, which filters two sequences with SWIFT and then verifies the SWIFT hits by finding ε-cores, extending them and cutting ε-matches from the extensions. It asks which ε-matches this pipeline reports.

**ε-matches.** A pairwise local alignment of length $n$ is a sequence of $n$ columns, each a match or an error (substitution, insertion or deletion); its error rate is the number of error columns divided by $n$. For $\varepsilon > 0$ and a minimal length $n_0$, an *ε-match* is a local alignment with error rate at most $\varepsilon$ and length $n \ge n_0$. Score matches $+1$ and errors $p = 1 - 1/\varepsilon$; for a given $X > 0$, an *ε-X-drop* is a run of consecutive columns with total score at most $X p$ (that is, a drop worth $X$ errors).

**Seed length and ε-cores.** Let

$$l(n,\varepsilon) = \left\lceil \frac{n - \lfloor \varepsilon n\rfloor}{\lfloor \varepsilon n \rfloor + 1} \right\rceil , \qquad s_{\min} = \min\big(l(n_0,\varepsilon),\ l(n_1,\varepsilon)\big),$$

where $n_1$ is the smallest length greater than $n_0$ that allows one more error than $n_0$. An *ε-core* of an ε-match is a segment of it whose score (matches $+1$, errors $p$) is at least $s_{\min}$.

**SWIFT hits.** A *$q$-hit* is a run of $q$ consecutive match columns, a diagonal stretch of $q$ matches in the dotplot of the two sequences; a *$w \times e$ parallelogram* is the intersection of $e + 1$ consecutive diagonals and $w + 1$ consecutive columns of the dotplot. The SWIFT q-gram filter, with parallelogram parameters $(w, e, \tau)$ derived from $\varepsilon$ and $n_0$, outputs as a *SWIFT hit* each parallelogram region in which it has counted at least $\tau$ $q$-hits.

**Maximal ε-matches.** Two ε-matches *overlap* if they share an aligned position. An ε-match $A$ without an ε-X-drop is *maximal* (among ε-matches without an ε-X-drop) if every strictly longer ε-match $B$ without an ε-X-drop that overlaps $A$ leaves a part of $A$ outside $B$ (an overhang) of length at least $n_0$. So of two overlapping ε-matches without an ε-X-drop only the longer one is kept, unless the overhang of the shorter one has length at least the minimal ε-match length $n_0$, in which case both are kept.

**The algorithm.** Consider the algorithm that

1. filters with SWIFT ($q = s_{\min}$);
2. finds all ε-cores in SWIFT hits;
3. applies the ε-X-drop core filter: it splits every ε-core at each ε-X-drop it contains, dividing it into several ε-cores;
4. extends with ε-X-drop extension, run to the left and right of each original (undivided) ε-core;
5. cuts from each extension the longest ε-match $A$ containing that ε-core, and then searches the same extension again, twice and recursively, for further ε-matches containing the core: once among those that start no earlier than $A$ and end at least $n_0$ columns after the end of $A$, and once among those that end no later than $A$ and start at least $n_0$ columns before the start of $A$;
6. removes overlaps: it sorts the resulting ε-matches, discards duplicates, and for every two overlapping ε-matches discards the shorter one unless its part outside the longer one has length at least $n_0$.

**Theorem.** Let $\mathcal{M}$ be the set of ε-matches between two sequences without an ε-X-drop that are maximal among ε-matches without an ε-X-drop, and run the algorithm of steps 1 to 6 on the two sequences. It reports exactly the ε-matches in $\mathcal{M}$.

The repeated search in step 5 is needed: a maximal ε-match through the same core as $A$ but overhanging it by at least $n_0$ columns is never the longest ε-match containing that core, so cutting $A$ alone would never report it. The source describes the step as "In case there is another maximal ε-match containing the ε-core, we have to recurse this search twice with the lists reduced by the following entries", and for the second recursive call prints "all start positions before the start position of the longest ε-match minus $n_0$ and all end positions behind the end position of the longest ε-match"; step 5 corrects that printed slip (removing start positions after $\mathrm{start}(A) - n_0$, so retained candidates start at most $\mathrm{start}(A) - n_0$ and end at most $\mathrm{end}(A)$) to match the left overhang of length at least $n_0$ required by maximality. Step 6 is needed: an ε-match cut in step 5 is the longest one containing its ε-core but need not be maximal, and an ε-match containing two ε-cores is found twice.

## Depends on

- [q-gram filtering lemma for approximate matching](../../../../sequence-alignment/q-gram-filtering-lemma-for-approximate-matching.md)
- [The table computes the optimal local alignment score](../../../../sequence-alignment/smith-waterman-local-alignment/sw-tab-eq-local-score.md)
- [Every ε-match contains an error-free ε-core](every-match-contains-an-error-free-core.md)
- [The SWIFT hit for an ε-match contains an ε-core](the-swift-hit-for-an-match-contains-an-core.md)

## Proof depends on

- [q-gram filtering lemma for approximate matching](../../../../sequence-alignment/q-gram-filtering-lemma-for-approximate-matching.md)
- [The table computes the optimal local alignment score](../../../../sequence-alignment/smith-waterman-local-alignment/sw-tab-eq-local-score.md)
- [Every ε-match contains an error-free ε-core](every-match-contains-an-error-free-core.md)
- [The SWIFT hit for an ε-match contains an ε-core](the-swift-hit-for-an-match-contains-an-core.md)

## Expansion

In the theorem, every ε-match in $\mathcal{M}$ thus has, by the two lemmas, a detected core inside it; because the ε-match contains no ε-X-drop, step 3 leaves the portion of that core inside the ε-match undivided and X-drop extension spans the whole ε-match, so cutting the longest ε-match $A$ without an ε-X-drop containing that core portion yields it or a longer ε-match without an ε-X-drop that overlaps it. In the second case $A$ is strictly longer, so the ε-match from $\mathcal{M}$ cannot reach beyond both ends of $A$, and its maximality among ε-matches without an ε-X-drop gives it a part outside $A$ of length at least $n_0$, so it lies in one of the two classes searched again in step 5. The overlap removal of step 6 then keeps exactly the ε-matches without an ε-X-drop that are maximal among ε-matches without an ε-X-drop.

## Sources

- B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, Theorem (after Step 5), <https://doi.org/10.1186/1471-2105-12-S9-S15>, PMCID PMC3283304.
