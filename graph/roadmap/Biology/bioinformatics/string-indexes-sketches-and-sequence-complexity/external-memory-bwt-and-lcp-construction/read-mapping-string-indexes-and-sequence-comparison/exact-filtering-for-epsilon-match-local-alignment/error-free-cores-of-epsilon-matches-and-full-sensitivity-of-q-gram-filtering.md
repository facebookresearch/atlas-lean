# Error-free cores of ε-matches and full sensitivity of q-gram filtering

**ε-matches.** A pairwise local alignment of length $n$ is a sequence of $n$ columns, each a match or an error (substitution, insertion or deletion); its error rate is the number of error columns divided by $n$. For $\varepsilon > 0$ and a minimal length $n_0$, an *ε-match* is a local alignment with error rate at most $\varepsilon$ and length $n \ge n_0$. Score matches $+1$ and errors $p = 1 - 1/\varepsilon$; an *ε-X-drop* is a run of consecutive columns with total score at most $X p$ (that is, a drop worth $X$ errors).

**Seed length.** In the pigeonhole step of the proof of Lemma 1, an ε-match of length $n$ has at most $\lfloor \varepsilon n \rfloor$ errors, hence at least $n - \lfloor\varepsilon n\rfloor$ match columns split into at most $\lfloor\varepsilon n\rfloor + 1$ error-free segments, so it contains an error-free segment of length at least

$$l(n,\varepsilon) = \left\lceil \frac{n - \lfloor \varepsilon n\rfloor}{\lfloor \varepsilon n \rfloor + 1} \right\rceil .$$

The function $n \mapsto l(n,\varepsilon)$ is sawtooth-shaped (not monotone), but its successive minima increase, so over all $n \ge n_0$ its minimum is

$$s_{\min} = \min\big(l(n_0,\varepsilon),\ l(n_1,\varepsilon)\big),$$

where $n_1$ is the smallest length greater than $n_0$ that allows one more error than $n_0$. An *ε-core* of an ε-match is a segment of it whose score (matches $+1$, errors $p$) is at least $s_{\min}$. An ε-core may contain errors: an error-free segment of length $s_{\min}$ extended by one error column and enough further match columns still scores at least $s_{\min}$. Every error-free segment of length at least $s_{\min}$ is an ε-core, and the cores guaranteed by the two lemmas below are of this error-free kind.

**Lemma 1.** Every ε-match contains an error-free segment of length at least $s_{\min}$, hence at least one ε-core.

**Lemma 2.** Run the SWIFT q-gram filter with $q = s_{\min}$ and with parallelogram parameters $(w, e, \tau)$ derived from $\varepsilon$ and $n_0$. Then every ε-match $M$ is overlapped by a SWIFT hit whose intersection with $M$ contains at least $\tau$ $q$-hits of $M$ lying in one $w \times e$ parallelogram, and this intersection contains an error-free segment of length at least $s_{\min}$, hence an ε-core of $M$.

The source states Lemma 2 for "the intersection of a SWIFT hit with an ε-match". Read for an arbitrary hit this fails, since a SWIFT hit disjoint from $M$ contains no part of $M$; its proof uses the hit that SWIFT guarantees for $M$, which is the form stated here.

**Maximal ε-matches.** Two ε-matches *overlap* if they share an aligned position. An ε-match $A$ without an ε-X-drop is *maximal* (among ε-matches without an ε-X-drop) if every strictly longer ε-match $B$ without an ε-X-drop that overlaps $A$ leaves a part of $A$ outside $B$ (an overhang) of length at least $n_0$. So of two overlapping ε-matches without an ε-X-drop only the longer one is kept, unless the overhang of the shorter one has length at least the minimal ε-match length $n_0$, in which case both are kept.

**Theorem (full sensitivity).** Let $\mathcal{M}$ be the set of ε-matches between two sequences without an ε-X-drop that are maximal among ε-matches without an ε-X-drop. Consider the algorithm that

1. filters with SWIFT ($q = s_{\min}$);
2. finds all ε-cores in SWIFT hits;
3. applies the ε-X-drop core filter: it splits every ε-core at each ε-X-drop it contains, dividing it into several ε-cores;
4. extends with ε-X-drop extension, run to the left and right of each original (undivided) ε-core;
5. cuts from each extension the longest ε-match $A$ containing that ε-core, and then searches the same extension again, twice and recursively, for further ε-matches containing the core: once among those that start no earlier than $A$ and end at least $n_0$ columns after the end of $A$, and once among those that end no later than $A$ and start at least $n_0$ columns before the start of $A$;
6. removes overlaps: it sorts the resulting ε-matches, discards duplicates, and for every two overlapping ε-matches discards the shorter one unless its part outside the longer one has length at least $n_0$.

It reports exactly the ε-matches in $\mathcal{M}$. The repeated search in step 5 is needed: a maximal ε-match through the same core as $A$ but overhanging it by at least $n_0$ columns is never the longest ε-match containing that core, so cutting $A$ alone would never report it. The source describes the step as "In case there is another maximal ε-match containing the ε-core, we have to recurse this search twice with the lists reduced by the following entries", and for the second recursive call prints "all start positions before the start position of the longest ε-match minus $n_0$ and all end positions behind the end position of the longest ε-match"; step 5 corrects that printed slip (removing start positions after $\mathrm{start}(A) - n_0$, so retained candidates start at most $\mathrm{start}(A) - n_0$ and end at most $\mathrm{end}(A)$) to match the left overhang of length at least $n_0$ required by maximality. Step 6 is needed: an ε-match cut in step 5 is the longest one containing its ε-core but need not be maximal, and an ε-match containing two ε-cores is found twice.

For example, $n_0 = 20$ and $\varepsilon = 0.1$ give $l(20, 0.1) = \lceil 18/3 \rceil = 6$ and $l(30, 0.1) = \lceil 27/4\rceil = 7$, so $q = s_{\min} = 6$.

## Depends on

- [q-gram filtering lemma for approximate matching](../../../../sequence-alignment/q-gram-filtering-and-approximate-matching/q-gram-filtering-lemma-for-approximate-matching.md)
- [The table computes the optimal local alignment score](../../../../sequence-alignment/smith-waterman-local-alignment/sw-tab-eq-local-score.md)

## Expansion

Errors spread evenly over the alignment minimize the longest error-free run, which gives Lemma 1. SWIFT guarantees, for suitable parallelogram parameters $(w, e, \tau)$ derived from $\varepsilon$ and $n_0$, at least one hit overlapping every ε-match $M$, and the overlap contains at least $\tau$ $q$-hits of $M$ interspersed by at most $e$ errors. Each $q$-hit is a run of $q$ consecutive match columns of $M$, so it is an error-free segment of length $q = s_{\min}$, which scores $s_{\min}$ and is therefore an ε-core of $M$ (Lemma 2). In the theorem, every ε-match in $\mathcal{M}$ thus has a detected core inside it; because the ε-match contains no ε-X-drop, step 3 leaves the portion of that core inside the ε-match undivided and X-drop extension spans the whole ε-match, so cutting the longest ε-match $A$ without an ε-X-drop containing that core portion yields it or a longer ε-match without an ε-X-drop that overlaps it. In the second case $A$ is strictly longer, so the ε-match from $\mathcal{M}$ cannot reach beyond both ends of $A$, and its maximality among ε-matches without an ε-X-drop gives it a part outside $A$ of length at least $n_0$, so it lies in one of the two classes searched again in step 5. The overlap removal of step 6 then keeps exactly the ε-matches without an ε-X-drop that are maximal among ε-matches without an ε-X-drop. Setting a seed-and-extend aligner's word size to $s_{\min}$ gives the same lossless seeding guarantee.

## Sources

- B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC Bioinformatics 12 (Suppl. 9) (2011) S15, Methods (definitions of ε-match, ε-X-drop and ε-core; Lemmas 1–2 and proof of Lemma 1; Theorem; Steps 1–5; Fig. 4 example; Fig. 6), <https://doi.org/10.1186/1471-2105-12-S9-S15>, PMCID PMC3283304.
