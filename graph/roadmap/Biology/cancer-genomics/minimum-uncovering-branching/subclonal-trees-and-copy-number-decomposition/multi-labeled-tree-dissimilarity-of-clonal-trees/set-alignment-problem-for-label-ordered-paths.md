# Optimal weak label-set alignment score

Let $S=(S_1,\ldots,S_n)$ and $P=(P_1,\ldots,P_m)$ be lists of finite label blocks, pairwise disjoint within each list. A retained finite set $A$ is **weakly feasible** for prefixes of lengths $i\le n$ and $j\le m$ if every label of $A$ occurs in both prefixes and

$$
\operatorname{pos}_S(a)<\operatorname{pos}_S(b)
\quad\Longrightarrow\quad
\operatorname{pos}_P(a)\le \operatorname{pos}_P(b)
$$

for all $a,b\in A$. Thus the retained labels have no strict inversion; labels tied in either input may be separated in the other.

Define a table $D$ by

$$
D(0,j)=D(i,0)=0
$$

and, for in-bounds $i,j$,

$$
D(i+1,j+1)
=
\max\bigl(D(i,j+1),D(i+1,j)\bigr)+|S_{i+1}\cap P_{j+1}|.
$$

Then $D(i,j)$ is the greatest cardinality of a weakly feasible retained set for those prefixes. This includes empty inputs and empty prefixes. Labels absent from one input may occur in the block lists, but no such label can be retained.

## Remarks

The source's claims beyond the statement above.

- The source assumes a common label universe in which “any label $u\in L$ occurs exactly in one of $S_1,S_2,\ldots,S_n$ and exactly in one of $P_1,P_2,\ldots,P_m$.” The statement above needs only pairwise disjoint blocks and requires retained labels to occur in both prefixes.
- The source's boxed comparison is $f(a)\le f(b)\iff g(a)\le g(b)$, which preserves ties in both directions. Its Lemma 1 nevertheless gives the recurrence displayed above; that recurrence computes the weak no-strict-inversion optimum stated here, not the tie-preserving optimum. For example, two labels tied in one list but separated in the other may both be retained by the recurrence.
- Observation 1 states that all intersection cardinalities can be computed in $O(\sum_i|S_i|+\sum_j|P_j|+nm)$ time and space. Lemma 2 states the same bound for the set-alignment problem. These complexity bounds are not part of the theorem above.
- A separate formalized traceback theorem constructs distinct original labels that attain every in-bounds prefix score; the result above packages attainment and optimality as a greatest-element statement.

## Sources

- N. Karpov, S. Malikic, M. K. Rahman and S. C. Sahinalp, *A multi-labeled tree dissimilarity measure for comparing “clonal trees” of tumor progression*, Algorithms for Molecular Biology 14 (2019), 17, section “Set alignment problem” (Lemma 1, Observation 1 and Lemma 2), <https://doi.org/10.1186/s13015-019-0152-9>, PMCID PMC6661107.
