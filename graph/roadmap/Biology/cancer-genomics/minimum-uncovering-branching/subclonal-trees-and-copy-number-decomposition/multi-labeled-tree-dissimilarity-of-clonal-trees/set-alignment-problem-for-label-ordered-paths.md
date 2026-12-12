# Optimal weak label-set alignment score

Let $S=(S_1,\ldots,S_n)$ and $P=(P_1,\ldots,P_m)$ be lists of finite label blocks, pairwise disjoint within each list. For a label $a$ occurring in a list, $\operatorname{pos}_S(a)$ or $\operatorname{pos}_P(a)$ is the index of its unique containing block in that list. A retained finite set $A$ is **weakly feasible** for prefixes of lengths $i\le n$ and $j\le m$ if every label of $A$ occurs in both prefixes and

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

- The source assumes a common label universe in which “any label $u\in L$ occurs exactly in one of $S_1,S_2,\ldots,S_n$ and exactly in one of $P_1,P_2,\ldots,P_m$.” (Section “Set alignment problem”.)
- “Let $D(i,j)$ be the size of the set which is answer of the Set Alignment Problem for the instance where input sequences are $(S_1,\ldots,S_i)$ and $(P_1,\ldots,P_j)$ … $D(i,j)=\max(D(i,j-1),D(i-1,j))+|S_i\cap P_j|$, for all positive integers $i$ and $j$.” (Section “Set alignment problem”, Lemma 1.)
- “Total time and total space required for calculating number of labels in each of the sets $S_i\cap P_j$, where $i\in[n]$ and $j\in[m]$, are both $O(\sum_i|S_i|+\sum_j|P_j|+nm)$.” (Section “Set alignment problem”, Observation 1.) “The Set Alignment Problem is solvable in $O(\sum_i|S_i|+\sum_j|P_j|+nm)$ time and space.” (Lemma 2.)

## Sources

- N. Karpov, S. Malikic, M. K. Rahman and S. C. Sahinalp, *A multi-labeled tree dissimilarity measure for comparing “clonal trees” of tumor progression*, Algorithms for Molecular Biology 14 (2019), 17, section “Set alignment problem” (Lemma 1, Observation 1 and Lemma 2), <https://doi.org/10.1186/s13015-019-0152-9>, PMCID PMC6661107.
