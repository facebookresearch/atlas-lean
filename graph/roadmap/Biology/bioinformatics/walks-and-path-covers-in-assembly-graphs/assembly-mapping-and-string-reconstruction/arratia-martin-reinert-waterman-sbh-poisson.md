# Arratia-Martin-Reinert-Waterman Poisson approximation for sequencing by hybridization

In a random sequence, the occurrences of long repeated words behave approximately like a Poisson process, with explicit error bounds from the Chen–Stein method; this gives the asymptotic probabilities of repeat configurations that obstruct reconstruction of a sequence from its k-mer spectrum.

Let $A_1A_2\cdots A_n$ be i.i.d. letters from a finite alphabet with probabilities $p_a$, $\lambda=\sum_ap_a^2\in(0,1)$, and let $W_n$ count declumped pairs of positions $i<j$ at which a common word of length $t=t(n)$ starts (keeping only the leftmost pair of each run of overlapping matches). Let $k=t+1$ be the probe length in sequencing by hybridization.

**Theorem (Arratia–Martin–Reinert–Waterman, 1996).** Under the hypotheses above, if $n\to\infty$ and $t(n)\to\infty$ with $\mathbb E\,W_n$ bounded, the process of declumped repeat positions is approximated by a Poisson process with explicit total-variation error tending to $0$; in particular

$$
d_{\mathrm{TV}}\big(\mathcal L(W_n),\ \mathrm{Poisson}(\mathbb E\,W_n)\big)\longrightarrow0 .
$$

Applied jointly to the counts of repeated $(k-1)$-words and of their relative arrangements, the approximation gives the asymptotic probability of events such as the absence of any repeated $(k-1)$-word, which guarantees that the $k$-mer spectrum determines the sequence, and the absence of the interleaved and triple repeats that typically cause ambiguity; the exact uniqueness criterion requires the source's conventions on maximal repeats and sequence ends.

## Depends on

None.

## Proof depends on

- [Chen–Stein Poisson approximation: two moments suffice](../../../../Probability/central-limit-theorems/poisson-limit-theorem/chen-stein-poisson-approximation-two-moments-suffice.md)
- [A sequence with an interleaved pair of maximal repeats has a confusable partner](../../sequencing-and-genome-assembly/bidirected-de-bruijn-graph-construction/exists-confusable-of-interleaved.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. k-mer spectrum and the repeat structures that destroy uniqueness (interleaved pairs, triples).
2. Chen-Stein Poisson process approximation for leftmost repeat occurrences with error bounds.
3. Asymptotic formula for the probability of unique reconstruction.

## Sources

- [R. Arratia, D. Martin, G. Reinert and M. S. Waterman, *Poisson Process Approximation for Sequence Repeats, and Sequencing by Hybridization*, Journal of Computational Biology (1996)](https://doi.org/10.1089/cmb.1996.3.425)
