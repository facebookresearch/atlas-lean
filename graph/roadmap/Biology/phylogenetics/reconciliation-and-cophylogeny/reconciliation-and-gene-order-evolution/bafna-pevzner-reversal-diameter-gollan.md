# Bafna-Pevzner reversal diameter and 7/4-approximation for unsigned reversals

The largest reversal distance among permutations of n elements is n − 1, attained by the Gollan permutation and its inverse, and sorting unsigned permutations by reversals admits a 7/4-approximation via alternating cycle decompositions.

For an unsigned permutation $\pi$ of $[n]$ let $d(\pi)$ be the minimum number of reversals (inversions of contiguous segments) transforming $\pi$ into the identity, and let $b(\pi)$ be its number of breakpoints when framed by $0$ and $n+1$, so that $d(\pi)\ge b(\pi)/2$. Let $\gamma_n$ denote the Gollan permutation.

**Theorem (Bafna–Pevzner, 1996).** Under the hypotheses above, for every $n\ge2$

$$
\max_{\pi\in S_n}d(\pi)=n-1=d(\gamma_n)=d(\gamma_n^{-1}),
$$

and there is a polynomial-time algorithm sorting every unsigned permutation with at most $\tfrac74\,d(\pi)$ reversals, based on decompositions of the breakpoint graph into short alternating cycles. This confirms Gollan's conjecture on the reversal diameter of the symmetric group.

## Depends on

- [Permutation of 1, …, n as a list of integers](../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/uvalid.md)

## Proof depends on

- [Unsigned breakpoints are at most twice the unsigned reversal distance](../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/ub-le-two-mul-udist.md)
- [Hannenhalli–Pevzner duality](../../../bioinformatics/genome-rearrangements/signed-reversal-distance/sdist-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Breakpoint graph and cycle-based lower bounds for reversal distance.
2. Proof of the n - 1 reversal diameter and extremality of Gollan permutations.
3. 7/4-approximation via short cycle decompositions and probabilistic analysis for signed permutations.

## Sources

- [V. Bafna and P. A. Pevzner, *Genome Rearrangements and Sorting by Reversals*, SIAM Journal on Computing (1996)](https://doi.org/10.1137/s0097539793250627)
