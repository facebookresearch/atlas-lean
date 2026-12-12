# Hartman-Sharan 1.5-approximation for sorting by transpositions and transreversals

Sorting a signed permutation by transpositions and transreversals, a transposition combined with reversal of one moved block, has a polynomial-time algorithm whose number of operations is at most 3/2 times optimal.

Let $\pi$ be a signed permutation, considered circularly, and let a transposition move a block to another position and a transreversal additionally reverse (with sign change) one of the two exchanged blocks. Let $d_{\mathrm{TT}}(\pi)$ be the minimum number of such operations transforming $\pi$ into the identity.

**Theorem (Hartman–Sharan, 2005).** Under the hypotheses above, there is a polynomial-time algorithm that sorts $\pi$ by transpositions and transreversals using $\mathrm{ALG}(\pi)$ operations with

$$
\mathrm{ALG}(\pi)\le\tfrac32\,d_{\mathrm{TT}}(\pi).
$$

The analysis reduces to simple permutations whose breakpoint graphs have only short cycles, using the equivalence between linear and circular versions of the problem and lower bounds from odd cycles.

## Depends on

None.

## Proof depends on

- [Odd-cycle lower bound](../../../bioinformatics/genome-rearrangements/sorting-by-transpositions/add-one-le-two-mul-add-odd-cycles.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Transpositions, transreversals and the breakpoint graph of signed permutations.
2. Reduction to simple permutations with short cycles.
3. 1.5-approximation analysis.

## Sources

- [T. Hartman and R. Sharan, *A 1.5-approximation algorithm for sorting by transpositions and transreversals*, Journal of Computer and System Sciences (2005)](https://doi.org/10.1016/j.jcss.2004.12.006)
