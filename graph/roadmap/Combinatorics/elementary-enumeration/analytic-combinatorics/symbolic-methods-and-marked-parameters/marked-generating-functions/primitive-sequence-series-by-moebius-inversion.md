# Series of primitive sequences by Möbius inversion

In the setting of the [repetition identities](sequence-and-cycle-repetition-identities.md), let $A\in tR[[t]]$ with $R=\mathbb Q[u]$ be the marked series of a class with no size-zero objects, so that the nonempty lists over it have marked series $S=uA/(1-uA)$. Inverting the first repetition identity gives the marked series of the primitive lists:

$$PS = \sum_{k\ge1}\mu(k)\,S_k = \sum_{k\ge1}\mu(k)\,\frac{u^kA_k}{1-u^kA_k},$$

where $\mu$ is the Möbius function and $F_k$ is the simultaneous substitution $t\mapsto t^k$, $u\mapsto u^k$.

The inversion is the Möbius inversion of a divisor sum applied coefficientwise: for each pair of exponents the two sides are finite sums, since $A_k\in t^kR[[t]]$.

## Depends on

- [Repetition identities for sequences and cycles](sequence-and-cycle-repetition-identities.md)
- [Ordinary marked series of sequences](marked-sequences.md)

## Proof depends on

- [Möbius inversion formula for divisor sums](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Repetition identities for sequences and cycles](sequence-and-cycle-repetition-identities.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.4, p. 730](https://ac.cs.princeton.edu/home/AC.pdf), the displayed formula after "Möbius inversion (Equation (3), p. 722) then gives".
