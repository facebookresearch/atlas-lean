# Möbius inversion for simultaneous size, mark and length scaling

Let $H\in tR[[t]]$, with $R=\mathbb Q[u_1,\ldots,u_d]$, be the ordinary marked series of a class $X$ with no size-zero objects, and let $w$ be a further indeterminate recording the number of components, so that weighted series lie in $R[w][[t]]$. For $F\in R[w][[t]]$ write $F_r$ for the simultaneous scaling $t\mapsto t^r$, $u_i\mapsto u_i^r$, $w\mapsto w^r$.

The nonempty lists over $X$ have weighted series $S = wH/(1-wH)$. Inverting the [first repetition identity](weighted-repetition-identities.md) gives the weighted series of the primitive ones:

$$PS = \sum_{r\ge1}\mu(r)\,S_r = \sum_{r\ge1}\mu(r)\,\frac{w^rH_r}{1-w^rH_r},$$

where $\mu$ is the Möbius function. The inversion is Möbius inversion of a divisor sum, applied to each coefficient: for a fixed power of $t$, of the $u_i$ and of $w$, only the finitely many $r$ dividing the recorded size contribute.

## Depends on

- [Weighted repetition identities for lists and cycles](weighted-repetition-identities.md)
- [Ordinary marked series of sequences](marked-sequences.md)

## Proof depends on

- [Möbius inversion formula for divisor sums](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.4, p. 730](https://ac.cs.princeton.edu/home/AC.pdf), where the repetition sum is inverted coefficient by coefficient with the Möbius function (Equation (3), p. 722), there with one mark; the scaling here acts on the parameter marks and on $w$ as well.
