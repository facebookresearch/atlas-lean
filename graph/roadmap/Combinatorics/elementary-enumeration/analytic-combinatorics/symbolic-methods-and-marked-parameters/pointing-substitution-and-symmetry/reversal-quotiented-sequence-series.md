# Generating function of finite sequences up to reversal

Let $X$ be a combinatorial class with ordinary generating function $H(t)$ and no objects of size zero. Two finite lists of objects from $X$ are equivalent exactly when one is the other or its reversal. The size of an equivalence class is the sum of the entry sizes in any representative. The ordinary generating function of the quotient, including the empty list, is

$$\frac{1}{2(1-H(t))}+\frac{1+H(t)}{2(1-H(t^2))},$$

with inverses in $\mathbb Q[[t]]$.

## Depends on

- [Sequence construction for unlabelled classes](../ordinary-symbolic-method/sequence-construction.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)

## Proof depends on

- [Bipartite Pólya enumeration of AT/GC alternations in circular DNA](../../../../../Biology/bioinformatics/networks-gene-sets-and-microbial-communities/statistical-and-combinatorial-genomic-data-analysis/necklace-counting-of-base-pair-alternations/bipartite-polya-enumeration-of-at-gc-alternations-in-circular-dna.md)
- [Ordinary generating function of a sequence class](../ordinary-symbolic-method/sequence-generating-function.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Note I.58, Eq. (89), p. 85 (reflection cycle types); Notes I.59, Eq. (91), and I.60, p. 86 (orbit and reversal series); §I.2.1, pp. 25–26 (sequence sizes); Appendix A.5, p. 731 (formal inverses)](https://ac.cs.princeton.edu/home/AC.pdf).
