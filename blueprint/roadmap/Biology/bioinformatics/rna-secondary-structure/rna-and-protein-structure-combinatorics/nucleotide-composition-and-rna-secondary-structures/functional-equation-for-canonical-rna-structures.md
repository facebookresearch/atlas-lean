# Functional equation for canonical RNA structures

This page is about the bivariate generating function that counts $r$-canonical RNA secondary structures with minimum arc-length $\lambda$ by length and by number of arcs. It gives the algebraic equation that this function satisfies for every $\lambda$ and $r$, and its closed form.

**Setting.** An RNA secondary structure on $n$ nucleotides is a diagram on $\{1,\dots,n\}$ whose arcs (base pairs) $(i,j)$, $i<j$, are pairwise non-crossing and share no endpoints. It has *minimum arc-length* $\lambda$ if $j-i\ge\lambda$ for every arc. It is *$r$-canonical* if every stack has length at least $r$, where a stack is a maximal run of nested parallel arcs $(i,j),(i+1,j-1),\dots$. Let $s^{[r]}_\lambda(n,l)$ count such structures with $l$ arcs, and let $\mathbf S^{[r]}_\lambda(x,y)=\sum_{n,l}s^{[r]}_\lambda(n,l)x^ny^l$. Here $x$ marks nucleotides and $y$ marks arcs.

**Theorem.** For all positive integers $\lambda$ and $r$, let $\mathbf A^{[r]}(x,y)=1-x^2y+(x^2y)^r$ and $\mathbf B^{[r]}_\lambda(x,y)=(1-x)\mathbf A^{[r]}(x,y)+(x^2y)^r\sum_{i=0}^{\lambda-2}x^i$. Then

$$(x^2y)^r\,\mathbf S^{[r]}_\lambda(x,y)^2-\mathbf B^{[r]}_\lambda(x,y)\,\mathbf S^{[r]}_\lambda(x,y)+\mathbf A^{[r]}(x,y)=0,$$

so that $\mathbf S^{[r]}_\lambda=\dfrac{\mathbf A^{[r]}}{\mathbf B^{[r]}_\lambda}\,\mathbf C\!\Big(\dfrac{(x^2y)^r\mathbf A^{[r]}}{(\mathbf B^{[r]}_\lambda)^2}\Big)$, with $\mathbf C(z)=\frac{1-\sqrt{1-4z}}{2z}$ the Catalan generating function.

## Expansion

The functional equation comes from the usual decomposition of a secondary structure by its first nucleotide, which is either unpaired or paired to some later position. Stacks of length at least $r$ are inserted as blocks of $r$ parallel arcs, and the hairpin restriction removes short arcs. Solving the quadratic gives an algebraic generating function.

## Depends on

- [RNA secondary structure](../../nussinov-algorithm-for-rna-secondary-structure/is-structure.md)

## Proof depends on

- [Waterman's recursion](../../mccaskill-partition-function-for-rna-folding/waterman-number.md)

## Sources

- C. L. Barrett, T. J. X. Li, C. M. Reidys, "RNA secondary structures having a compatible sequence of certain nucleotide ratios", arXiv:1603.03653 (2016), Section "RNA secondary structures", Theorem 6, <https://doi.org/10.48550/arXiv.1603.03653>.
