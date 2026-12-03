# Integer-graded mixed complexes

An integer-graded mixed complex over k is a graded k-module C_n, n∈ℤ, with b:C_n→C_{n−1}
and B:C_n→C_{n+1}, satisfying b²=B²=bB+Bb=0. Equivalently, after cochain reindexing it
is a DG module over Λ=k[ε]/(ε²) with |ε|=−1.

## Construction

Put $C^j=C_{-j}$ and $d=b$, so $d$ has cochain degree $+1$. Let $\epsilon$ act by $B$, of degree $-1$. The relations $B^2=0$ and $bB+Bb=0$ are exactly the square-zero action and differential compatibility for the graded algebra $\Lambda$ with zero differential.

## Depends on

- [Modules over a ring](../../../../Algebra/modules/module.md)
- [Cochain complexes](../cochain-complex.md)

## Sources

- Bernhard Keller, On differential graded categories, ICM Madrid 2006, Vol.II, 151–190 — [checked edition](https://arxiv.org/abs/math/0601185), §5.3 mixed DG-module convention.
- Barry Dayton and Charles Weibel, Module structures on the Hochschild and cyclic homology of graded rings, Algebraic K-Theory and Algebraic Topology, NATO ASI SeriesC 407 (1993), 63–90 — [checked edition](https://sites.math.rutgers.edu/~weibel/archive/papers-dir/DW-hhhc-1space.pdf), §6 mixed-complex definition in nonnegative chain degrees, p. 26; the integer-graded convention is supplied by the DG-module construction and cochain reindexing above.

## Expansion

Construct the square-zero graded algebra $\Lambda$ and its integer-graded differential modules, then implement the displayed chain/cochain reindexing and the two inverse assignments. The integer grading, degree of the square-zero generator and differential compatibility must be retained.

A mixed complex restricted to nonnegative chain degrees does not supply this unbounded integer-graded model.
