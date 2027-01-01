# Listing graph pairs with a common vertex numbering

Given a finite ordered alphabet $\Sigma$, a multi-stack machine can enumerate all ordered pairs of finite directed graphs labelled by $\Sigma$ up to a common renaming. A graph is $(V,E)$ with $E\subseteq V\times\Sigma\times V$. Renaming uses one bijection from $V_1\cup V_2$ onto $[n]=\{0,\ldots,n-1\}$, applied to both vertex sets and both coordinates of every edge, leaving labels unchanged.

More precisely, on input $n$ and an index $j\ge0$ in binary, the machine tests the $j$-th bit string in lexicographic order of length

$$
2n+2|\Sigma|n^2
$$

with indices starting at zero. It returns no pair for an out-of-range index. Two vertex masks must cover $[n]$, and each of the two edge tables must use only vertices of its own mask. Return the indicated pair exactly when these tests pass, and no pair otherwise. Every numbered pair with this union occurs. Different numberings need not give distinct pairs.

The same assertion for graphs required to have a common vertex set holds by demanding two full masks. Isolated vertices are retained in both versions.

## Depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [Enumerating a predicate](../../../../TheoryOfComputation/computability/enumerators/enumerates.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Use separate counters for the two endpoints and the label. Include the length-zero string for $n=0$, and do not infer masks from the edges.

## Sources

Derived here. For the determinacy problem see G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, *Can One Escape Red Chains? Regular Path Queries Determinacy is Undecidable*, LICS 2018, Theorem I.1 and the following remark, doi:10.1145/3209108.3209120.
