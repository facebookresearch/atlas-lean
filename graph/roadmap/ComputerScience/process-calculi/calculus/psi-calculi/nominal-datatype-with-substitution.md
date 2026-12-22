# Nominal datatype with substitution

Fix a countably infinite set $\mathcal N$ of names. A nominal datatype consists of a nominal set $S$ over $\mathcal N$ and a family of equivariant operations. To equip it with substitution by elements of a nominal datatype $U$ over the same names, give an equivariant operation that returns $X[\vec a:=\vec Y]\in S$ for $X\in S$, a finite list $\vec a=(a_1,\ldots,a_k)$ of distinct names, and a list $\vec Y=(Y_1,\ldots,Y_k)$ in $U$ of the same length, where $k\ge 0$. Name permutations act componentwise on the lists. Write $\mathrm n(Z)$ for least finite support and $\mathrm n(\vec Y)=\bigcup_{i=1}^k\mathrm n(Y_i)$. The operation must meet both requirements:

1. If each $a_i$ lies in $\mathrm n(X)$, then $\mathrm n(\vec Y)\subseteq\mathrm n(X[\vec a:=\vec Y])$.
2. Let $\vec b=(b_1,\ldots,b_k)$ be a list of distinct names, each fresh for $X$ and absent from $\vec a$. If $\pi$ is the product of the disjoint transpositions $(a_i\ b_i)$ for $1\le i\le k$, then $X[\vec a:=\vec Y]=(\pi\cdot X)[\vec b:=\vec Y]$.

## Depends on

- [Nominal set](../../../programming-language-semantics/nominal-sets/nominal-set.md)
- [Transposition of two atoms](../../../programming-language-semantics/nominal-sets/swap.md)
- [Least finite support of an element](../../../programming-language-semantics/nominal-sets/supp.md)
- [Freshness of an atom for an element](../../../programming-language-semantics/nominal-sets/fresh.md)
- [Equivariant elements of a nominal set](../../../programming-language-semantics/nominal-sets/is-equivariant.md)

## Proof depends on

None.

## Sources

- J. Bengtson, M. Johansson, J. Parrow and B. Victor, "Psi-calculi: a framework for mobile processes with nominal data and logic", Logical Methods in Computer Science 7(1:11) (2011), doi:10.2168/LMCS-7(1:11)2011, §2.1, pp. 3–4.
