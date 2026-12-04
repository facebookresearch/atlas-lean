# Consecutive paracyclic interval covers are contractible

In $\mathcal C_T$ for $T=\frac1n\mathbb Z$, put $t_k=k/n$ and let $U_k=\mathcal C_T[t_k,t_k+1]$. For any integers $L\le M$, the simplicial subset $\bigcup_{k=L}^{M}N(U_k)$ of $N(\mathcal C_T)$ is weakly contractible.

## Proof sketch

Induct on $M-L$. The first term has a terminal object. The intersection of $N(U_M)$ with the preceding union equals $N(U_{M-1}\cap U_M)$, since all earlier overlaps are contained in the nearest preceding overlap. This is the nerve of $\mathcal C_T[t_M,t_{M-1}+1]$, a nonempty closed interval of length at most one because $1/n\le1$. Apply the simplicial gluing lemma.

## Depends on

- [Closed intervals give terminal paracyclic slices](paracyclic-closed-interval-slice.md)
- [Nerve of a category](../../../../../simplicial-homotopy-theory/nerve-of-category.md)

## Proof depends on

- [Weakly contractible simplicial subcomplexes glue](simplicial-weak-contractible-union-gluing.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), TheoremB.3 pp382–383, independently repaired consecutive closed-interval induction. Empty intersections are not declared contractible.
