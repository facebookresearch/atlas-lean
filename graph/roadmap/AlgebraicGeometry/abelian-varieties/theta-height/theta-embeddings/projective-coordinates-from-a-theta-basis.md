# Projective coordinates from an ordered theta basis

Let $K$ be a field of characteristic zero and $A$ an abelian variety of dimension $g$ over $K$. Let $L$ be a symmetric ample line bundle on $A$, rigidified at the origin and inducing a principal polarization. Fix an even integer $r>0$ such that all geometric points killed by multiplication by $r^2$ are $K$-rational. Write $A[n](K)$ for the group of $K$-points killed by $n$, and put $M=L^{\otimes r^2}$ and $N=r^{2g}$.

Choose the rigidification-compatible isomorphism $j:[r]^*L\to M$, a good choice of isomorphisms $i_x:t_x^*M\to M$ for $x\in A[r^2](K)$, and ordered representatives $x_1,\ldots,x_N$ of $A[r^2](K)/A[r](K)$. Here $[r]$ is multiplication by $r$ and $t_x$ is translation by $x$. Write $U=H^0(A,L)$, $V=H^0(A,M)$ and let $\varphi_x:U\to V$ be the section map attached to $j$ and $i_x$.

With $\mathbb P$ parametrizing one-dimensional quotients, the ordered isomorphism

$$
U^{\oplus N}\longrightarrow V,\qquad (s_i)_{i=1}^N\longmapsto\sum_{i=1}^N\varphi_{x_i}(s_i)
$$

gives an isomorphism $c:\mathbb P(V)\to\mathbb P_K^{N-1}$. For a field extension $F/K$ and a one-dimensional quotient $q:V\otimes_K F\to Q$, its coordinates are

$$
c(q)=[q(\varphi_{x_1}(s)):\cdots:q(\varphi_{x_N}(s))],
$$

using any common nonzero $s\in U$ and any identification $Q\cong F$.

## Depends on

- [Abelian varieties over a field](../../abelian-schemes/abelian-scheme.md)
- [Is Ample Line](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)
- [Symmetry of a line bundle](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md)
- [Polarization](../../polarization.md)
- [Good choice of isomorphisms](good-choice-of-isomorphisms.md)
- [The rigidified multiplication isomorphism](multiplication-by-r-and-r-torsion-translations.md)
- [Section maps defined by a good choice](maps-defined-by-a-good-choice.md)
- [Basis of sections from a good choice](bases-for-sections-of-l-tensor-r-squared.md)
- [Projective space over a field](../../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md)
- [The complete linear system map](complete-linear-system-map.md)

## Proof depends on

- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), parts 2 and 3, for the finite étale kernels of $[r^2]$ and $[r]$ and their geometric point counts in characteristic zero.
- [Lagrange's theorem](../../../../GroupTheory/group-basics/lagrange-theorem.md), for the index of $A[r](K)$ in $A[r^2](K)$ under the rationality hypothesis.

## Sources

- J. S. Milne, [*Abelian Varieties*](https://www.jmilne.org/math/CourseNotes/AV.pdf), version 2.00 (2008), Chapter I, Theorem 7.2 and Remark 7.3, pp. 33–34, for the degree, étaleness and torsion count over a separably closed field.

- F. Pazuki, [*Theta height and Faltings height*](https://www.numdam.org/item/BSMF_2012__140_1_19_0.pdf), *Bulletin de la Société mathématique de France* **140** (2012), §§2.3.1–2.3.2, pp. 27–29, Proposition 2.5 and (2); [arXiv:0907.1458v2](https://arxiv.org/pdf/0907.1458v2), pp. 7–9. The proof of Proposition 2.5 cites D. Mumford, *On the equations defining abelian varieties I*, *Inventiones Mathematicae* **1** (1966), pp. 287–354 (not read; unverified), for the theta group argument.
- The Stacks Project, version `c3044306`, [Example 27.21.2](https://stacks.math.columbia.edu/tag/0FCY), for coordinates of a quotient in an ordered basis.
