# The acyclic kernel of constant-diagonal paths

The endpoint map $u:P_q\to F$ is a quasi-isomorphism. If $I=\ker q$ and $T=\ker(I_{\mathrm{alg}}\to\mathbb Q\times\mathbb Q)$ is the interval endpoint kernel, its kernel complex is $ I\otimes T$. Here $T^0=t(t-1)\mathbb Q[t]$, $T^1=\mathbb Q[t]dt$, with the restricted polynomial differential.

## Proof sketch

The cochain splitting $i_0$ of $q$ writes $C=M\oplus I$ as complexes. A path in the kernel of $u$ has zero endpoints, and its constant diagonal is consequently zero. Its coefficients lie in $I$; endpoint vanishing on the polynomial part is precisely divisibility by $t(t-1)$. This identifies the kernel with the ordinary tensor complex $I\otimes T$, including the $dt$ part and the tensor differential signs. The cylinder diagonal kernel $I$ is acyclic, so tensor contraction proves this kernel is acyclic. The endpoint map is degreewise surjective; apply the existing kernel-sequence criterion to conclude that it is a quasi-isomorphism. For a finite vector-valued polynomial, a zero value at 0 gives a factor $t$. A zero value at 1 gives the remaining factor $t-1$ by $t^r-1=(t-1)(1+\cdots+t^{r-1})$, applied to its finite coefficient sum.

## Depends on

- [Paths with a constant cylinder diagonal](cylinder-path-pullback-algebra.md)
- [The kernel complex of a cochain-algebra map](../homotopy-and-lifting/cochain-algebra-kernel-complex.md)
- [Quasi-isomorphisms of homological complexes](../../../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/quasi-isomorphism-of-complexes.md)

## Proof depends on

- [The diagonal of a Sullivan cylinder](../cylinders-and-contractible-pairs/sullivan-cylinder-projection.md)
- [Tensoring a contracted rational complex](../cylinders-and-contractible-pairs/tensor-acyclic-rational-complex.md)
- [Quasi Iso g iff](../../../../../../Algebra/not-yet-classified/kernel-sequence/quasi-iso-g-iff.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 3.2 pp283–284, contracted diagonal ideal; §3 p283 polynomial interval; explicit kernel/contraction comparison.
