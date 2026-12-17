# Bases for the sections of $L^{\otimes r^2}$ from a good choice

Let $K$, $A$, $g$, $L$, $r$, $A_n(K)$, $j$, a good choice $(i_x)_{x \in A_{r^2}(K)}$, a set $\Gamma$
of representatives in $A_{r^2}(K)$ of $A_{r^2}(K) / A_r(K)$, and the maps $\varphi_x$ and $\varphi$
be as for the [maps defined by a good choice](maps-defined-by-a-good-choice.md). Then $\Gamma(A,
L)$ is a $K$-vector space of dimension $1$, $\Gamma(A, L^{\otimes r^2})$ is a $K$-vector space of
dimension $r^{2g}$, each $\varphi_x$ is injective, and

$$\varphi \colon \Gamma(A, L)^{\Gamma} \to \Gamma(A, L^{\otimes r^2})$$

is an isomorphism of $K$-vector spaces.

## Expansion

The [image-invariance lemma](good-choice-image-invariance.md) supplies the invariance step in the proof of Proposition 2.5. Specialize Riemann–Roch and vanishing from the existing line-bundle proof dependency to obtain $\dim_K\Gamma(A,L)=1$ and $\dim_K\Gamma(A,L^{\otimes r^2})=r^{2g}$, the dimensions recorded by Pazuki in §2.3.2, p. 8.

For the injectivity asserted there, pullback along the surjective isogeny $[r]$ preserves nonzero sections, and the subsequent operations $j$, $t_x^*$, and $i_x$ are isomorphisms on the corresponding section spaces. Thus each $\varphi_x$ is injective; taking a nonzero section in a single summand indexed by a representative in the nonempty set $\Gamma$ shows that $\operatorname{im}\varphi\ne 0$. The count used at the end of §2.3.2, p. 8, is $\#\Gamma=\#(A_{r^2}(K)/A_r(K))=r^{4g}/r^{2g}=r^{2g}$: in characteristic zero the geometric $n$-torsion has $n^{2g}$ points, and the rationality hypothesis on the $r^2$-torsion covers both $n=r$ and $n=r^2$. Since $\Gamma(A,L)$ is one-dimensional, the source of $\varphi$ therefore has dimension $r^{2g}$.

The remaining representation-theoretic input is Mumford’s theorem that the theta group of $M=L^{\otimes r^2}$ acts irreducibly on $\Gamma(A,M)$, together with the induced projective action of $K(M)=\{x\in A(K):t_x^*M\cong M\}$ and the identification $K(M)=A_{r^2}(K)$. Pazuki invokes Mumford and David–Philippon in the proof of Proposition 2.5, p. 8. With that input, the nonzero invariant image is the entire target, so $\varphi$ is surjective and hence an isomorphism by equality of dimensions.

## Depends on

- [Maps from the sections of L to the sections of $L^{\otimes r^2}$ defined by a good choice](maps-defined-by-a-good-choice.md)

## Proof depends on


- [Line bundles on abelian varieties](../../line-bundles-on-abelian-varieties.md)
- [Theorem of the cube, theorem of the square and the seesaw principle](../../theorem-of-the-cube.md)
- [The image of the good-choice map is invariant under torsion translations](good-choice-image-invariance.md)

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), read in
  arXiv:0907.1458v2, <https://arxiv.org/pdf/0907.1458v2>: §2.3.2, p. 8 (the dimensions, the
  injectivity of $\varphi_x$, Proposition 2.5 and its proof). The published version was not read,
  and the numbering of §2.3 (Lemma 2.4, Proposition 2.5) was not compared with it.
- D. Mumford, *On the equations defining abelian varieties* I, Invent. Math. 1 (1966), as cited by
  Pazuki.
- S. David and P. Philippon, *Minorations des hauteurs normalisées des sous-variétés de variétés
  abéliennes II*, Comment. Math. Helv. 77 (2002), 639–700, as cited by Pazuki.
