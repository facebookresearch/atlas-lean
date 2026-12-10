# Change of group for torsor classes

Let $(\mathcal{C}, J)$ be a site and $R$ a ring, with the hypotheses of
[The class of a torsor](class-of-a-torsor.md), $f \colon M \to M'$ a morphism of sheaves of
$R$-modules and $P$ an $M$-torsor. Then

$$f_*[P] = [P \times^M M'] \in \operatorname{Ext}^1(R, M'),$$

where $f_* \colon \operatorname{Ext}^1(R, M) \to \operatorname{Ext}^1(R, M')$ is composition with
$f$. On the small étale site of a scheme $X$, for constant sheaves of finite abelian groups and the
torsor of a Galois covering $V$, this says that $f_*$ sends the class of $V$ to the class of
$(V \times M')/M$.

The map $p \mapsto [p, 0]$ from $P$ to $P \times^M M'$ is equivariant along $f$, and the class of a
torsor is natural for maps of torsors equivariant along a morphism of coefficient sheaves: for an
$M'$-torsor $P'$ and a morphism of sheaves of sets $\varphi \colon P \to P'$ with
$\varphi(p \cdot m) = \varphi(p) \cdot f(m)$, one has $f_*[P] = [P']$, which is the special case
proved in [The class of a torsor](class-of-a-torsor.md), item 3, and gives the formula with
$P' = P \times^M M'$.

## Depends on

- [The contracted product of a torsor along a homomorphism](contracted-product-of-a-torsor.md), for
  $P \times^M M'$
- [The class of a torsor](class-of-a-torsor.md), for torsor classes and their naturality

## Sources

- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics
  224, Springer, 1971; read in the annotated edition of the Société Mathématique de France
  (Documents Mathématiques 3, 2003), arXiv:math/0206203v2: Exposé XI, §4, p. 228 (the associated
  principal bundle is functorial in $G \to H$; Définition 4.4 and the functor $H^1(S, G)$ in the
  affine commutative group $G$, given by associated bundles).
- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 21.4.3 (Tag 03AJ), the first paragraph of its proof.
