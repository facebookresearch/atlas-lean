# An open homomorphism of $p$-adic curve groups is geometric at the generic point

Let $K$ be a finite extension of $\mathbb{Q}_p$ with ring of integers $\mathcal{O}_K$ and absolute Galois group $G_K$. Let
$X$ be a [hyperbolic curve](../hyperbolic-curves-and-isomorphism-conjecture.md) over $K$, with smooth compactification
$\overline{X}$ and boundary $D = \overline{X} \setminus X$, let $Y$ be a proper hyperbolic curve over $K$, and let
$\varphi \colon \Pi_X \to \Pi_Y^{(p)}$ be a continuous homomorphism over $G_K$ with open image.

Let $\mathfrak{X}$ be a normal scheme, proper and flat over $\mathcal{O}_K$, with generic fibre $\overline{X}$. Let $L$ be the
completion of the function field $K(X)$ for the discrete valuation given by the generic point of an irreducible component of
the special fibre of $\mathfrak{X}$. Choose an algebraic closure of $L$ and in it that of $K(X)$, and let
$G_L \to G_{K(X)} \to \Pi_X$ be the resulting homomorphisms. Let $\widehat{\Omega}_L = \Omega^1_{K(X)/K} \otimes_{K(X)} L$; the
derivation $K(X) \to \Omega^1_{K(X)/K}$ extends by continuity to $L \to \widehat{\Omega}_L$, so a $K$-morphism
$y \colon \operatorname{Spec} L \to Y$ pulls back differentials on $Y$ to elements of $\widehat{\Omega}_L$.

**Theorem (Mochizuki).** After $K$ is replaced by a suitable finite extension, $X$ and $Y$ by their base changes and $\varphi$ by its
restriction, there are a scheme $\mathfrak{X}$ and an irreducible component of its special fibre as above for which the field $L$ has the following
property. There is a $K$-morphism $y \colon \operatorname{Spec} L \to Y$ whose image is the generic point of $Y$, such that:

1. the composite $G_L \to \Pi_X \xrightarrow{\varphi} \Pi_Y^{(p)}$ is, up to conjugation by an element of $\Delta_Y^{(p)}$, the
   homomorphism induced by $y$;
2. there is a $K$-linear map $\varphi^* \colon H^0(Y, \Omega^1_{Y/K}) \to H^0(\overline{X}, \Omega^1_{\overline{X}/K}(D))$ into the
   differentials on $\overline{X}$ with at most simple poles along $D$ such that, for every $\omega$, the pullback
   $y^* \omega \in \widehat{\Omega}_L$ is the image of $\varphi^* \omega$. For proper $X$ it is the map
   [induced by $\varphi$ on differentials](differentials-as-equivariant-homomorphisms.md).

When $\varphi$ is induced by a dominant morphism $f$, the composite of $f$ with $\operatorname{Spec} L \to X$ is such a $y$. The
theorem gives $y$ before any such $f$ is known, and is the main step of
[Mochizuki's theorem over a finite extension of $\mathbb{Q}_p$](mochizuki-theorem-over-p-adic-local-fields.md).

## Expansion

A good expansion starts by checking the statement against the source at the locators below. The source works with a stable model
and its blow-ups, and it asks that a certain map, built from $\varphi$ and with values in differentials, does not vanish at the generic point of the special fibre that is
used. The statement above says only that a suitable point exists; the expansion should state the source's model and condition. It then states and links:

- the criterion for a continuous section $G_L \to \Pi_{Y_L}^{(p)}$ to come from a point of $Y(L)$, through points of the coverings of
  $Y_L$ that correspond to the open subgroups containing the image of the section, and a compactness argument over these coverings;
- the existence, on each of these coverings, of a line bundle whose degree is prime to $p$, and hence of a point over an
  extension of $L$ whose degree is prime to $p$; the Chern class of such a bundle is built from $\varphi$, and $p$-adic Hodge theory
  over $L$ shows that it is algebraic;
- the map $\varphi^*$ when $X$ is not proper, through the homomorphisms $\Delta_X^{(p)} \to C(1)$ that respect the action of $G_K$ and their identification with differentials that have
  at most simple poles along $D$, natural in $X$; this comparison with logarithmic poles needs a page of its own with its source, as the page on differentials treats proper curves only;
- the first Galois cohomology of $C_L(1)$, for $C_L$ the completion of the algebraic closure of $L$, and its natural
  identification with $\widehat{\Omega}_L$, for a complete discretely valued field whose residue field need not be
  perfect, on a page of its own with its source; 2 is deduced from 1 through it.

## Depends on

- [Hyperbolic curves and Grothendieck's anabelian Hom/Isom conjecture](../hyperbolic-curves-and-isomorphism-conjecture.md), for hyperbolic curves
- [The open outer homomorphism of a dominant morphism to a hyperbolic curve](outer-homomorphism-of-a-dominant-morphism.md), for homomorphisms over $G_K$ up to conjugation
- [Differentials on a $p$-adic curve as Galois-equivariant homomorphisms to $C(1)$](differentials-as-equivariant-homomorphisms.md), for $\varphi^*$ when $X$ is proper

## Proof depends on

- [Differentials on a $p$-adic curve as Galois-equivariant homomorphisms to $C(1)$](differentials-as-equivariant-homomorphisms.md)
- [Étale fundamental group of a curve over an algebraically closed field of characteristic zero](fundamental-group-of-a-curve-in-characteristic-zero.md)
- [Tate–Sen theorem on the Galois cohomology of C(i)](../../../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/tate-sen-theorem.md)

## Sources

- Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138
  (1999), 319–423 ([doi:10.1007/s002220050381](https://doi.org/10.1007/s002220050381)), Section 12, the statement (∗) on $L$-valued points and Proposition 12.1, with the proof in
  Section 13 (not read; unverified).
