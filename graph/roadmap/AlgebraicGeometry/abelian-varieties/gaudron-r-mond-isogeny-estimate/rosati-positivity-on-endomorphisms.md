# Positivity of the Rosati form on endomorphisms

Let $X$ be an abelian variety over a field $K$ of characteristic zero with a polarization
$\lambda\colon X\to\widehat X$ over $K$. For $F=\mathbb Q$ or $\mathbb R$, write
$E_F=\operatorname{End}_K(X)\otimes_{\mathbb Z}F$, using group endomorphisms over $K$. Let
$u^\dagger=\lambda^{-1}\circ\widehat u\circ\lambda$ be the
[Rosati involution](rosati-form-on-a-product/generalized-rosati-involution.md) and let $\operatorname{Tr}_X$ be the
[trace defined by degree](rosati-form-on-a-product/endomorphism-trace.md).

The bilinear form on $E_F$ given by $(u,v)\mapsto\operatorname{Tr}_X(u\circ v^\dagger)$ is
positive definite:

$$\operatorname{Tr}_X(u\circ u^\dagger)>0 \qquad (u\in E_F,\ u\ne 0).$$

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [Dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md)
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [Characteristic polynomial and trace of an abelian variety endomorphism](rosati-form-on-a-product/endomorphism-trace.md)
- [Generalized Rosati involution](rosati-form-on-a-product/generalized-rosati-involution.md)

## Proof depends on

- [Base change of the trace and Rosati adjoint](base-change-of-trace-and-rosati-adjoint.md)
- [Trace identities for endomorphisms of an abelian variety](rosati-form-on-a-product/endomorphism-trace-identities.md)
- [The degree polynomial gives the characteristic polynomial on the Tate module](rosati-form-on-a-product/characteristic-polynomial-on-the-tate-module.md)
- [Identities for the generalized Rosati involution](rosati-form-on-a-product/rosati-identities.md)
- [Homomorphisms of abelian varieties are determined by their action on Tate modules](../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md)
- [The ℓ-adic map on homomorphisms of abelian varieties is injective with torsion-free cokernel](../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/l-adic-homomorphisms-and-tate-modules.md)
- [The ℓ-adic first cohomology of an abelian variety is the dual of its Tate module](../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/l-adic-first-cohomology-and-the-tate-module.md)
- [Dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md)
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [Base change of an abelian variety along a field extension](../stable-faltings-height/field-base-change.md)
- [Line bundles on abelian varieties](../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for the intersection formula in item 2
- [Intersection numbers of divisors are invariant under linear equivalence](../rigidity-line-bundles-and-duality/isogenies-over-a-field/self-intersection-of-a-very-ample-divisor-proof/intersection-numbers-under-linear-equivalence.md)
- [Positivity of the self-intersection of a very ample divisor on an abelian variety](../rigidity-line-bundles-and-duality/isogenies-over-a-field/self-intersection-of-a-very-ample-divisor.md)

## Expansion

Fix an algebraic closure $\bar K$ of $K$. Put $Y=X_{\bar K}$, $g=\dim Y$ and
$\mu=\lambda_{\bar K}$. Write $\dagger_\mu$ for the Rosati involution on
$\operatorname{End}_{\bar K}(Y)\otimes_{\mathbb Z}\mathbb Q$ and $\operatorname{Tr}_Y$ for the
trace on this algebra. Fix a prime $\ell$. The expansion needs the following definitions and results:

- For $m=\ell^n$ with $n\ge 1$, take $m$-torsion points $a\in Y(\bar K)[m]$ and
  $b\in\widehat Y(\bar K)[m]$. Represent $b$ by a divisor $C$ on $Y$ and choose a rational function $h$ with
  $\operatorname{div}(h)=[m]^*C$, where $[m]$ is multiplication by $m$. The finite Weil pairing is
  $\bar e_m(a,b)=h/(h\circ t_a)\in\mu_m(\bar K)$, with $t_a$ translation by $a$ and $\mu_m$ the
  group of roots of unity of order dividing $m$.
- For a line bundle $L$ on $Y$, let $\phi_L\colon Y\to\widehat Y$ send $a$ to the class of
  $t_a^*L\otimes L^{-1}$. The alternating Weil form of $L$ on the Tate module
  $T_\ell Y=\varprojlim_n Y(\bar K)[\ell^n]$ takes values in
  $\mathbb Z_\ell(1)=\varprojlim_n\mu_{\ell^n}(\bar K)$. The transition maps are
  multiplication by $\ell$ on points and $\zeta\mapsto\zeta^\ell$ on roots of unity. For
  $x=(x_n)$ and $y=(y_n)$ in $T_\ell Y$, the form is

    $$e_\ell^L(x,y)=\bigl(\bar e_{\ell^n}(x_n,\phi_L(y_n))\bigr)_{n\ge 1}.$$

- For $u\in\operatorname{End}_{\bar K}(Y)$, the pullback satisfies
  $e_\ell^{u^*L}(x,y)=e_\ell^L(ux,uy)$.
- Put $\mathbb Z_\ell(g)=\mathbb Z_\ell(1)^{\otimes g}$. Normalize the generator $\varepsilon_Y$
  by requiring that it correspond to the étale cycle class of the origin of $Y$ under the
  isomorphism given by duality in degree one and cup product:

    $$\operatorname{Hom}_{\mathbb Z_\ell}\bigl(\bigwedge^{2g}T_\ell Y,\mathbb Z_\ell(g)\bigr)
    \simeq H^{2g}(Y_{\mathrm{et}},\mathbb Z_\ell(g)).$$

- For divisors $D_1,\ldots,D_g$ on $Y$ with intersection number $(D_1\cdots D_g)$, write
  $e_i=e_\ell^{\mathcal O_Y(D_i)}$. With both empty products taken to be $1$ when $g=0$,

    $$e_1\wedge\cdots\wedge e_g=(-1)^g(D_1\cdots D_g)\,\varepsilon_Y.$$

- Suppose $g>0$. Let $D$ be an ample divisor on $Y$ with $\phi_{\mathcal O_Y(D)}=\mu$. For
  every nonzero $u\in\operatorname{End}_{\bar K}(Y)$, with $u^*D$ denoting pullback of the
  divisor class, the intersection numbers on $Y$ satisfy

    $$(D^{g-1}\cdot u^*D)>0,\qquad
    \operatorname{Tr}_Y(u\circ u^{\dagger_\mu})=\frac{2g}{(D^g)}(D^{g-1}\cdot u^*D).$$

- The real scalar extension of the rational Rosati form on $E_{\mathbb Q}$ is positive definite.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.0, 16 March 2008,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Theorem 14.3, p. 62 (rational form).
- J. S. Milne, *Abelian Varieties*, Chapter V of *Arithmetic Geometry* (Springer, 1986),
  revision of 2 January 2022, <https://www.jmilne.org/math/xnotes/AVs.pdf>: Remark 8.4 and the
  opening of §9, p. 14 (Tate module and $\phi_L$); Theorem 15.1 and Remark 15.4, pp. 27–28
  (cup products and exterior powers); §16, pp. 29–30, the definitions on either side of
  Lemma 16.1 and Lemma 16.2(d)–(e) (pairing, argument order and pullback);
  Theorem 17.3, pp. 35–36 (positivity and trace formula), and Lemma 17.4 and its proof, p. 36
  (intersection number and normalization by the class of a point).
- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://lmbp.uca.fr/~gaudron/art13.pdf>: §2, p. 2065, the real pairing before Proposition 2.5
  and positivity for the product and for the homomorphism space (including equal factors) after
  its proof. For positivity on endomorphisms they cite D. Mumford, *Abelian Varieties*,
  Oxford University Press, 1974, p. 192 (not read; unverified).
