# Base change of the trace and Rosati adjoint

Let $X$ be an abelian variety over a field $K$ of characteristic zero, with a polarization
$\lambda\colon X\to\widehat X$ over $K$. Fix an algebraic closure $\bar K$ and put
$Y=X_{\bar K}$. Write $\mu=\lambda_{\bar K}\colon Y\to\widehat Y$ under the canonical
identification $(\widehat X)_{\bar K}\simeq\widehat Y$.

Base change of group endomorphisms induces an injective $\mathbb Q$-algebra homomorphism

$$\iota\colon \operatorname{End}_K(X)\otimes_{\mathbb Z}\mathbb Q
\longrightarrow \operatorname{End}_{\bar K}(Y)\otimes_{\mathbb Z}\mathbb Q.$$

It sends $v\otimes a$ to $v_{\bar K}\otimes a$ for $v\in\operatorname{End}_K(X)$ and
$a\in\mathbb Q$. For every $u\in\operatorname{End}_K(X)\otimes_{\mathbb Z}\mathbb Q$, the
[traces](rosati-form-on-a-product/endomorphism-trace.md) and the
[Rosati adjoints](rosati-form-on-a-product/generalized-rosati-involution.md) for $\lambda$ and
$\mu$ satisfy

$$\operatorname{Tr}_Y(\iota(u))=\operatorname{Tr}_X(u),\qquad
\iota(u^{\dagger_\lambda})=\iota(u)^{\dagger_\mu}.$$

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [Homomorphisms of abelian schemes and commutativity](../homomorphisms-of-abelian-schemes.md)
- [Base change of an abelian variety along a field extension](../stable-faltings-height/field-base-change.md)
- [Dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md)
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [Characteristic polynomial and trace of an abelian variety endomorphism](rosati-form-on-a-product/endomorphism-trace.md)
- [Generalized Rosati involution](rosati-form-on-a-product/generalized-rosati-involution.md)

## Proof depends on

- [Homomorphisms of abelian varieties are determined by their action on Tate modules](../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md)
- [The degree polynomial gives the characteristic polynomial on the Tate module](rosati-form-on-a-product/characteristic-polynomial-on-the-tate-module.md)
- [Dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for formation of the dual over a field extension and dual homomorphisms
- [Generalized Rosati involution](rosati-form-on-a-product/generalized-rosati-involution.md)

## Sources

- J. S. Milne, *Abelian Varieties*, Chapter V of *Arithmetic Geometry* (Springer, 1986),
  revision of 2 January 2022, <https://www.jmilne.org/math/xnotes/AVs.pdf>: Remark 9.4(b), p. 16
  (points of the dual over an extension field); opening of §11, p. 17 (dual map by pullback);
  Lemma 12.2, p. 20 (faithfulness on Tate modules); Proposition 12.9 and its proof, pp. 23–24
  (trace on the rational Tate module); opening of §17, p. 35 (adjoint), and the paragraph
  before Lemma 17.4, p. 36 (reduction to an algebraically closed field in Theorem 17.3).
- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://lmbp.uca.fr/~gaudron/art13.pdf>: §2, p. 2064 (field of definition of a polarization
  and Définition 2.4 of the adjoint); §3, p. 2070, the paragraph before Lemme 3.3 (inclusion
  of homomorphism groups under field extension).
