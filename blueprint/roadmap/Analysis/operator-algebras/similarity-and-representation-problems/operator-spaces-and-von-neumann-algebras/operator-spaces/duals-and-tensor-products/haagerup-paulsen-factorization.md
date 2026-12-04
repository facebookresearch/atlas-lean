# Factorization of completely bounded maps into B(H)

Let $E\subseteq B(H_1)$ be an operator space and let $u:E\to B(H_2)$ be completely
bounded. There are a complex Hilbert space $L$, a star representation $\pi:B(H_1)\to
B(L)$ and bounded operators $V,W:H_2\to L$ such that $u(x)=V^*\pi(x)W$ and
$\|V\|\|W\|\le\|u\|_{\mathrm{cb}}$. In particular the infimum of these factorization
costs equals the completely bounded norm.

## Proof sketch

Normalize u and extend its UCP Paulsen corner map to M2(A+) by Arveson. Stinespring
dilates that CP map. Matrix units identify the representation space with K⊕K and the
representation with the two-by-two amplification of a star representation rho of A+. The
fixed diagonal projections force the Stinespring operator to split into the two corner
maps V,W. Hence u(a)=V*rho(a)W. Rescaling both corners by sqrt(||u||cb) gives the stated
factorization cost, and restriction of rho gives the possibly nonunital coefficient
representation. For u=0 choose zero corner maps.

## Depends on

- [Completely bounded linear maps](../matrix-norms-and-complete-boundedness/completely-bounded-map.md)
- [C*-algebra, not necessarily with an identity element](../../../../cstar-algebra-structure/cstar-foundations/cstar-algebra.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../../operator-theory/bounded-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Complete contractivity and Paulsen-system positivity](../matrix-norms-and-complete-boundedness/paulsen-positivity-criterion.md)
- [Arveson extension theorem](../../operator-systems/representations-and-extensions/arveson-extension.md)
- [Stinespring dilation theorem](../../../../stinespring-dilation.md)
- [Coefficient inclusion into a unitization](../../../../operator-k-theory/unitization-coefficient-inclusion.md)

## Sources

- Gilles Pisier, Grothendieck’s Theorem, past and present, Bulletin of the AMS 49 (2012), 237–323, DOI 10.1090/S0273-0979-2011-01348-9; arXiv:1101.4195 1101.4195v3 fixed author version — [checked edition](https://arxiv.org/pdf/1101.4195v3), Theorem 13.3, author p. 42.
