# The connective-cover genuine form parameters

Let $(M,\sigma)$ be invertible over $R$, let $X$ be a perfect $HR$-module, and let $m\in\mathbb Z$. Give $(HM)^{tC_2}$ its $HR$-action via the relative Tate diagonal $HR\to(HR\otimes_{H\mathbb Z}HR)^{tC_2}$ for the transposition on the tensor factors, induced from the Tate diagonal over the sphere by change of base. The action is induced by the equivariant $(HR\otimes_{H\mathbb Z}HR)$-action on $HM$, with involution $H\sigma$. Since $HR$ is connective, the $m$-connective cover has a canonical $HR$-module structure. Set $Q_M^s(X)=B_M(X,X)^{hC_2}$ and define
$$Q_M^{\ge m}(X)=Q_M^s(X)\times_{\operatorname{hom}_{HR}(X,(HM)^{tC_2})}\operatorname{hom}_{HR}(X,\tau_{\ge m}(HM)^{tC_2}).$$
The first leg is the fixed-point-to-Tate map followed by the equivalence of CDH I, Lemma 3.2.5, and the second is induced by the connective cover. Its bilinear part is $B_M$, so it is Poincaré. The norm from $Q_M^q(X)=B_M(X,X)_{hC_2}$ to $Q_M^s(X)$ factors naturally through this pullback.

## Construction

Apply the homotopy-fixed-to-Tate map to the symmetric diagonal and use Lemma 3.2.5 at the relative Tate action. Tate gluing computes the bilinear part and the factorization of the norm. On $\pi_0(HM)^{tC_2}$, the action on a class represented by a fixed $m$ is $r[m]=[(r\otimes r)m]$.

## Depends on

- [Invertible ring modules with involution](invertible-ring-module-with-involution.md)
- [Classification of quadratic functors by Tate gluing](../quadratic-structures/quadratic-functor-tate-gluing-classification.md)
- [Symmetric structure from a symmetric bilinear functor](../quadratic-structures/symmetric-structure-from-bilinear-fixed-points.md)
- [The Tate spectrum of a finite group action](../../../../Topology/algebraic-topology/stable-homotopy-theory/stable-structure/stable-limits-and-exactness/tate-spectrum.md)

## Expansion

1. Identify the represented Tate diagonal by CDH I, Lemma 3.2.5, with the action from the relative Tate diagonal on coefficients. Form the pullback for each integer connective cover and compute its cross effect and linear term.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2 — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Lemma 3.2.5, Construction 3.2.6 and Example 3.2.8, pp. 52–53; Examples 4.2.12–13 and Warning 4.2.15, p. 70.
