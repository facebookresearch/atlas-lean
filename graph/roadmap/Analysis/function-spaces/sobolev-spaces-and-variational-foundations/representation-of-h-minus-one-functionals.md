# Characterization of functionals in H^{-1}(U)

Every continuous linear functional on $H^1_0(U)$ can be written in divergence form $f^0 - \sum_{i=1}^n \partial_i f^i$ with square-integrable components, and its $H^{-1}$ norm is the minimal $L^2$ norm among such representations.

Let $U \subseteq \mathbb{R}^n$ be an open set. A linear functional $f$ lies in $H^{-1}(U)$ if and only if there exist functions $f^0, f^1, \dots, f^n \in L^2(U)$ such that for every $v \in H^1_0(U)$,

$$
\langle f, v \rangle = \int_U f^0 v\,dx + \sum_{i=1}^n \int_U f^i \partial_i v\,dx.
$$

Moreover, with $\|v\|_{H^1(U)} = \bigl(\int_U |v|^2 + |Dv|^2\,dx\bigr)^{1/2}$ in the definition of $\|f\|_{H^{-1}(U)}$, the dual norm satisfies

$$
\|f\|_{H^{-1}(U)} = \inf \Bigl\{ \Bigl( \sum_{i=0}^n \|f^i\|_{L^2(U)}^2 \Bigr)^{1/2} : f = f^0 - \sum_{i=1}^n \partial_i f^i \text{ in } H^{-1}(U) \Bigr\},
$$

and the infimum is attained by taking $f^0 = u$ and $f^i = \partial_i u$, where $u \in H^1_0(U)$ is the Riesz representative of $f$ with respect to the $H^1(U)$ inner product.

## Depends on

- [Dual Sobolev space H^{-1}(U)](dual-sobolev-space-h-minus-one.md)
- [Sobolev space $H^1_0(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Weak partial derivative on an open set](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)

## Proof depends on

- [Dual Sobolev space H^{-1}(U)](dual-sobolev-space-h-minus-one.md)
- [Completeness of Sobolev spaces on open domains](completeness-of-sobolev-spaces-on-domains.md)
- [Riesz representation theorem for Hilbert spaces](../../hilbert-spaces/riesz-representation-hilbert.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.9.1, Theorem 1 (Characterization of $H^{-1}$), pp. 299–300.
