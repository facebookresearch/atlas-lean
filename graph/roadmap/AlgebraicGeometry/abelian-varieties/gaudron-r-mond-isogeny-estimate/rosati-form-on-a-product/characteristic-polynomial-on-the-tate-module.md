# The degree polynomial gives the characteristic polynomial on the Tate module

Let $X$ be an abelian variety of dimension $g$ over a field $K$ of characteristic zero and $\ell$
a prime. Write $T_\ell X$ for the inverse limit of the groups of geometric $\ell^n$-torsion points
under multiplication by $\ell$, and $V_\ell X = T_\ell X \otimes_{\mathbb Z_\ell} \mathbb Q_\ell$.
For $u \in \operatorname{End}_K(X) \otimes_{\mathbb Z} \mathbb Q$ let $V_\ell u$ be the induced
operator, extending the action of group endomorphisms on torsion by linearity.

The [characteristic polynomial](endomorphism-trace.md) $P_u(T) = \deg(T\operatorname{id}_X-u)$
is monic of degree $2g$ with rational coefficients. Under $\mathbb Q \hookrightarrow \mathbb Q_\ell$,

$$P_u(T) = \det(T\operatorname{id}_{V_\ell X}-V_\ell u), \qquad
\operatorname{Tr}_X(u) = \operatorname{tr}(V_\ell u), \qquad \deg u = \det(V_\ell u).$$

If $u \in \operatorname{End}_K(X)$, then $P_u \in \mathbb Z[T]$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Homomorphisms of abelian varieties are determined by their action on Tate modules](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md)
- [Polynomiality of the degree on the endomorphisms of an abelian variety](degree-polynomial-on-endomorphisms.md)
- [Characteristic polynomial and trace of an abelian variety endomorphism](endomorphism-trace.md)

## Proof depends on

- [Polynomiality of the degree on the endomorphisms of an abelian variety](degree-polynomial-on-endomorphisms.md)
- [Homomorphisms of abelian varieties are determined by their action on Tate modules](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md)
- [Points of order dividing n over a separably closed field](../../rigidity-line-bundles-and-duality/isogenies-over-a-field/points-of-order-dividing-n-over-a-separably-closed-field.md)
- [Characterizations of isogenies of abelian varieties](../../rigidity-line-bundles-and-duality/isogenies-over-a-field/characterizations-of-isogenies.md)
- [The order of an isogeny kernel equals the degree](../complete-reducibility/isogeny-kernel-order-equals-degree.md)
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md)
- [Identity and composites of isogenies](../complete-reducibility/identity-and-composites-of-isogenies.md)
- [Fibre rank of a composite of finite flat morphisms](../../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/finrank-comp-of-finrank-eq-const.md)

## Expansion

- For every $v\in\operatorname{End}_K(X)$, including non-isogenies,
  $|\deg v|_\ell=|\det(V_\ell v)|_\ell$, with $|\ell|_\ell=\ell^{-1}$.
- For $v\in\operatorname{End}_K(X)$, let $a_1,\ldots,a_{2g}$ be the roots of $P_v$ in
  $\overline{\mathbb Q}_\ell$, counted with multiplicity. For each $F\in\mathbb Z[T]$,
  $|\deg(F(v))|_\ell=|\prod_{i=1}^{2g}F(a_i)|_\ell$.
- Let $P,Q\in\mathbb Q_\ell[T]$ be monic of the same degree $d$, with roots $a_i,b_i$ respectively
  in $\overline{\mathbb Q}_\ell$, counted with multiplicity. If
  $|\prod_{i=1}^d F(a_i)|_\ell=|\prod_{i=1}^d F(b_i)|_\ell$ for every $F\in\mathbb Z[T]$,
  then $P=Q$.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.0, 16 March 2008,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Theorem 10.9, p. 46, Remark 10.11,
  p. 47, Proposition 10.20, p. 50, Lemmas 10.21 and 10.22, p. 51, and the absolute value
  equalities in the proof of Proposition 10.20, p. 52.
