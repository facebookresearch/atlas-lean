# Polynomiality of the degree on the endomorphisms of an abelian variety

Let $X$ be an abelian variety of dimension $g$ over a field $K$ of characteristic zero. Write
$E = \operatorname{End}_K(X)$ for its ring of group endomorphisms over $K$. Set $\deg u$ equal to
the order of the kernel of $u \in E$ if $u$ is an isogeny, and to $0$ otherwise.

On $E \otimes_{\mathbb Z} \mathbb Q$ the rule

$$\deg u = \frac{\deg(nu)}{n^{2g}} \qquad (n \in \mathbb Z_{>0},\; nu \in E)$$

is independent of $n$ and defines a homogeneous polynomial function of degree $2g$. The degree
also extends to a homogeneous polynomial function of degree $2g$ on
$E \otimes_{\mathbb Z} \mathbb R$. In each case this means that in coordinates on any
finite-dimensional subspace the function is given by a polynomial over the scalar field with
all its terms of total degree $2g$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md)
- [Isogeny of abelian schemes](../is-isogeny.md)
- [The order of an isogeny kernel equals the degree](../complete-reducibility/isogeny-kernel-order-equals-degree.md)

## Proof depends on

- [Homomorphisms of abelian varieties are determined by their action on Tate modules](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md)
- [Characterizations of isogenies of abelian varieties](../../rigidity-line-bundles-and-duality/isogenies-over-a-field/characterizations-of-isogenies.md)
- [The order of an isogeny kernel equals the degree](../complete-reducibility/isogeny-kernel-order-equals-degree.md)
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md)
- [Identity and composites of isogenies](../complete-reducibility/identity-and-composites-of-isogenies.md)
- [Fibre rank of a composite of finite flat morphisms](../../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/finrank-comp-of-finrank-eq-const.md)
- [Degree of multiplication by n](../../rigidity-line-bundles-and-duality/isogenies-over-a-field/degree-of-multiplication-by-n.md)
- [Abelian varieties are projective](../../rigidity-line-bundles-and-duality/abelian-varieties-are-projective.md)
- [Theorem of the cube, theorem of the square and the seesaw principle](../../rigidity-line-bundles-and-duality/theorem-of-the-cube.md)
- [Intersection numbers and Riemann–Roch for nef line bundles](../../../birational-geometry/positivity-of-line-bundles/intersection-numbers-of-nef-line-bundles.md)
- [Intersection numbers of divisors are invariant under linear equivalence](../../rigidity-line-bundles-and-duality/isogenies-over-a-field/self-intersection-of-a-very-ample-divisor-proof/intersection-numbers-under-linear-equivalence.md)
- [Positivity of the self-intersection of a very ample divisor on an abelian variety](../../rigidity-line-bundles-and-duality/isogenies-over-a-field/self-intersection-of-a-very-ample-divisor.md)

## Expansion

- For $u,v\in E$ and a very ample line bundle $L$ on $X$, let $D_n$ be the class of
  $(nu+v)^*L$ in the additively written group $\operatorname{Pic}(X)$. For every $n\in\mathbb Z$,
  $D_{n+2}-2D_{n+1}+D_n$ is the class of $(2u)^*L$ minus twice the class of $u^*L$.
- For each $u,v\in E$, there is a polynomial $P\in\mathbb Q[T]$ of degree at most $2g$ with
  $P(n)=\deg(nu+v)$ for all $n\in\mathbb Z$.
- Let $V$ be a finite-dimensional rational vector space. If $f\colon V\to\mathbb Q$ restricts
  on every line $t\mapsto tv+w$, with $v,w\in V$, to a polynomial in $t\in\mathbb Q$ of degree
  at most $2g$, then $f$ is a polynomial in the coordinates of any basis of $V$.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.0, 16 March 2008,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, pp. 46–48, the convention before
  Theorem 10.9, Remark 10.11, Lemma 10.12 (here with a uniform bound on the degrees on lines)
  and Proposition 10.13 with its proof.
- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://lmbp.uca.fr/~gaudron/art13.pdf>: §2, pp. 2062–2063, the degree over the reals.
