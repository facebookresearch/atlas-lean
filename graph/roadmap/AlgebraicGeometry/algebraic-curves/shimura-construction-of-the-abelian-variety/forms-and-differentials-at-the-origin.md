# Holomorphic $1$-forms and tangent space of a complex abelian variety

Let $B$ be an abelian variety over $\mathbb C$. On the complex Lie group $B(\mathbb C)$ with
identity $0$, write $D_B$ or $D(B)$ for the complex vector space of **all** global holomorphic
$1$-forms, and $Y_B$ or $Y(B)$ for the complex tangent space $T_0B(\mathbb C)$. The evaluation
pairing is the complex bilinear map

$$
(\ ,\ )_B : D_B\times Y_B\longrightarrow\mathbb C,\qquad (u,v)_B=u_0(v).
$$

For a homomorphism $\alpha:B\to B'$ of abelian varieties over $\mathbb C$, use the same letter
for the induced holomorphic map of complex points. Write $d\alpha:Y_B\to Y_{B'}$ for its
differential at $0$ and $\delta\alpha:D_{B'}\to D_B$ for pullback. Thus for $u\in D_{B'}$,
$x\in B(\mathbb C)$ and $w\in T_xB(\mathbb C)$,

$$
(\delta\alpha\,u)_x(w)=u_{\alpha(x)}\bigl((d\alpha)_x(w)\bigr),
$$

where $(d\alpha)_x$ denotes the differential at $x$.

## Depends on

- [Abelian scheme](../../abelian-varieties/abelian-schemes/abelian-scheme.md), over $\operatorname{Spec}\mathbb C$
- [Homomorphisms of abelian schemes and commutativity](../../abelian-varieties/homomorphisms-of-abelian-schemes.md)
- [Analytic realization of a smooth proper scheme](../../hodge-theory/complex-analytic-spaces-and-gaga/coherent-hypercohomology-gaga/smooth-proper-analytic-realization.md)
- [Analytic map induced by a scheme morphism](../../hodge-theory/complex-analytic-spaces-and-gaga/general-analytic-geometry/morphism.md)
- [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [Tangent space at the identity](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-algebra-of-a-lie-group/tangent-space-at-the-identity.md)
- [Holomorphic forms](../../hodge-theory/holomorphic-de-rham/holomorphic-forms.md), in degree $1$ on the whole manifold
- [Differential at a point](../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)

## Proof depends on

This definition has no proof prerequisites.

## Sources

- A. Huber and G. Wüstholz, *Transcendence and Linear Relations of 1-Periods*, Cambridge Tracts
  in Mathematics 227, Cambridge University Press, 2022, §§5.1 and 8.1.1 (the differential and
  pullback on invariant forms, and the complex Lie group attached to a semi-abelian variety).
- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), doi:10.2969/jmsj/02530523.
- J. S. Milne, *Abelian Varieties*, version 2.00, 2008.
