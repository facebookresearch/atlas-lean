# Modules satisfying the vector form of the Kock–Lawvere axiom

Let $\mathcal E$ be cartesian closed with finite limits, let $R$ be a commutative ring object,
and let $D\hookrightarrow R$ be its first-order infinitesimal object. Let $V$ be an internal
$R$-module: a commutative additive group object with a morphism $R\times V\to V$ satisfying

$$
(r+s)v=rv+sv,\qquad r(v+w)=rv+rw,\qquad (rs)v=r(sv),\qquad 1v=v.
$$

These identities, and the additive group laws including zero and inverses, are equations of
morphisms, or equivalently hold for generalized elements at every parameter object.

The **vector form of Axiom 1 for $V$** is the requirement that the particular canonical morphism

$$
\alpha_V:V\times V\longrightarrow V^D,
\qquad \alpha_V(a,b)(d)=a+d\,b
$$

be an isomorphism. Equivalently, for every parameter object $T$ and morphism $F:T\times D\to V$,
there are unique $a,b:T\to V$ with $F(t,d)=a(t)+d\,b(t)$; necessarily $a(t)=F(t,0_D)$.
The coefficient $b$ is the **principal part**, given by
$\gamma_V=\operatorname{pr}_2\circ\alpha_V^{-1}:V^D\to V$.

For $V=R$ this is the ordinary Kock–Lawvere axiom. The condition on $V$ can be formulated
without assuming that $R$ itself satisfies that axiom. No finite-dimensionality or infinitesimal
linearity assumption on $V$ is part of this definition.

## Depends on

- [First-order infinitesimals](../the-kock-lawvere-axiom/first-order-infinitesimals.md)
- [The Kock–Lawvere axiom](../the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories-and-internal-homs/monoidal-closed-category.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.5, Exercises 5.3–5.4; §I.7, the vector-form condition before
  Proposition 7.3 and principal-part formation (7.4); §I.10, the standing condition on $V$ and (10.1).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
