# Holonomy along a path

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Let $\Phi\rightrightarrows M$ be an internal groupoid with a connection
$A(x,y):x\to y$ for $x\sim y$. Compose arrows from left to right.
The pair $(\Phi,A)$ **admits path integration** if for every path
$\gamma:R\to M$ there is a unique functor
$I_\gamma:R\times R\to\Phi$ from the codiscrete groupoid, over $\gamma$,
which extends the infinitesimal connection. Explicitly,

$$
I_\gamma(s,t):\gamma(s)\to\gamma(t),\qquad
I_\gamma(s,s)=\mathrm{id}_{\gamma(s)},\qquad
I_\gamma(s,t)I_\gamma(t,u)=I_\gamma(s,u),
$$

and $I_\gamma(s,t)=A(\gamma(s),\gamma(t))$ whenever $s\sim t$ in $R$.

Its **holonomy** is $\operatorname{hol}_A(\gamma)=I_\gamma(0,1)$.
It has the path's source and target, takes constant paths to identities,
takes reversed paths $t\mapsto\gamma(1-t)$ to inverse arrows, and satisfies

$$
\operatorname{hol}_A(\gamma\circ[a,c])=
\operatorname{hol}_A(\gamma\circ[a,b])\operatorname{hol}_A(\gamma\circ[b,c]),
$$

where $[a,b](t)=(1-t)a+tb$. These laws define a path connection.
Existence and uniqueness of these groupoid-valued path integrals are
explicit hypotheses. Scalar integration is related background, not an
asserted sufficient hypothesis for arbitrary groupoid path integration.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

None.

## Proof depends on

None.

## Related background

- [The integration axiom](../../synthetic-calculus-and-integration/the-integration-axiom/integration-axiom.md) — `af_327171dfa2f5f24fa34e8fa3`

## Expansion

Link these prerequisite articles at their reserved ids when their provider pages are present:

- Connections in a groupoid — `af_c77893550e3c294dac6424cd` (statement prerequisite).

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.8, path integration on draft p.197, Definitions 5.8.4–5.8.5 and
  Proposition 5.8.6. [Author draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked
  in the August 2009 author draft; numbering to verify against print.
