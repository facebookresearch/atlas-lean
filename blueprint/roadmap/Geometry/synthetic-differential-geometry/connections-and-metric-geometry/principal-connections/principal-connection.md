# Principal connections and connection forms

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

For a principal bundle $P\to M$, a **principal connection** is a connection
$A(x,y):x\to y$ in its gauge groupoid $PP^{-1}\rightrightarrows M$.
Equivalently it is a bundle connection with inverse transports preserving the
right $G$-action. Use Kock's left-to-right groupoid composition and define the
backward action $A(x,y)v\in P_x$ for $v\in P_y$.
When $P$ is a manifold its associated $G$-valued connection 1-form is

$$
\omega(u,v)=u^{-1}A(\pi u,\pi v)v,\qquad
u\omega(u,v)=A(\pi u,\pi v)v.
$$

It is normalized by $\omega(u,u)=1$ and
$\omega(v,u)=\omega(u,v)^{-1}$. For neighbour points in the same fibre it
is the unique group element carrying $u$ to $v$.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Principal bundles](principal-bundle.md) — `af_2ae5a34b4c3e5ae456fc1bd4`

## Proof depends on

None.

## Expansion

Link these prerequisite articles at their reserved ids when their provider pages are present:

- Connections in a groupoid — `af_c77893550e3c294dac6424cd` (statement prerequisite).

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.7, Proposition 5.7.1, (5.7.3)–(5.7.6). [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
