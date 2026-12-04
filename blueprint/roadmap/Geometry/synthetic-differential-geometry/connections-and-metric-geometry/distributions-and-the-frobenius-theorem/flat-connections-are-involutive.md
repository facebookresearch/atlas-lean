# Flat connections give involutive horizontal distributions

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Let $E,M$ be manifolds and let $P$ be a bundle connection whose transports
have reverse transports as inverses. Suppose its horizontal graph defines a
pre-distribution on $E$, transverse to the fibres:

$$
e\approx e'\quad\Longleftrightarrow\quad
\pi(e)\sim\pi(e')\ \land\ e'=P_{\pi(e'),\pi(e)}e.
$$

Flatness implies involutivity of this pre-distribution. Conversely,
involutivity implies flatness provided that for every base 2-simplex $(x,y,z)$
and $e\in E_x$, the iterated transport $P_{zy}P_{yx}e$ is a neighbour of $e$.
The weak neighbour condition and the inverse-transport condition cannot be
silently dropped for arbitrary bundle connections.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Geometric distributions](geometric-distribution.md) — `af_7a5b97a436a9391099242c25`
- [Bundle connections](../bundle-connections-and-curvature/bundle-connection.md) — `af_de29a0e5116d69ca74ccd2ce`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.5, (2.5.2), (2.5.4); §2.6, Propositions 2.6.14–2.6.15. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
