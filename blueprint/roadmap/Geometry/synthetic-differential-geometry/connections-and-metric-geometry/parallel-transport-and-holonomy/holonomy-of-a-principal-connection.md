# Holonomy of principal connections

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Let $P\to M$ be a principal bundle with $P,M$ manifolds, structural Lie
group $G$, principal connection $A$ and connection form $\omega$. Assume
$P$ is internally inhabited, and let $H\hookrightarrow G$ be a Lie subgroup,
with $M_H(1)=H\cap M_G(1)$ at the identity.

Use the connectedness and integration setting of Kock §§2.6 and 9.6.
Assume $G$ is path connected (using finite strings of paths $R\to G$),
the chosen openness makes path-connected spaces topologically connected,
the Frobenius postulate holds for the regular distribution $\sim_H$, and
the open-image principle holds for submersions (surjections of first monads).
The horizontal
relation is $u\approx v$ when $u\sim v$ and $\omega(u,v)=1$.
Assume it is **totally anholonomic**: any two points of $P$ belong to a
connected integral subobject for $\approx$.

If all values of

$$
d_\cdot\omega(u,v,w)=\omega(u,v)\omega(v,w)\omega(w,u)
$$

on infinitesimal 2-simplices belong to $H$, then $H=G$.

The argument uses involutivity of $\sim_H$ and Frobenius to make $P$ its
only leaf. It then puts the first monad of $1\in G$ in $H$. The open-image
principle and connectedness give $H=G$.

When path integration is supplied, for a loop $\gamma$ at $x$ and a frame
$u\in P_x$, the corresponding group element is
$u^{-1}\operatorname{hol}_A(\gamma)u\in G$. This explains the holonomy
terminology. The theorem is the restricted totally-anholonomic version
in the source, not the full Ambrose–Singer theorem or general global path
independence of flat connections.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Principal connections and connection forms](../principal-connections/principal-connection.md) — `af_d7ee030f6aa9bcc21f2ce6a0`
- [Geometric distributions](../distributions-and-the-frobenius-theorem/geometric-distribution.md) — `af_7a5b97a436a9391099242c25`
- [Holonomy along a path](holonomy-of-a-connection.md) — `af_1b1ee2d1cff37d5e0f750122`

## Proof depends on

- [Reduction of structure group by a connection](../principal-connections/reduction-of-structure-group.md) — `af_5b8dd4319149f32b375bae76`
- [The Frobenius theorem](../distributions-and-the-frobenius-theorem/frobenius-theorem.md) — `af_adbaa2fec1a748b2c43d34ed`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.7, Proposition 5.7.6; §5.8, Theorem 5.8.11; §9.6, Theorem 9.6.5,
  Proposition 9.6.6 and Corollary 9.6.7. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
