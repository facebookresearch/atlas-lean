# Flatness and curvature of an affine connection

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Put $P_{yx}(z)=\lambda(x,y,z)$ for $z\in M(x)$.
The transport $P_{yx}:M(x)\to M(y)$ has inverse $P_{xy}$.
For a mutual-neighbour triple $(x,y,z)$ define the curvature automorphism

$$
C(x,y,z)=P_{xz}\circ P_{zy}\circ P_{yx}:M(x)\longrightarrow M(x).
$$

The connection is **flat** precisely when these automorphisms are identities,
equivalently $P_{zx}=P_{zy}\circ P_{yx}$ on every infinitesimal 2-simplex.
This condition is distinct from vanishing torsion.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Affine connections](affine-connection.md) — `af_226e5c565de3ff0e330fd0d9`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.3, Proposition 2.3.3, (2.3.14)–(2.3.15); §5.2, Definition 5.2.8.
  [Author draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009
  author draft; numbering to verify against print.
