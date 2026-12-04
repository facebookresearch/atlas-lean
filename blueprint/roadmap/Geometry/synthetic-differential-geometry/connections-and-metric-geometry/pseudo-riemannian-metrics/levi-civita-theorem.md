# The Levi-Civita theorem

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Every pseudo-Riemannian metric $g$ on $M$ has a unique symmetric affine
connection $\lambda$ compatible with it. Compatibility means that for
$x\sim y$ and $z_1,z_2\sim x$,

$$
g(z_1,z_2)=g(\lambda(x,y,z_1),\lambda(x,y,z_2)).
$$

Nondegeneracy is the isomorphism to the dual, not merely a weak kernel
condition. Positive definiteness, formal reality and flatness are not imposed.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Pseudo-Riemannian metrics](pseudo-riemannian-metric.md) — `af_45b60d2e47e3674774acddc6`
- [Torsion-free connections are symmetric](../affine-connections/torsion-free-connection.md) — `af_bfe2d6cc4dbc45d6e755942c`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.1, the compatibility definition and Theorem 8.1.4. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
- A. Kock, “Geometric construction of the Levi-Civita parallelism”, *Theory and Applications of
  Categories* 4(9) (1998), 195–207, §§3–4, Theorem 4.2. [Published
  text](http://www.maths.tcd.ie/EMIS/journals/TAC/volumes/1998/n9/n9.pdf).
