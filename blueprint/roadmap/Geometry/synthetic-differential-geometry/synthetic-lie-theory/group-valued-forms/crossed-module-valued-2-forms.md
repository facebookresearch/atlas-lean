# Crossed modules and non-abelian 2-forms

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $M$ be a manifold. Fix an internal crossed module $\partial:H\to G$ with
right action satisfying
$$
\partial(h\triangleleft g)=g^{-1}\partial(h)g,\qquad
k\triangleleft\partial(h)=h^{-1}kh.
$$
A **crossed-module-valued 2-form** is a pair $(B,\omega)$ consisting of a
normalized $H$-valued simplicial 2-form and a $G$-valued 1-form with
$$
\partial B(x,y,z)=\omega(x,y)\omega(y,z)\omega(z,x).
$$
It is closed if on every infinitesimal tetrahedron
$$
(B(y,z,u)\triangleleft\omega(y,x))B(x,y,u)B(x,u,z)B(x,z,y)=1.
$$
For an $H$-valued 1-form $\theta$, put $\omega=\partial\theta$ and
$B(x,y,z)=\theta(x,y)\theta(y,z)\theta(z,x)$. The pair $(B,\omega)$ is a
closed 2-form: the Peiffer identity converts the first factor into
conjugation and the resulting inverse pairs cancel.
The crossed module is background internal algebra; the construction here is
its form theory on infinitesimal simplices.

## Depends on

- [Differential forms with values in a group](group-valued-form.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §3.9, (3.9.1)–(3.9.3) and Proposition 3.9.1.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
