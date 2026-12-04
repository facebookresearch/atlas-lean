# Non-abelian 1-forms and bundle connections

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $M$ be a manifold and $F$ an object. Write $G=\operatorname{Aut}(F)$, with
multiplication ordered so that evaluation is a right action
$a\triangleleft g$. There is a bijection between $G$-valued 1-forms on $M$
and invertible bundle transports in $M\times F\to M$ obeying identity and
reverse-inverse laws. The correspondence is
$$
P_{yx}(x,a)=(y,a\triangleleft\omega(x,y)),\qquad x\sim y.
$$
The inverse recovers $\omega(x,y)$ from the fibre map $P_{yx}$. The form is
closed if and only if the connection is flat:
$$
\omega(x,y)\omega(y,z)=\omega(x,z)
\quad\Longleftrightarrow\quad P_{zy}\circ P_{yx}=P_{zx}
$$
on infinitesimal triangles. This concerns the specified product bundle and
its full automorphism group, not arbitrary principal $G$-bundles.

## Depends on

- [Differential forms with values in a group](group-valued-form.md)
- [Bundle connections](../../connections-and-metric-geometry/bundle-connections-and-curvature/bundle-connection.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §3.7, Proposition 3.7.5 and its proof, with the preceding right-action convention.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
