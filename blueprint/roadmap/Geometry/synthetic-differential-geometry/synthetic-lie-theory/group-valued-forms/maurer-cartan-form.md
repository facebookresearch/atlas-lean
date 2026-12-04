# The Maurer–Cartan form

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $G$ be an internal group whose underlying object is a manifold. Its
simplicial **Maurer–Cartan form** is
$$
\omega(x,y)=x^{-1}y\qquad(x\sim y).
$$
It is normalized, obeys inverse symmetry, is invariant under left
translations, and is closed since $\omega(x,y)\omega(y,z)\omega(z,x)=e$.
Its classical representative $\theta$ satisfies
$\theta_x(\log_x y)=\log_e(x^{-1}y)$.

Under the KL-envelope and exterior-derivative conventions of the group/Lie
form comparison,
$$
d\theta+\tfrac12[\theta,\theta]_\wedge=0.
$$
The bracket here is the classical wedge product paired by the Lie bracket,
not the simplicial cup bracket.

## Depends on

- [Differential forms with values in a group](group-valued-form.md)
- [Group-valued and Lie-algebra-valued forms](group-vs-lie-algebra-valued-forms.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, Example 3.7.2 and Corollary 6.7.2.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
