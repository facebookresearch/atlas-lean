# The classical Bianchi identity

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $E\to M$ be a locally trivial finite-dimensional KL vector bundle with
an invertible linear connection $P_{yx}:E_x\to E_y$. Let $K$ be the
curvature in $GL(E\to M)$, and put $lK=K-1$, an $\operatorname{End}(E)$-valued
simplicial 2-form. The endomorphism bundle has conjugation transport
$$
Q_{xy}(a)=P_{xy}\circ a\circ P_{yx}:\operatorname{End}(E_y)\to
\operatorname{End}(E_x).
$$
Then the additive covariant coboundary is zero:
$$
Q_{xy}(lK(y,z,u))-lK(x,z,u)+lK(x,y,u)-lK(x,y,z)=0.
$$
Under the simplicial/classical form correspondence this is vanishing of the
classical covariant derivative of curvature. Finite rank supplies the KL
endomorphism-algebra bundle; there is no concrete-model assumption.

## Depends on

- [Curvature of a connection](curvature-of-a-connection.md)
- [Bundle connections are connections in the gauge groupoid](bundle-vs-groupoid-connections.md)
- [Differential forms with values in a vector bundle](../../differential-forms-and-de-rham-theory/forms-with-values-in-bundles/vector-bundle-valued-forms.md)

## Proof depends on

- [The combinatorial Bianchi identity](combinatorial-bianchi-identity.md)
- [Coboundary of group-valued forms](../group-valued-forms/coboundary-of-group-valued-forms.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, Proposition 6.3.1, (6.3.5), Theorem 6.4.2, and Example 6.10.5.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
