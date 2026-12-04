# Group-valued and Lie-algebra-valued forms

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $M,G$ be manifolds, with $G$ an internal group embedded in the units of an
associative unital KL algebra $A$. Put $\mathfrak g=T_eG$. A normalized
$G$-valued simplicial 1- or 2-form has values neighbouring $e$. Applying
$\log_e$ gives a $\mathfrak g$-valued simplicial form.

The corresponding classical 1-form $\Omega$ and 2-form $\mathcal B$ are
characterized by
$$
\Omega_x(\log_x y)=\log_e\omega(x,y),\qquad
\mathcal B_x(\log_x y,\log_x z)=\log_e B(x,y,z).
$$
These correspondences are bijective. At the simplicial level,
$$
\log_e(d_\cdot\omega)
=d_+(\log_e\omega)+\tfrac12[\log_e\omega,\log_e\omega]_\cup.
$$
In Kock's classical normalization the representative of $d_\cdot\omega$ is
$$
\tfrac12\bigl(d\Omega+\tfrac12[\Omega,\Omega]_\wedge\bigr).
$$
Here the classical exterior derivative is the alternating directional
coefficient derivative in a chart; it corresponds to twice simplicial
coboundary in degree one. The classical wedge of two 1-forms corresponds to
twice the simplicial cup product. The outer factor $1/2$ is therefore essential.

## Depends on

- [Differential forms with values in a group](group-valued-form.md)
- [The Lie algebra of a microlinear group](../groups-and-their-lie-algebras/lie-algebra-of-a-group.md)
- [The log–exp bijection between first neighbours and tangent vectors](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/log-exp-bijection.md)
- [Classical and simplicial differential forms correspond](../../differential-forms-and-de-rham-theory/comparison-of-combinatorial-and-classical-forms/combinatorial-classical-bijection.md)
- Comparison with classical exterior derivative — prerequisite `af_3e1b39d71c15e932a611a759`

## Proof depends on

- [Coboundary of group-valued forms](coboundary-of-group-valued-forms.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §§6.6–6.7, Theorems 6.6.1 and 6.7.1, (6.7.1)–(6.7.3), and Theorems 4.7.1–4.7.3.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
