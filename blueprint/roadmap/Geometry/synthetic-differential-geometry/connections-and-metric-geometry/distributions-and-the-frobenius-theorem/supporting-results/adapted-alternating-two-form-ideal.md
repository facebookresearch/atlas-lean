# The adapted-coordinate alternating two-form ideal lemma

Work in internal linear algebra over a commutative ring object.

Let $R$ be commutative and choose $V=U\oplus R^q$ with $U$ finite-free.
Write $\Omega_i$ for the coordinates of the second projection and $e_i$
for its standard basis lifted to $V$. If an alternating bilinear form $B$
vanishes on $U\times U$, then there are linear forms $\alpha_i$ with
$$B(u,v)=\sum_i\bigl(\Omega_i(u)\alpha_i(v)-\Omega_i(v)\alpha_i(u)\bigr).$$
One may take
$$\alpha_i(v)=B(e_i,v_U)+\sum_{j>i}\Omega_j(v)B(e_i,e_j).$$
This is the adapted projection case, not a claim for maps whose kernel merely
has the correct codimension. No division by $2$ is required in this algebraic lemma.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Vector bundles](../../../microlinearity-and-tangent-bundles/tangent-bundles/vector-bundle.md) — `af_50d8703416edff22c00a113d`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §9.9, Proposition 9.9.1, adapted coordinate-projection case. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
