# The general-linear object of an internal module

Work in a cartesian closed category with finite limits and a commutative ring object $R$.

For an internal $R$-module $V$, $\mathrm{GL}(V)$ is the object of pairs of
$R$-linear maps $(a,b):V\to V$ with $ab=\mathrm{id}$ and $ba=\mathrm{id}$.
In a cartesian closed category it is the equalizer-defined subobject of
$V^V\times V^V$ given by linearity and these inverse equations. Its product is
$(a,b)(a',b')=(aa',b'b)$, unit $(\mathrm{id},\mathrm{id})$, and inverse $(b,a)$.
Composition here is right to left. This is an internal group, not the external
set of global module automorphisms.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Vector bundles](../../../microlinearity-and-tangent-bundles/tangent-bundles/vector-bundle.md) — `af_50d8703416edff22c00a113d`
- [Group objects in a cartesian monoidal category](../../../../../CategoryTheory/monoidal-categories/group-objects/group-object.md) — `af_eb9c9c378d5c70994855c106`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §3.7, the general-linear group used before Proposition 3.7.3. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
