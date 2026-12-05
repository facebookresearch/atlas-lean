# The general-linear object of an internal module

Only a cartesian closed category with finite limits and a commutative scalar ring object $R$ is
required.

For an internal $R$-module $V$, $\mathrm{GL}(V)$ is the object of pairs of
$R$-linear maps $(a,b):V\to V$ with $ab=\mathrm{id}$ and $ba=\mathrm{id}$.
In a cartesian closed category it is the equalizer-defined subobject of
$V^V\times V^V$ given by linearity and these inverse equations. Its product is
$(a,b)(a',b')=(aa',b'b)$, unit $(\mathrm{id},\mathrm{id})$, and inverse $(b,a)$.
Composition here is right to left. This is an internal group, not the external
set of global module automorphisms.

## Depends on

- [Vector bundles](../../../microlinearity-and-tangent-bundles/tangent-bundles/vector-bundle.md)
- [Group objects in a cartesian monoidal category](../../../../../CategoryTheory/monoidal-categories/group-objects/group-object.md)

## Proof depends on

None.

## Sources

- A. Kock, “Combinatorics of curvature, and the Bianchi identity”, *Theory and Applications of
  Categories* 2(7) (1996), 69–89, §2, p.71, End(V) and GL(V). [Published
  paper](https://www.maths.tcd.ie/EMIS/journals/TAC/volumes/1996/n7/n7.pdf).
