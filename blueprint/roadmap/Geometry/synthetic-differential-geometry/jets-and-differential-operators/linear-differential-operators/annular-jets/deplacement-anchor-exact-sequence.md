# The linear-deplacement anchor exact sequence

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying Kock's KL schemes for $D_k(V)$ and $\widetilde D(m,n)$, with the
specified openness notion and formally étale open inclusions. Manifolds use
finite-free charts. All statements are uniform in generalized elements and parameters.

For a locally trivial KL vector bundle, the sequence of internal
fibrewise $R$-modules

$$
0\longrightarrow\operatorname{End}_R(E_x)
  \longrightarrow A(GL(E))_x\xrightarrow{\alpha}T_xM
  \longrightarrow0
$$

is exact. Its left map sends $a$ to the zero-anchor deplacement
$d\mapsto\mathrm{id}-da$; this minus sign is the source's convention.
The module and anchor structures are those of the Kock local-coordinate
construction, not an application of the full-MR arrow-object theorem.
In a frame its coordinates are $(0,-a)$ in
$T_xM\times\operatorname{End}_R(E_x)$, so the left map is monic and
has image the zero-anchor fibre. Each anchor lifts locally by taking
the endomorphism coordinate zero. Local trivializations supply the
internal epimorphism; no canonical or global splitting is asserted.

## Depends on

- [Local module coordinates for linear deplacements](linear-deplacement-module-in-local-coordinates.md)
- [The groupoid of linear fibre isomorphisms](../../../synthetic-lie-theory/groupoids-connections-in-groupoids-and-actions/linear-fibre-groupoid.md)
- [Linear Hom](../../../../../CategoryTheory/monoidal-categories/module-objects-in-cartesian-monoidal-categories/linear-hom.md)
- [Locally trivial KL vector bundles](../../../synthetic-lie-theory/groups-and-their-lie-algebras/kl-vector-bundle.md)
- [Pointwise modules of internal linear maps](../../../../../CategoryTheory/monoidal-categories/module-objects-in-cartesian-monoidal-categories/pointwise-linear-hom-module.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §5.5 (‘Deplacements in groupoids’); §7.2 (‘Linear deplacements as differential operators’);
  the treatment of linear-deplacement anchor exact sequence.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  §5.5 and (7.2.3), with the id-da convention. These are locators in that beta, not in the printed edition.
