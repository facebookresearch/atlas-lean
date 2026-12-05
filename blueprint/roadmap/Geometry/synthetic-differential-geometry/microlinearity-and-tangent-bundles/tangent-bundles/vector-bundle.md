# Vector bundles

Let $\mathcal E$ be a category with finite limits, $R$ a commutative ring object and $M$ an object. A
**vector bundle** over $M$ is a map $\pi:E\to M$ with a fibrewise $R$-module structure: an addition
$E\times_ME\to E$, a zero section $M\to E$ and a scalar multiplication $R\times E\to E$ over $M$, making
$\pi$ a module object over the ring object $R\times M\to M$ of the slice $\mathcal E/M$. Each fibre
$E_x$ is then an $R$-module.

## Depends on

- [Commutative ring object in a cartesian monoidal category](../../../../CategoryTheory/monoidal-categories/commutative-ring-object.md)
- [Modules satisfying the vector form of the Kock–Lawvere axiom](../../kock-lawvere-axiom/modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md)
- [Categories with finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §2.5, bundles whose fibres are vector spaces; §3.8, where the fibres are moreover assumed to be KL vector spaces; §4.2, the tangent bundle as a vector bundle. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
