# Local freeness and degree of a finite flat morphism locally of finite presentation

Let $f:Y\to X$ be a finite flat morphism of schemes, locally of finite presentation.
Then $f$ is finite locally free: near each point of $X$ the direct image
$f_*\mathcal O_Y$ is a free $\mathcal O_X$-module of finite rank. Its degree function

$$
d_f(x)=\dim_{\kappa(x)}\Gamma(Y\times_X\operatorname{Spec}\kappa(x),\mathcal O)
$$

is locally constant on $X$ and equals this rank at $x$, where $\kappa(x)$ is the residue
field. For any morphism $g:T\to X$, the projection $f_T:Y\times_X T\to T$ is finite
locally free with $d_{f_T}(t)=d_f(g(t))$ for all $t\in T$. Rank zero is allowed and
corresponds to an empty fibre. The rank need not be the same on different components.

## Depends on

- [Finiteness for scheme morphisms](../../../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/finiteness-from-integrality-and-local-finite-typ/statement.md)
- [Flat morphisms of schemes](../../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Morphisms locally of finite presentation](../../../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/morphisms-locally-of-finite-presentation/statement.md)

## Proof depends on

- [Projectivity of the sections over affine opens](../../../../schemes-and-morphisms/group-schemes-and-hopf-algebras/basic/projective-app.md)
- [Lifting a residue basis on a neighbourhood of a prime](../../../../../RingTheory/modules/free-locus-and-rank-of-a-module/exists-not-mem-basis-localized-module-of.md)
- [Local Nakayama](../../../../../RingTheory/modules/nakayama-and-finite-modules/local-nakayama.md)
- [A direct image basis on a base-changed affine chart](direct-image-basis-on-a-base-changed-affine-chart.md)
- A finite projective module is finitely presented, is free after localization at a prime and has a finite spanning family whose images span each residue fibre.
- [Local constancy of the rank of a finite flat morphism locally of finite presentation](../../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphisms-and-their-rank/is-locally-constant-finrank.md) concerns the stalk rank identified here with the dimension of the fibre algebra.
- [Positive stalk rank detects a prime lying over a given prime](../../../../../RingTheory/modules/free-locus-and-rank-of-a-module/structure-map-of-a-finite-flat-algebra/positive-rank-and-primes-over-a-point.md) gives the nonempty-fibre test on affine charts.
- A nonzero commutative ring with identity has a maximal ideal, so its spectrum is nonempty.

## Expansion

Check the affine rank convention in the sources. Choose a residue basis from a
finite set of module generators and lift it on a principal open. For an arbitrary
base change, cover the inverse image of that open by affine charts and compare
the induced bases on the two residue fibres. The empty basis gives the zero
algebra; a nonzero fibre algebra need not have as many points as its dimension.

## Sources

- The result is derived here. For the rank convention on affine charts, see the mathlib
  Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `AlgebraicGeometry.Scheme.Hom.finrank` and `AlgebraicGeometry.Scheme.Hom.finrank_SpecMap_algebraMap`
  in `Mathlib/AlgebraicGeometry/Morphisms/FlatRank.lean`, lines 89–91 and 135–141.
- Locator for finite local freeness inherited from the splitting theorem:
  The Stacks Project, <https://stacks.math.columbia.edu>, revision
  `a04446e57ec1fbc252a871afcec7752fb2807b14`, Lemma 29.49.2 (Tag 02KB) (not read; unverified).
