# Nonconstant morphisms of curves with normal target are flat

Fix a field $k$. Here a curve over $k$ is a $k$-scheme of dimension $1$ that is integral,
separated and of finite type over $k$: a variety of dimension $1$. A $k$-morphism
$f \colon X \to Y$ between curves over $k$ whose image has more than one point is flat whenever
its target $Y$ is a normal scheme.

## Depends on

- [Flat morphisms of schemes](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Normal scheme](../../../varieties-and-projective-geometry/topological-reconstruction-of-varieties/is-normal-scheme.md)

## Proof depends on

- [Dominant morphisms of integral schemes are injective on local rings](dominant-morphism-injective-local-rings.md):
  $f$ maps the generic point of $X$ to the generic point of $Y$. Otherwise that image is a closed
  point, since $Y$ is irreducible of dimension $1$. As $f(X)$ lies in the closure of the image of
  the generic point, $f$ would then be constant. So each map
  $\mathcal{O}_{Y,f(x)} \to \mathcal{O}_{X,x}$ is injective.
- [DVR localizations in a Noetherian domain](../../../../RingTheory/dedekind-domains/characterizations-of-dedekind-domains/is-discrete-valuation-ring-localization.md):
  each $\mathcal{O}_{Y,y}$ is a Noetherian integrally closed domain of dimension at most $1$. It
  is the function field at the generic point. At a closed point its maximal ideal is nonzero,
  and the ring, its own localization there, is a discrete valuation ring.
- [Flat modules over a Bézout domain are exactly the torsion-free modules](../../../../RingTheory/factorization-domains/b-zout-rings-and-domains/flatness-and-torsion.md):
  fields and discrete valuation rings are Bézout domains. The domain $\mathcal{O}_{X,x}$
  receives $\mathcal{O}_{Y,f(x)}$ injectively, so it is torsion-free, hence flat, over it.
- [Flatness of a morphism of schemes is checked on stalks](../../../schemes-and-morphisms/flat-morphisms-and-descent/flatness-is-checked-on-stalks.md)

## Sources

- The Stacks project, Lemma 53.2.3 (Tag 0CCK), <https://stacks.math.columbia.edu/tag/0CCK>, for
  curves over $k$. Its proof cites Varieties, Lemma
  33.43.8 (Tag 0B8Y), for the local rings of $Y$; Morphisms, Lemma 29.8.8 (Tag 0CC1); and More on
  Algebra, Lemma 15.22.10 (Tag 0539), for the flatness of the torsion-free module
  $\mathcal{O}_{X,x}$ over $\mathcal{O}_{Y,y}$.
