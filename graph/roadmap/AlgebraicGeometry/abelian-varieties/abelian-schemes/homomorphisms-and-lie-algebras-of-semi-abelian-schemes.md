# Homomorphisms and Lie algebras of semi-abelian schemes

This node is still to be broken down. A semi-abelian scheme over a scheme $S$ is a smooth separated
commutative group scheme of finite type over $S$ whose fibres are connected and are extensions of an
abelian variety by a torus, such as the semi-abelian schemes of
[Mumford's construction](../moduli-and-compactifications/mumford-construction-of-degenerating-abelian-varieties.md) and of the
[semistable reduction theorem](../semistable-reduction-theorem.md). The targets are:

1. (Extension of homomorphisms.) Let $S$ be a noetherian normal scheme, $U \subset S$ a dense open
   subscheme and $G$, $H$ semi-abelian schemes over $S$. Every homomorphism $G|_U \to H|_U$ extends
   uniquely to a homomorphism $G \to H$.
2. (Seminegativity of the Lie algebra.) Let $k$ be a field of characteristic zero, $C$ a smooth
   projective geometrically connected curve over $k$ and $G$ a semi-abelian scheme over $C$. Every
   subbundle $W$ of the Lie algebra $\operatorname{Lie}(G/C)$, the vector bundle dual to
   $\omega_{G/C} = e^* \Omega^1_{G/C}$, has $\deg \det W \le 0$; equivalently, every quotient bundle
   of $\omega_{G/C}$ has nonnegative degree.

Here $e \colon C \to G$ is the identity section and $\Omega^1_{G/C}$ is the sheaf of relative
Kähler differentials.

Neither target assumes constant toric rank. The torus parts and abelian quotients in the fibres
need not exist over the whole base when the toric rank varies (for the Tate curve over a discrete
valuation ring the toric rank is $0$ on the generic fibre and $1$ on the special fibre; Mumford's
introduction separates the case of constant toric rank).

## Depends on

- [Group schemes over a base](../flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md)
- [Smooth group schemes](../flatness-and-etaleness-criteria-steps/is-smooth.md)
- [Separated group schemes](../flatness-and-etaleness-criteria-steps/is-separated.md)
- [Abelian scheme](abelian-scheme.md)
- [Semi-abelian varieties over a field](../semistable-reduction-theorem.md)
- [Normal schemes](../../varieties-and-projective-geometry/topological-reconstruction-of-varieties/is-normal-scheme.md)
- [Locally Noetherian schemes](../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/locally-noetherian-schemes/statement.md)
- [Proper curves](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/is-proper-curve.md)
- [Lie algebra of a group scheme over a field](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/scheme-tangent-space/lie.md)
- [Vector bundles](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/curve-vector-bundles/is-vector-bundle.md)
- [Degree of a line bundle](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/degree.md)
- [Degree of a vector bundle](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/curve-vector-bundles/bundle-degree.md)

## Proof depends on

- [Scheme-theoretic density of the generic fibre of a flat scheme over a domain](../../schemes-and-morphisms/flat-morphisms-and-descent/scheme-theoretic-dominance/is-scheme-theoretically-dominant-pullbac.md)
- [Separated scheme morphisms](../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/separated-scheme-morphisms/statement.md)
- [Localization at a height-one prime is a DVR](../../../RingTheory/valuation-rings/discrete-valuation-rings-at-height-one-primes/is-discrete-valuation-ring-of-height-eq.md)
- [Néron models locally of finite type](neron-models/neron-model.md)
- [Existence and uniqueness of the group law on a Néron model](../../arithmetic-geometry/neron-model-group-laws/exists-unique-grp-obj.md)
- [Extension of morphisms to Néron models](neron-models/map.md)
- [The extension of a homomorphism to Néron models is a homomorphism](../../arithmetic-geometry/neron-models/is-mon-hom-map.md)
- [Zariski's main theorem for algebraic spaces](../../algebraic-stacks/algebraic-spaces/zariskis-main-theorem-for-algebraic-spaces.md)
- [Local freeness of relative differentials for smooth morphisms to affine schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-vector-bundle-kaehler.md)
- [Additivity of degree under tensor products of line bundles](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/curve-cohomology-calculus/is-degree-additive-2.md)
- [Degree zero of the structure sheaf](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/degree-structure-module.md)
- [Polarized variation of Hodge structure](../../hodge-theory/variations-of-hodge-structure/variation-of-hodge-structure.md)

## Expansion

For the extension of homomorphisms of semi-abelian schemes over normal bases (Faltings–Chai,
chapter I; Robert, Proposition 3.1.21, after Faltings, Lemma 2.1), the remaining inputs include:

- algebraic tori over arbitrary fields and exact sequences of commutative group schemes;
- existence of Néron models locally of finite type for the generic fibres of semi-abelian schemes
  over a discrete valuation ring, and identification of each such scheme with the relative identity
  component of its Néron model;
- normality of smooth schemes over a normal noetherian base and the finite birational isomorphism
  criterion for normal integral schemes;
- quasi-finiteness along the identity section of the projection to $G$ from the schematic closure
  in $G \times_S H$ of the graph of the given homomorphism, including over points of codimension
  at least two;
- surjectivity of the difference map $V \times_S V \to G$ for every open neighbourhood $V$ of the
  identity section of $G$, and faithfully flat descent of morphisms.

For seminegativity of the Lie algebra, the remaining inputs include:

- the relative Lie algebra and its identification on each fibre with the tangent space at the
  identity, and duality between subbundles and quotient bundles;
- equality of the degree of a vector bundle on a smooth projective curve with the degree of its
  determinant, and compatibility of determinants with duals;
- invariance of degree under extension of the ground field and descent of the curve, the
  semi-abelian scheme and a quotient bundle to a finitely generated field of characteristic zero;
- semipositivity of the Hodge bundle $\omega_{G/C}$ over a curve in characteristic zero, including
  the contribution of the torus in the generic fibre and the behaviour of the Hodge filtration of
  the abelian part at points where the toric rank increases.

No source stating 2 in this generality has been identified, and this plan is not a proof of it.

## Sources

- G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik (3) 22,
  Springer, 1990: chapter I.
- D. Robert, *Theory of abelian varieties and their moduli spaces*, draft book (version of 7 March
  2023), <https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/books/avtheory.pdf>:
  Proposition 3.1.21 and its proof (extension of homomorphisms of semi-abelian schemes from a dense
  open subscheme of a normal locally noetherian base).
- D. Mumford, "An analytic construction of degenerating abelian varieties over complete rings",
  Compositio Math. 24 (1972), 239–272, <http://www.numdam.org/item?id=CM_1972__24_3_239_0>:
  introduction (semi-abelian group schemes).
- Provenance: Alpöge's Lean code in the repository leanprover-community/riemann-hypothesis, commit
  79c751e0b0a5ea3bbfc20198c852fa85f28661e6
  (<https://github.com/leanprover-community/riemann-hypothesis/tree/79c751e0b0a5ea3bbfc20198c852fa85f28661e6>),
  whose README (read on 11 December 2026, at commit f2af39bd) says that the proof was originally published without a license and that the repository uses the Apache License 2.0,
  states 1 as `GlobalTheory.Published.SemiAbelianHomExtension` and 2 as
  `GlobalTheory.Published.SemiAbelianLieSeminegative`.
