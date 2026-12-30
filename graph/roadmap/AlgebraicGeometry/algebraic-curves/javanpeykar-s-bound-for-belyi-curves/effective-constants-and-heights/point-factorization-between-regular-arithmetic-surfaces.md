# Point factorization between regular arithmetic surfaces

Let $S=\operatorname{Spec}\mathcal O_K$ for a number field $K$. Let $f:Y\to X$ be a proper birational morphism of regular arithmetic surfaces over $S$ inducing an isomorphism on the generic fibres. Then $f$ is a composite of finitely many blow-ups at closed points of regular arithmetic surfaces, up to isomorphism over $X$. The number of blow-ups equals the number of integral curves in $Y$ mapped to points by $f$.

## Depends on

- [Birational morphism](../../../not-yet-classified/birational-resolution/is-birational-morphism.md).
- [Regular arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/regular-arithmetic-surface.md)
- The blow-up of a closed point with ideal sheaf $I$ is the relative Proj of the graded algebra of powers of $I$. Count irreducible curves over their residue fields, not their geometric components.

## Proof depends on

- [A contractible component of a birational morphism](a-contractible-component-of-a-birational-morphism.md)
- The contraction theorem for an exceptional curve of the first kind on a regular arithmetic surface gives a regular arithmetic surface over $S$ with a closed point whose blow-up recovers the given surface. The contraction is an isomorphism off the curve.
- [Finite morphisms are the proper locally quasi-finite morphisms](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md). [An integral morphism onto a normal scheme that is an isomorphism at the generic point is an isomorphism](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/integral-morphisms-onto-normal-schemes/is-iso-of-is-integral-hom-of-is-iso-stal.md); a finite birational morphism of integral schemes with normal target is such a morphism.
- [Scheme-theoretic density of the generic fibre of a flat scheme over a domain](../../../schemes-and-morphisms/flat-morphisms-and-descent/scheme-theoretic-dominance/is-scheme-theoretically-dominant-pullbac.md). Two morphisms to a separated target agreeing there agree everywhere.
- A proper birational map between these surfaces contracts only finitely many curves. Under a point blow-up every curve downstairs has one strict transform and the only additional curve mapped to a point is the exceptional curve.

## Expansion

Check the convention for isomorphic models. Contract the curve supplied by the preceding result and factor $f$ through the contraction using the closed graph image. Show that the map from the new regular surface to $X$ contracts one fewer curve. For the base case, a proper birational morphism with no contracted curve has finite fibres and is an isomorphism.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra & Number Theory 8 (2014), 89–140, for the application to regular models.
