# A contractible component of a birational morphism

Let $S=\operatorname{Spec}\mathcal O_K$ for a number field $K$. Let $f:Y\to X$ be a proper birational morphism of regular arithmetic surfaces over $S$ inducing an isomorphism on the generic fibres. If $f$ is not an isomorphism, some exceptional curve of the first kind in a closed fibre of $Y$ maps to a point of $X$.

## Depends on

- [Birational morphism](../../../not-yet-classified/birational-resolution/is-birational-morphism.md).
- [Regular arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/regular-arithmetic-surface.md)
- An exceptional curve of the first kind in a closed fibre is a projective line over its own field of constants whose normal bundle has degree $-1$ over that field.
- A vertical curve lies in a closed fibre. The strict transform of a curve under a proper birational morphism is the closure of its inverse image on the isomorphism locus.

## Proof depends on

- Elimination of indeterminacies on a regular arithmetic surface resolves a rational map to a projective model, already regular on the generic fibre, by a finite sequence of blow-ups at closed points of the source.
- The blow-up of a regular surface at a closed point has exceptional curve a projective line over the residue field with normal bundle of degree $-1$.
- A proper birational map of regular surfaces has connected fibres, is an isomorphism over codimension-one points, and has only finitely many contracted curves.
- [Finite morphisms are the proper locally quasi-finite morphisms](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md). [An integral morphism onto a normal scheme that is an isomorphism at the generic point is an isomorphism](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/integral-morphisms-onto-normal-schemes/is-iso-of-is-integral-hom-of-is-iso-stal.md); a finite birational morphism of integral schemes with normal target is such a morphism.
- A morphism to a projective model constant on the exceptional curve of a point blow-up descends through the blow-up: project the reduced closed image of its graph over the surface below. This projection is proper, birational and quasi-finite.
- The closed fibres of a regular arithmetic surface are connected by Stein factorization. The pushforward of the structure sheaf is finite over the base and embeds in the function field of the base, since the generic fibre is smooth, proper and geometrically connected and has [only constant global functions](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-schemes-over-a-field/constant-global-sections-over-a-field.md). The base is normal, so this pushforward is the structure sheaf of the base.
- A component of a connected reducible closed fibre has negative self-intersection: the full fibre has degree zero on it, and the other components have nonnegative intersection with at least one positive contribution. Degree under a finite birational map of integral curves is preserved when measured over the same base field.

## Expansion

Check that the resolution used is for the inverse rational map, not the factorization to be proved. Choose a shortest resolution $Z\to X$ with induced map $h:Z\to Y$. The last exceptional curve $E$ must map onto a curve $F$. Write $h^*F=E+R$ and compute its degree on $E$ over the field of constants of $E$. Use negativity on $F$ to see that $R$ misses $E$, so $h$ is an isomorphism near $E$.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra & Number Theory 8 (2014), 89–140, for the application to regular models.
