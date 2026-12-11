# Idempotents from a direct sum of left ideals

Suppose the elements of a semiring split uniquely into coordinates in prescribed left ideals. One element records all the coordinate maps: decompose the identity. If $e_i$ is its $i$th coordinate, the same coordinate of any $x$ is obtained by multiplying $x$ by $e_i$ on the right. The distinction between left and right matters when multiplication is not commutative.

## Recovering the coordinate maps

- [The elements obtained by projecting the identity](coordinates-of-the-identity.md)
- [Right multiplication gives the projection onto a left ideal](projection-by-right-multiplication.md)

## Idempotence and orthogonality

- [Each coordinate of the identity is idempotent](idempotence-of-a-coordinate.md)
- [A finite left-ideal decomposition gives complete orthogonal idempotents](orthogonality-and-completeness.md)

## Related results

- [A complete family of central idempotents splits a semiring](https://github.com/facebookresearch/atlas-lean/blob/7e270bd7a3851ef00b5001d61a42df8540f42901/graph/roadmap/RingTheory/ideals-and-constructions/products-of-rings-and-fields/central-idempotents-split-a-semiring.md)
- [Lifting a finite orthogonal family whose sum is one](https://github.com/facebookresearch/atlas-lean/blob/bb48284e3e579a84f8b3a85415224d346ba99751/graph/roadmap/Algebra/rings-and-fields/idempotent-lifts-through-nil-ideals/lifting-a-complete-family.md)

## Sources

- Ø. Solberg, [*Lecture Notes for MA3203 Ring Theory*](https://www.math.ntnu.no/emner/MA3203/2018v/lecture-notes-all.pdf), PDF of 20 April 2018, proof of Proposition 33(a), pp. 43–44, for the coordinates of $1$ in a finite decomposition of a left Artinian ring.
- D. Bump, [*Lecture 10. Wedderburn’s Theorem (I)*](http://sporadic.stanford.edu/Math122/lecture10.pdf), 12 May 2020, proof immediately following the slide “Central orthogonal idempotents”, for right multiplication as the component map in the central case.
