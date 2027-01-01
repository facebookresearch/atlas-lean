# Invariant probability of the adding map

For an integer $b\ge 2$, give $X=\{0,\ldots,b-1\}^{\mathbb N}$ the product topology of discrete digits, indexed from zero. Let $T$ add one with carry from digit zero towards higher indices, sending the all-maximal sequence to zero. Put $N_n(x)=\sum_{0\le i<n}x_i b^i$ for $n\ge 0$.

The product $\mu$ of the uniform digit laws is the unique Borel probability $\nu$ on $X$ satisfying $\nu(T^{-1}B)=\nu(B)$ for every Borel set $B$. Equivalently, a Borel probability is invariant if and only if

$$
\nu\{x:N_n(x)=a\}=b^{-n}\qquad(n\ge 0,\ 0\le a<b^n,\ a\in\mathbb Z).
$$

## Depends on

- [Adding one on digit prefixes](adding-one-on-digit-prefixes.md)
- [Product of probability measures](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/infinite-pi.md)

## Proof depends on

- [Borel sets of a countable product](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md)
- [Measurable cylinders form a π-system](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-cylinders-form-a-pi-system.md)
- [Cylinders generate the product σ-algebra](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-cylinders-generate-the-product-sigma-algebra.md)
- [Dynkin’s π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Expansion

Pass from individual prefix probabilities to the full Borel law. Check the carry convention against E.12.

## Sources

F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, M2 lecture notes, Université Paris-Saclay, 2026–27, E.12, p. 65, for the digit convention.

The result is derived here.
