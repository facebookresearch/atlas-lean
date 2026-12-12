# Separation and optimization are polynomially equivalent for convex bodies

Let $\mathcal{K}$ be a class of convex bodies, each with an encoding. There is a polynomial algorithm solving the **weak** separation problem for the members of $\mathcal{K}$ if and only if there is a polynomial algorithm solving the **weak** optimization problem for them. Each member carries the ball data of a convex body, so the theorem speaks only about bounded, full-dimensional sets with a known interior ball; the paper shows on pp. 179-180 that the weak optimization problem cannot be solved from a strong separation oracle without the ball. A class for which either exists is called **solvable**.

## Depends on

- [The separation and optimization problems for a convex body](separation-and-optimization-problems.md), which defines the convex body, the four problems and what a polynomial algorithm for a class means.

## Proof depends on

The proof is not broken down here.

## Expansion

The two directions deserve separate pages. From separation to optimization, the ellipsoid method is run with the separation oracle supplying a cutting hyperplane at each step, which is the content of the paper's Chapter 2, pp. 172-177, including the rounding analysis that keeps the ellipsoids rational. From optimization to separation, the argument applies the first direction to the polar body, so the polar of a class and the correspondence between its optimization problem and the original separation problem are what a page must record; [Polarity of separation and optimization](polarity-of-separation-and-optimization.md) is where that belongs.

## Sources

- M. Grotschel, L. Lovasz and A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", *Combinatorica* 1 (1981), 169-197, <https://doi.org/10.1007/BF02579273>, read in the published version as deposited in an institutional repository; locators are the journal's printed pagination: Theorem (3.1), §3, p. 177, with its proof on pp. 177-178 and the ellipsoid method of Chapter 2, pp. 172-177.
