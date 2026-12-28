# A positive operator has spectral radius below one exactly when $I-T$ has a positive inverse

Let $X$ be an ordered Banach space whose closed cone is generating and normal, as in [Resolvent-positive operators and their spectral bound](resolvent-positive-operator.md), and let $T:X\to X$ be a bounded positive linear operator with spectral radius $r(T)=\lim_{n\to\infty}\|T^n\|^{1/n}$. The following are equivalent:

1. $r(T)<1$;
2. $I-T$ is a bijection of $X$ and $(I-T)^{-1}$ is positive.

In that case $(I-T)^{-1}=\sum_{n\ge0}T^n$, with convergence in operator norm.

## Depends on

- [Resolvent-positive operators and their spectral bound](resolvent-positive-operator.md)
- [Spectral radius formula in a complex Banach algebra](../../operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md)

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md)

## Expansion

Find the locators of the definitions in the papers of Arendt and Thieme. A formal proof needs a standard fact about normal cones that has no page here: every bounded linear functional on $X$ is a difference of two bounded positive functionals.

## Sources

- W. Arendt, Resolvent positive operators, Proceedings of the London Mathematical Society (3) 54 (1987), 321–349 (not read; unverified), for the notion only.
- H. R. Thieme, Spectral bound and reproduction number for infinite-dimensional population structure and time heterogeneity, SIAM Journal on Applied Mathematics 70 (2009), 188–211, <https://doi.org/10.1137/080732870> (not read; unverified), for the notion only.
- The equivalence is derived here.
