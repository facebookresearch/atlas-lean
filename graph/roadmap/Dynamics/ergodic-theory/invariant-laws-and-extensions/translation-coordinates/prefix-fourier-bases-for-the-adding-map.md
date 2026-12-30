# Fourier bases of digit prefixes and their limit

For an integer $b\ge 2$, give $X=\{0,\ldots,b-1\}^{\mathbb N}$ the product topology of discrete digits, indexed from zero. Let $\mu$ be the uniform product probability. For $n\ge 0$ put $N_n(x)=\sum_{0\le i<n}x_i b^i$ and let $V_n$ be the subspace of complex $L^2(X,\mu)$ consisting of classes represented by functions of the first $n$ digits.

For $r=m/b^n\pmod{1}$, $m\in\mathbb Z$, put $\varphi_r(x)=\exp(2\pi i mN_n(x)/b^n)$. The family indexed by the $b^n$ classes with $b^n r=0$ in $\mathbb Z[1/b]/\mathbb Z$ is an orthonormal basis of $V_n$. The family indexed by all of $\mathbb Z[1/b]/\mathbb Z$, with each class taken once, is an orthonormal basis of $L^2(X,\mu)$: its complex span is dense in the square-integral norm.

## Depends on

- [Eigenfunctions indexed by fractions modulo one](eigenfunctions-of-the-adding-map.md)
- [Product of probability measures](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/infinite-pi.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Invariant probability of the adding map](invariant-law-of-the-adding-map.md)
- [Fourier inversion on a finite abelian group](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md)
- [Borel sets of a countable product](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md)
- [Measurable cylinders form a π-system](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-cylinders-form-a-pi-system.md)
- [Cylinders generate the product σ-algebra](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-cylinders-generate-the-product-sigma-algebra.md)
- [Dynkin’s π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Density of simple functions](../../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md)

## Expansion

Separate finite character orthogonality from approximation by prefix functions. Check the carry convention against E.12.

## Sources

F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, M2 lecture notes, Université Paris-Saclay, 2026–27, E.12, p. 65, for the digit convention.

The result is derived here.
