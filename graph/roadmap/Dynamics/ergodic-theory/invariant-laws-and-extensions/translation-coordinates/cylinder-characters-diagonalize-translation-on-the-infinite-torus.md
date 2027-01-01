# Cylinder characters diagonalize translation on the infinite torus

Let $\mathbb T=\mathbb R/\mathbb Z$ and give the compact group $G=\mathbb T^{\mathbb N}$
coordinatewise addition and the product topology. On the Borel $\sigma$-algebra of $G$,
let $m$ be the product of the normalized Haar measures on the circles.

For $u\in\mathbb T$ put $e(u)=\exp(2\pi i r)$ for any real representative $r$ of $u$.
For an integer sequence $k=(k_j)_{j\in\mathbb N}$ with finite support
$F=\{j:k_j\ne 0\}$, define

$$
k\cdot x=\sum_{j\in F} k_j x_j\in\mathbb T,\qquad
\chi_k(x)=e(k\cdot x)\quad(x\in G).
$$

The empty sum is zero, so $\chi_0=1$.

Then $m$ is Haar probability on $G$. The classes of the cylinder characters $\chi_k$
form an orthonormal basis of the complex space $L^2(G,m)$: they are orthonormal and their
finite linear combinations are dense in the $L^2$ norm. For every $a\in G$ these are
eigenfunctions of composition with $R_a(x)=x+a$, with

$$
\chi_k(x+a)=e(k\cdot a)\,\chi_k(x)\qquad(x\in G).
$$

## Depends on

- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) and [normalized Haar measure on the additive circle](../../../../Analysis/harmonic-analysis/fourier-series/fourier-basis-of-the-circle/normalized-haar.md)
- [Product of probability measures](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/infinite-pi.md)
- [Functions of finite support](../../../../SetTheory/finitely-supported-functions/functions-of-finite-support/the-construction-in-detail.md) and [exponential characters of a circle](../../../../Analysis/harmonic-analysis/fourier-series/fourier-basis-of-the-circle/character-class.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) for $p=2$ and [its inner product](../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md)
- [Orthonormal families](../../../../Analysis/hilbert-spaces/separable-hilbert-spaces/orthonormal-family.md)

## Proof depends on

- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md) and [Borel sets of countable products](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md)
- [Measurable cylinders form a π-system](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-cylinders-form-a-pi-system.md), [generate the product σ-algebra](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-cylinders-generate-the-product-sigma-algebra.md) and determine probabilities by [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Fourier monomials on a finite torus](../../../../Physics/quantum-field-theory/free-scalar-field/fourier-monomial-orthonormality.md) for orthogonality on a finite set of coordinates
- [Stone–Weierstrass density for a separating star algebra](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Weak regularity of finite Borel measures on metrizable spaces](../../../../MeasureTheory/measures/regular-measures/finite-measures-on-pseudometrizable-spaces-are-weakly-regular.md) and [density of simple functions](../../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md)
- [Hilbert basis from a dense orthonormal family](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/vectors-of-the-basis-from-a-dense-orthonormal-family.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2 lecture notes, Université Paris-Saclay, 2026–27, E.53(1–5), pp. 166–167 and 174–175 (not read; unverified), for systems with a basis of eigenfunctions.

The main result is derived here.
