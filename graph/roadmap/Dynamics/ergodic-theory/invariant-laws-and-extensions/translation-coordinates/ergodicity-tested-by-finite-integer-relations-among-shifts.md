# Ergodicity tested by finite integer relations among shifts

Let $\mathbb T=\mathbb R/\mathbb Z$ and let $G=\mathbb T^{\mathbb N}$ have its product
topology and the product $m$ of the Haar probabilities on the circles. For
$a=(a_j)_{j\in\mathbb N}\in G$ let $R_a(x)=x+a$.

Then $R_a$ is ergodic for $m$ if and only if

$$
\sum_{j\in\operatorname{supp}(k)} k_j a_j\ne 0\quad\text{in }\mathbb T
$$

for every nonzero finitely supported sequence $k=(k_j)_{j\in\mathbb N}$ of integers.
Here $\operatorname{supp}(k)=\{j:k_j\ne 0\}$. With real representatives of the shifts,
the condition excludes every integer value of the finite sum, not just the real number zero.

Ergodicity means that $R_a$ is measurable, preserves $m$ and gives the following
zero-or-one law: if a set agrees up to null sets both with a Borel set and with its
own preimage under $R_a$, its measure is zero or one. The criterion concerns product
Haar probability, not an arbitrary invariant probability.

## Depends on

- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) and [normalized Haar measure on the additive circle](../../../../Analysis/harmonic-analysis/fourier-series/fourier-basis-of-the-circle/normalized-haar.md)
- [Product of probability measures](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/infinite-pi.md)
- [Functions of finite support](../../../../SetTheory/finitely-supported-functions/functions-of-finite-support/the-construction-in-detail.md)
- [Ergodicity and invariant sets modulo null sets](../../ergodic-transformations/invariant-sets-modulo-null-sets.md)

## Proof depends on

- [Cylinder characters diagonalize translation on the infinite torus](cylinder-characters-diagonalize-translation-on-the-infinite-torus.md)
- [Coordinates in a Hilbert basis](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/coordinates-in-a-hilbert-basis.md) and [expansion in that basis](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/hilbert-basis-expansion.md)
- [Invariance of the integral](../../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/integral-comp-iterate-of-measure-preserv.md) for the real and imaginary parts
- [Measurability of invariant functions](../../ergodic-structure/measurable-invariants-of-comp-eq.md) and [the invariant-function criterion for ergodicity](../../ergodic-structure/pre-ergodic-iff-forall-invariant-ae-cons.md)
- For the alternative argument through all finite coordinate projections: [the dense-powers criterion on finite tori](../common-laws-and-uniform-averages.md) and Mathlib's criterion for Haar ergodicity by density of integer multiples, `ergodic_add_left_iff_denseRange_zsmul`.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2 lecture notes, Université Paris-Saclay, 2026–27, E.53(1–5), pp. 166–167 and 174–175 (not read; unverified), for systems with a basis of eigenfunctions.

The main result is derived here.
