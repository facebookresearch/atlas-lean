# Translation coordinates from eigenfunctions

An eigenfunction records a phase which advances by a fixed angle at each step. Recording many phases at once gives a factor map into a product of circles. Its probability law records the relations between the coordinates. For example, observing $z$ and $z^2$ on a circle rotation gives a law concentrated on a curve in the two-torus, even when both individual observations have Haar law.

## Expansion

- For an ergodic probability-preserving $T$, any countable family $(f_j)$ of unit vectors in complex $L^2$ satisfying $f_j\circ T=\lambda_j f_j$ gives a factor $Q=(f_j)_j$ after choosing measurable versions. Composition preserves the norm, so $|\lambda_j|=1$; each invariant modulus is one a.e. On the product of unit circles use coordinatewise multiplication by $(\lambda_j)_j$ and the invariant probability $Q_*\mu$, not necessarily product Haar.
- Suppose the underlying space is standard Borel, the chosen circle-valued versions are Borel, and they separate points on a conull Borel set. Then $Q$ identifies the system modulo null sets with this translation carrying $Q_*\mu$: restricted to the separating set the Borel injection has Borel image and measurable inverse. In particular this applies to a countable eigenbasis with the stated separation property. The conclusion is not an everywhere bijection with the ambient product.
- For a translation by $a$ on $\mathbb T^{\mathbb N}$ **with product Haar law**, the characters indexed by finitely supported integer sequences $k$ form an eigenbasis, with multipliers $\exp(2\pi i\sum_j k_ja_j)$. Finite-coordinate trigonometric polynomials are dense. Thus this model is ergodic exactly when no nonzero such $k$ has multiplier one; this test need not describe other invariant laws on the same space.
- On the dyadic adding machine with the product topology on binary digits, its first $n$ low digits cycle modulo $2^n$. Every invariant probability therefore assigns mass $2^{-n}$ to each such cylinder, determining the fair product law uniquely. On this law, pull back the characters from each finite cycle. Keeping the constant once and one frequency for each reduced fraction $m/2^n\in(0,1)$ gives an orthonormal eigenbasis: the finite Fourier spans exhaust the cylinder functions. The eigenvalues are all roots of unity of order a power of two.

## Depends on

- [Isomorphism modulo null sets](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [The dyadic adding map](../../../NumberTheory/digits-numeration/digit-properties/binary-digit-sums-and-the-trollope-delange-formu/dyadic-odometer.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Invariant functions and ergodicity](../../not-yet-classified/ergodic-structure/pre-ergodic-iff-forall-invariant-ae-cons.md)
- [Stone–Weierstrass density for a separating algebra](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)

## Sources

- For the inverse on the image, the [Lusin–Souslin theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L833-L840) makes the images of Borel subsets of the separating set Borel.

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2, 2026–27, E.53(1–5), pp. 166–167 and 174–175. Part (5) grants a.e. injectivity; the inverse here is only on a conull Borel image. E.58(1–3), pp. 169–170 and 182–184, gives the dyadic character model. Compare E.12, p. 65, and E.69(3), pp. 199–200 and 206, for the digit and prime-adic forms of addition with carry.
