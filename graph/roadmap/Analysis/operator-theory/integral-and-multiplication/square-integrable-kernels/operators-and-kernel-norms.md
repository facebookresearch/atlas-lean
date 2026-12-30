# Operators determined by square-integrable kernels

Let $(X,\mu)$ and $(Y,\nu)$ be σ-finite measure spaces. Write $H_X=L^2(X,\mu;\mathbb C)$ and
$H_Y=L^2(Y,\nu;\mathbb C)$. Each $K\in L^2(X\times Y,\mu\otimes\nu;\mathbb C)$ determines a
bounded complex-linear operator $T_K:H_Y\to H_X$ as follows.

For any product-measurable representative $k$ of $K$, the row $k_x:y\mapsto k(x,y)$ is
square-integrable for $\mu$-almost every $x$. With $\|k_x\|_2=\infty$ on the exceptional rows,

$$\int_X\|k_x\|_2^2\,d\mu(x)=\|K\|_2^2.$$

For every $f\in H_Y$ and every measurable representative $g$ of $f$, the following integral
converges absolutely on each square-integrable row:

$$u(x)=\int_Y k(x,y)g(y)\,d\nu(y),\qquad |u(x)|\leq\|k_x\|_2\|f\|_2.$$

Setting $u(x)=0$ on the other rows gives a measurable representative of $T_K f$.
Its class is independent of both $k$ and $g$.

The operator $T_K$ is compact: the image of the closed unit ball has compact closure.
There are finite sums $S_n$ of kernels $a(x)\overline{b(y)}$, with $a\in H_X$ and $b\in H_Y$,
such that $S_n\to K$ in product $L^2$ and $T_{S_n}\to T_K$ in operator norm. Each such
product induces an operator of rank at most one, and each $T_{S_n}$ has finite rank.

The map $K\mapsto T_K$ is complex-linear. For every Hilbert basis $(e_i)_{i\in I}$ of $H_Y$,
that is, an orthonormal family with dense linear span, the operator and Hilbert–Schmidt norms satisfy

$$\|T_K\|_{\mathrm{op}}\leq\|T_K\|_{\mathrm{HS}}
=\left(\sup_{F\in\mathcal F(I)}\sum_{i\in F}\|T_K e_i\|_2^2\right)^{1/2}=\|K\|_2.$$

Here $\mathcal F(I)$ consists of all finite subsets of $I$, including the empty set. There is no
countability assumption on $I$. The constant $1$ in the operator-norm bound is optimal over all
such measure spaces. Two kernels give the same operator if and only if they agree
$(\mu\otimes\nu)$-almost everywhere.

## Depends on

- [σ-finite measures](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Product σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Product measure by vertical sections](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)
- [Measurable functions](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [The space of almost-everywhere classes with finite $L^p$ norm](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Hilbert spaces](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operators and the operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Finite-rank operators as sums of rank-one maps](../../compact-and-fredholm/finite-rank-closure/finite-rank-submodule.md)
- [Compact subsets](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Measurability of sections of a measurable set](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/sections-measurable.md)
- [Measurability of vertical section measures](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/vertical-section-measures.md)
- [Approximation of nonnegative measurable functions by simple functions](../../../../MeasureTheory/integration/approximation-by-simple-functions/exists-monotone-tendsto.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [A product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Hölder's inequality for nonnegative functions](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Measure of a rectangle](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md)
- [Continuity of measures from below and above](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)
- [The monotone class generated by finite unions of measurable rectangles](../../../../MeasureTheory/measurable-spaces/monotone-class-theorem/generate-monotone-class-finite-unions-me.md)
- [Density of simple functions in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md)
- [Completeness of $L^p$ for $1\leq p\leq\infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Compactness of a norm limit of sums of rank-one maps](../../compact-and-fredholm/finite-rank-closure/topological-closure-finite-rank-submodul.md)
- [Finite coordinate projections as sums of rank-one projections](../../compact-and-fredholm/basis-approximation/proj-eq-sum-rank-one.md)
- [Contractivity of finite coordinate projections](../../compact-and-fredholm/basis-approximation/proj-bounds.md)
- [Orthonormal bases in finite dimensions](../../../hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Parseval’s identity for a Hilbert basis](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md)

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), 2018–2019, §1.4, example (3), pp. 36–37 (row estimate, boundedness and compactness).
- Paul Garrett, [*Operators on Hilbert spaces*](https://www-users.cse.umn.edu/~garrett/m/real/notes_2016-17/08a-ops_on_Hsp.pdf), 24 February 2017, §§6.1–6.6, pp. 6–9 (two measure spaces, Hilbert bases, the two norms, finite-rank approximation and completion of the product measure).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Graduate Studies in Mathematics 99, AMS, 2009, §6.3, pp. 139–140, (6.8)–(6.17) (finite-rank approximation and the norm identity for operators on one $L^2$ space).
- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/MIRA.pdf), Springer, online version of 12 June 2026, §5A, 5.13 and 5.17, pp. 121–123 (rectangle algebra and monotone class theorem); §5B, 5.28 and 5.32, pp. 129–132 (sections and iterated integrals); §7A, exercise 17, p. 200 (simple-function density); §8C, 8.57 and 8.63(c), pp. 241–245 (Bessel and Parseval for an arbitrary index set).
