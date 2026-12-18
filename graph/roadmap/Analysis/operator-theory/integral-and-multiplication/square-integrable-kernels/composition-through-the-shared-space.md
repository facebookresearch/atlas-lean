# Composition through the shared measure space

Let $X,Y,Z$ have σ-finite measures $\mu,\nu,\rho$, respectively. A complex kernel $K\in L^2(X\times Y,\mu\otimes\nu)$ acts from $L^2(Y)$ to $L^2(X)$; a second kernel $L\in L^2(Y\times Z,\nu\otimes\rho)$ acts from $L^2(Z)$ to $L^2(Y)$. The composite $T_K\circ T_L$ has a unique square-integrable kernel on $X\times Z$. For product-measurable representatives of $K$ and $L$, it is represented almost everywhere by

$$M(x,z)=\int_Y K(x,y)L(y,z)\,d\nu(y).$$

There is no conjugation in this product. To justify the order of integration, fix $g\in L^2(Z,\rho)$. For almost every $x$, Cauchy–Schwarz in $z$ and then in $y$ gives

$$\int_Y\int_Z |K(x,y)L(y,z)g(z)|\,d\rho(z)\,d\nu(y)
\leq \|K(x,\cdot)\|_2\,\|L\|_2\,\|g\|_2.$$

Thus Fubini's theorem applies at almost every $x$, without requiring integrability over all three variables at once.

## Expansion

- Prove that $K(x,\cdot)\in L^2(Y,\nu)$ for $\mu$-[almost every](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) $x\in X$ (stated without proof in Paulin, 2018–2019, §1.4, example (3), p. 36).
- Prove that for $f\in L^2(Y,\nu)$ and every $x$ with $K(x,\cdot)\in L^2(Y,\nu)$, the product $K(x,\cdot)f$ is $\nu$-integrable and $\bigl|\int_Y K(x,y)f(y)\,d\nu(y)\bigr|\le\|K(x,\cdot)\|_2\|f\|_2$ (stated without proof in Paulin, 2018–2019, §1.4, example (3), p. 36).
- Prove that, when $L^2(X,\mu)$ and $L^2(Z,\rho)$ are [separable](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md), a kernel in $L^2(X\times Z,\mu\otimes\rho)$ is determined almost everywhere by the operator $L^2(Z,\rho)\to L^2(X,\mu)$ it defines (Garrett, 2017, §6.5, pp. 8–9). Without separability this is the last statement of [Operators determined by square-integrable kernels](operators-and-kernel-norms.md).
- For $\mu\otimes\rho$-almost every $(x,z)$, the row $K(x,\cdot)$ and the column $L(\cdot,z)$ are square-integrable and their product is integrable. Integration in $y$ on these pairs, with value zero elsewhere, defines a measurable representative of $M$.
- This operation on kernels descends to a complex-bilinear map into $L^2(X\times Z,\mu\otimes\rho)$ and satisfies $\|M\|_2\leq\|K\|_2\|L\|_2$: the pointwise bound is the product of the row and column norms. In particular, changing an input kernel on a product null set does not change the output class.
- For every $g\in L^2(Z,\rho)$ one has $T_K(T_L g)=T_Mg$ as elements of $L^2(X,\mu)$; any square-integrable kernel giving this composite agrees with $M$ almost everywhere for $\mu\otimes\rho$.

## Depends on

- [σ-finite measures](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [The space of almost-everywhere classes with finite $L^p$ norm](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): the input operators and what it means for a kernel class to represent their composite.

## Proof depends on

- [Hölder's inequality for nonnegative functions](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): bound the product of a row and a column with exponents $2,2$.
- [Tonelli's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): integrate the squared slice bounds and the absolute values of the integrands.
- [Fubini's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): exchange $y$ and $z$ for almost every $x$ in the action of the composite.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the row slices are square-integrable off a null set.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): the uniqueness step, as taken from Garrett, assumes separable $L^2$ spaces.

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), 2018–2019, §1.4, example (3), pp. 36–37, and exercise E.9, p. 37 (composition for three σ-finite spaces), restated as §1.8, E.23, p. 69.
- Sheldon Axler, *Measure, Integration & Real Analysis*, Springer, online version of 12 June 2026, §5B, Theorems 5.28 and 5.32, pp. 129–132 (section integrals and interchange of order, applied to the nonnegative majorant and then to the real and imaginary parts).
- Paul Garrett, [*Operators on Hilbert spaces*](https://www-users.cse.umn.edu/~garrett/m/real/notes_2016-17/08a-ops_on_Hsp.pdf), 24 February 2017, §§6.4–6.5, pp. 8–9 (identifying the Hilbert–Schmidt norm with the kernel norm gives uniqueness).
