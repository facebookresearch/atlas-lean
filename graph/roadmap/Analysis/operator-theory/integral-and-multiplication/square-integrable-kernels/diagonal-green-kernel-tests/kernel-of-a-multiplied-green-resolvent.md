# Kernel of a multiplied Green resolvent

Let $A$ be the separated self-adjoint Sturm–Liouville realization on $H=L^2(I,\mu;\mathbb C)$, where $I=(a,b)$, $d\mu(x)=r(x)\,dx$, and $G$ is its canonical Green kernel. Fix $z\in\mathbb C\setminus\mathbb R$ and write $R_A(z)=(A-zI)^{-1}$. Let $k:I\to\mathbb C$ be measurable with $\int_J |k|^2\,d\mu<\infty$ on each compact subinterval $J\subset I$. Multiplication $M_k u=ku$ has the maximal domain $\{u\in H:ku\in H\}$, so the product $M_k R_A(z)$ has domain $\{f\in H:R_A(z)f\in D(M_k)\}$.

The kernel to test for square integrability is

$$
K_z(x,y)=k(x)G(z,x,y).
$$

For each $f$ in the product domain,

$$
(M_k R_A(z)f)(x)=\int_I K_z(x,y)f(y)\,d\mu(y)\qquad\text{for }\mu\text{-almost every }x.
$$

If the product is Hilbert–Schmidt on $H$, its square-integrable kernel agrees with $K_z$ almost everywhere for $\mu\otimes\mu$. Conversely, if $K_z\in L^2(I\times I,\mu\otimes\mu)$, the product itself is defined on all of $H$ and is Hilbert–Schmidt.

## Depends on

- [Canonical Green kernel from endpoint solutions](canonical-green-kernel-from-endpoint-solutions.md): the separated realization, its weight and the resolvent integral.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Hilbert–Schmidt kernel criterion on a separable $L^2$ space](../hilbert-schmidt-kernel-criterion.md): the operator class and its square-integrable kernel.

## Proof depends on

- [Hilbert–Schmidt kernel criterion on a separable $L^2$ space](../hilbert-schmidt-kernel-criterion.md): existence of a square-integrable representing kernel in the necessary direction.
- [Operators determined by square-integrable kernels](../operators-and-kernel-norms.md): the operator on the full space in the sufficient direction.
- [Imaginary diagonal as a weighted row norm](imaginary-diagonal-as-a-weighted-row-norm.md): square integrability of each Green row, without a global square-integrability assumption.
- [Cauchy–Schwarz inequality](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the row functionals on $H$ pair $f$ with the conjugate of the row.
- [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md): the weight has finite integral on compact subintervals exhausting $I$.
- [A separable Hilbert space admits a countable Hilbert basis](../../../../hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md): a countable set of tests for equality of the two row functionals outside a single null set of $x$.
- [Product measure by vertical sections](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md): the exceptional set of pairs for two measurable kernel representatives.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=241), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §2.2, product domains and (2.15), p. 66; §9.1, (9.1)–(9.2), p. 217; §9.2, Lemma 9.7, (9.27)–(9.28), pp. 224–225, and Lemma 9.12, (9.35)–(9.36), p. 229. The product kernel is implicit in the norm computation following (9.36), using §6.3, (6.11) and (6.16), pp. 163–164. The book does not give a separate uniqueness argument there. For determination by basis coefficients see §1.2, Theorem 1.3(iv), p. 47, and §1.4, (1.42)–(1.43), p. 53; for integration by sections see Theorem A.27(i), p. 320.
- Pinned Mathlib, for separability of the weighted $L^2$ space: [countable generation of the Borel σ-algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L210-L214), [separability of a σ-finite measure on a countably generated space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/SeparableMeasure.lean#L348-L353), and [second countability of $L^p$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/SeparableMeasure.lean#L423-L429).
