# Integrable line potentials give trace-class resolvent differences

Let $q\in L^1(\mathbb R)$ be real. Let $H_q$ be the form sum of $-d^2/dx^2$ and $q$ on $L^2(\mathbb R)$ and let $H_0$ be the free operator. For $z$ in the resolvent sets of both operators, write $R_H(z)=(H-zI)^{-1}$. Then $R_{H_q}(z)-R_{H_0}(z)$ is trace class.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Whole-line potential form from unit-interval masses](whole-line-potential-form-from-unit-interval-masses.md): specifies the form realization.
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Trace-class operators on an arbitrary Hilbert space](../../spectral-theory/trace-class-and-traces/trace-class-operators.md)

## Proof depends on

- [Operators determined by square-integrable kernels](../../integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md): multiplying a trace-class difference on the left and right by bounded factors preserves trace class.
- [Diagonal Hilbert–Schmidt test for the free line resolvent](free-line-hilbert-schmidt-test.md)
- [Bounded composition preserves the Hilbert–Schmidt class](hilbert-schmidt-bounded-composition.md)
- [Adjoint of a Hilbert–Schmidt operator](../hilbert-schmidt-operators/adjoint-hs-operator.md)
- [A product of two Hilbert–Schmidt operators is trace class](hilbert-schmidt-product-is-trace-class.md)
- [Bounded-factor identity for changing the resolvent point](resolvent-difference-change-of-point.md)

## Expansion

Complete the form-sum part of the trace-class implication in Lemma 6.29 (p. 178). Specify the unbounded spectral-calculus factors, including $|B|^{1/2}$, $\operatorname{sgn}(B)$, and $(A-\gamma I)^{1/2}$ for a self-adjoint perturbation $B$ and an operator $A$ bounded below by $\gamma I$. Verify the relative form bound less than one for multiplication by $q$, justify the closed form sum and its representing operator by KLMN and closed-form representation, and justify the bounded form factors by Lemma 6.28. Use the form-sum resolvent formula in Theorem 6.25, equation (6.44), at a sufficiently negative real common resolvent point $w$ to establish the factorization $R_C(w)-R_A(w)=-K^*MK$, where $C$ is the operator of the form sum and $K=|B|^{1/2}R_A(w)$; justify the bounded inverse in the middle factor $M$. Carry the Hilbert–Schmidt property of the free resolvent multiplied by $|q|^{1/2}$ from the nonreal test point to $w$ using the first resolvent identity and stability under bounded right multiplication.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=263), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, Lemma 9.34 and proof, p. 251; §9.2, free-line kernel (9.32), p. 227, and Lemma 9.12, (9.35), p. 229; §6.5, Lemma 6.29, p. 178. Lemma 6.21, p. 172, states the compact case; its displayed change-of-parameter identity also applies to differences in a two-sided operator ideal.
