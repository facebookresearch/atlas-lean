# Spectral realization of the order-zero Legendre operator

Let $H=L^2((-1,1),dx;\mathbb C)$ with Lebesgue measure. For $n=0,1,\ldots$, write $P_n=P_n^0$ for the ordinary Legendre polynomial and put $\lambda_n=n(n+1)$. Use the unitary map $U$ from $H$ onto the space $\ell^2(\mathbb N_0;\mathbb C)$ of square-summable sequences given by

$$
(Uf)_n=\left\langle \frac{P_n}{\|P_n\|_H},f\right\rangle_H,
$$

with the inner product linear in the second argument. The **spectral realization** of the finite-energy order-zero problem is the operator $A:D(A)\to H$ defined by

$$
D(A)=\left\{f\in H:\sum_{n=0}^{\infty}\lambda_n^2 |(Uf)_n|^2<\infty\right\},
\qquad
Af=U^{-1}\big((\lambda_n(Uf)_n)_{n\ge 0}\big)\quad(f\in D(A)).
$$

## Depends on

- [Finite-energy Legendre problem](finite-energy-legendre-problem.md)
- [Associated Legendre functions on the interval](associated-legendre-functions-on-the-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Unitary Legendre coordinates](unitary-legendre-coordinates.md): the coefficient map $U$ and its inverse.
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Domain of a countable orthogonal sum of operators](../../../spectral-theory/partial-hilbert-operators/graph-closure-under-orthogonal-decomposition/domain-of-a-countable-orthogonal-sum-of-operators.md): summand $j=n+1$ is a copy of $\mathbb C$ with scalar multiplier $\lambda_n$.

## Proof depends on

- [Legendre polynomial eigenmodes](finite-energy-legendre-polynomial-basis.md): the finite-energy modes and their eigenvalues.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, §10.5, World Scientific (2001), p. 271, eigenbasis formula for the domain and action in the regular problem; Example 10.32, (10.39), p. 272, for the singular Legendre problem and its spectral data.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=101), AMS, Graduate Studies in Mathematics 157 (2014), §2.5, (2.98), p. 89 (not read; unverified); [§10.3, Theorem 10.7, (10.36)–(10.37), p. 263](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=275) (not read; unverified).
