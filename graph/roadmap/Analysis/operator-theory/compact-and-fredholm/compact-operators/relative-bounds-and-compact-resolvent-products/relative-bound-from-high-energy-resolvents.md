# Relative bound from resolvents at large parameters

Let $A$ be self-adjoint on a separable complex Hilbert space and let $B$ be bounded relative to $A$, with relative operator bound $a_*$. Write $R_A(z)=(A-zI)^{-1}$. Either imaginary ray gives the same limit of operator norms:

$$a_*=\lim_{t\to+\infty}\|BR_A(it)\|=\lim_{t\to+\infty}\|BR_A(-it)\|.$$

If $A$ is bounded below, the negative real ray also gives $a_*=\lim_{t\to+\infty}\|BR_A(-t)\|$, with $-t$ below the lower bound for sufficiently large $t$.

## Depends on

- [Relative operator bound](relative-operator-bound.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../../spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): the norm estimates on the imaginary rays use $|s/(s\mp it)|\le1$ and $|1/(s\mp it)|\le 1/t$ for real spectral values $s$.
- [The operator norm is submultiplicative](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): estimate the resolvent-applied vector in the two terms of the relative bound.
- [Domain and resolvent tests for relative boundedness](domain-and-resolvent-tests-for-relative-boundedness.md): the estimate of the relative bound by each resolvent-product norm is the lower inequality; it follows directly by applying the bounded composite to $(A-zI)u$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=170), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.1, Lemma 6.3, (6.2)–(6.3) and its proof, p. 158; §2.4, (2.69)–(2.71), p. 83.
