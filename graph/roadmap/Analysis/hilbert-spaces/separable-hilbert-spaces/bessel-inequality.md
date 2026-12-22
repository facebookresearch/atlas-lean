# Bessel's inequality

Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and let $E$ be a vector space over $\mathbb{K}$ with an inner product $\langle \cdot, \cdot \rangle$, conjugate-linear in the first argument, or more generally with a positive semidefinite Hermitian form. Write $\|v\| = \sqrt{\langle v, v \rangle}$. Let $(v_i)_{i \in \iota}$ be an orthonormal family in $E$, indexed by an arbitrary set $\iota$, and let $x \in E$. Then

$$
\sum_{i \in \iota} |\langle v_i, x \rangle|^2 \le \|x\|^2 .
$$

Here the left-hand side is the sum of a family of nonnegative real numbers, the limit of its finite partial sums along the finite subsets of $\iota$ ordered by inclusion, with the convention that it is $0$ when the family is not summable.

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, §1.1, (1.11), p. 45 (finite orthonormal sets), and §1.2, pp. 46–47 (arbitrary orthonormal sets).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Orthonormal.tsum_inner_products_le`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Orthonormal.lean#L459-L463.
