# Strong resolvent convergence on subspaces

Let $A$ be self-adjoint on a separable complex Hilbert space $H$, and let $A_n$ be self-adjoint on a closed subspace $H_n$ of $H$. Write $Q_n$ for the orthogonal projection onto $H_n$, and assume $Q_n x\to x$ for every $x\in H$. For an operator $B$ write $R_B(z)=(B-zI)^{-1}$ where the inverse exists as an everywhere-defined bounded operator on its Hilbert space. Write $\sigma(B)$ for the complement of that resolvent set, and put

$$\Sigma=\sigma(A)\cup\bigcup_n\sigma(A_n).$$

Strong resolvent convergence of $A_n$ to $A$ means that for some $z\in\mathbb C\setminus\Sigma$,

$$\|R_{A_n}(z)Q_n x-R_A(z)x\|\longrightarrow0\qquad(x\in H).$$

The same convention puts functions of $A_n$ on the common space: first project the input by $Q_n$, then apply the function of $A_n$ in $H_n$. When $H_n=H$ the projection is the identity.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/bounded-linear-operator.md)
- [A complete subspace has an orthogonal projection](../../../../hilbert-spaces/orthogonality-and-projections/orthogonal-projections/of-complete-space.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=191), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, (6.49) and its subspace convention, p. 179; §2.4, (2.69)–(2.71), p. 83, for the resolvent and its sign; §1.3, standing separability convention, p. 48.
