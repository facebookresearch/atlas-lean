# Orthonormal family

Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and let $E$ be a vector space over $\mathbb{K}$ with an inner product $\langle \cdot, \cdot \rangle$, conjugate-linear in the first argument, or more generally with a positive semidefinite Hermitian form, for which $\langle v, v \rangle = 0$ may also hold for some $v \neq 0$. Write $\|v\| = \sqrt{\langle v, v \rangle}$. A family $(v_i)_{i \in \iota}$ of vectors of $E$, indexed by an arbitrary set $\iota$, is *orthonormal* if $\|v_i\| = 1$ for every $i \in \iota$ and $\langle v_i, v_j \rangle = 0$ for all $i, j \in \iota$ with $i \neq j$. The empty family is orthonormal.

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, §1.1, p. 44 (orthonormal sets).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Orthonormal`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Orthonormal.lean#L50-L52.
