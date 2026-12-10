# Polarization identity for a real or complex inner product

Let $E$ be a seminormed vector space over $K=\mathbb R$ or $K=\mathbb C$, with a Hermitian form $B$ conjugate-linear in its first argument and linear in its second, satisfying $\|v\|^2=\operatorname{Re}B(v,v)$. Put $j=0$ for $K=\mathbb R$ and $j=i$ for $K=\mathbb C$. For all $x,y\in E$,

$$
B(x,y)=\frac{\|x+y\|^2-\|x-y\|^2+j\bigl(\|x-jy\|^2-\|x+jy\|^2\bigr)}{4}.
$$

## Sources

- [Mathlib, polarization identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean#L545-L550).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=35), 2nd ed., §0.3, p. 23, Theorem 0.23, (0.48); p. 21, (0.36)–(0.37), for the complex positive-definite case with its induced norm.
