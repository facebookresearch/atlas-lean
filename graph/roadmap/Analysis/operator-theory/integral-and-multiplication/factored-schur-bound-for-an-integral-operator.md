# Factored Schur bound for an integral operator

Let $(X,\mu)$ and $(Y,\nu)$ be $\sigma$-finite measure spaces, and let $1\le p\le\infty$ with $1/p+1/q=1$ (using $1/\infty=0$). Suppose the jointly measurable complex kernel $K$ has a majorant $|K(x,y)|\le A(x,y)B(x,y)$ for every $x,y$, with nonnegative jointly measurable factors $A,B:X\times Y\to[0,\infty)$. Assume there are finite constants $C_A,C_B\ge0$ such that

$$\|A(x,\cdot)\|_{L^q(\nu)}\le C_A\quad\text{for }\mu\text{-almost every }x,\qquad \|B(\cdot,y)\|_{L^p(\mu)}\le C_B\quad\text{for }\nu\text{-almost every }y.$$

For $f\in L^p(Y,\nu)$ the formula $(Tf)(x)=\int_Y K(x,y)f(y)\,d\nu(y)$ converges absolutely for almost every $x$ and defines a bounded complex-linear operator $L^p(Y,\nu)\to L^p(X,\mu)$ with $\|T\|\le C_AC_B$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=46), 2nd ed., AMS Graduate Studies in Mathematics 157, §0.6, Lemma 0.36, (0.74)–(0.75), p. 34, with the σ-finite setting on p. 30. The proof on p. 34 treats the strictly intermediate exponents; both endpoints belong to the stated criterion, and their proof is posed as an exercise there.
