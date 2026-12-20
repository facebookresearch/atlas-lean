# Positive-definite real or complex inner product

Let $V$ be a vector space over $K=\mathbb R$ or $K=\mathbb C$. A positive-definite inner product is a map $B:V\times V\to K$ with the following properties:

- $B(x+x',y)=B(x,y)+B(x',y)$ and $B(cx,y)=\overline c\,B(x,y)$ for all $x,x',y\in V$ and $c\in K$.
- $B(y,x)=\overline{B(x,y)}$ for all $x,y\in V$.
- $\operatorname{Re} B(x,x)\ge 0$ for every $x$, and $B(x,x)=0$ implies $x=0$.

Over $\mathbb R$, conjugation and real part are the identity. No choice of norm on $V$ is part of these data.

## Sources

- [Mathlib, positive-definite inner-product data](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Defs.lean#L139-L158).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=33), 2nd ed., §0.3, p. 21, (0.36) and the conditions preceding (0.37), for the complex case.
