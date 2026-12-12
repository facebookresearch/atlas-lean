# Geometric bound for the Frobenius coefficients

Let $zp(z)=\sum_{k\ge0}p_kz^k$ and $z^2q(z)=\sum_{k\ge0}q_kz^k$ converge for $|z|<\rho$, and let $\alpha_1,\alpha_2$ be the [characteristic exponents](../indicial-equation-and-characteristic-exponents.md) of $y''+py'+qy=0$ at $0$, with $\operatorname{Re}\alpha_1\ge\operatorname{Re}\alpha_2$. Put $h_0=1$ and, for $j\ge1$,

$$
h_j=\frac{-1}{(\alpha_1-\alpha_2+j)\,j}\sum_{k=1}^{j}\bigl((\alpha_1+j-k)p_k+q_k\bigr)h_{j-k},
$$

where the denominator is nonzero because $\operatorname{Re}(\alpha_1-\alpha_2)\ge0$ and $j\ge1$. Then for every $0<R<\rho$ there is $C>0$ with $|h_j|R^j\le C$ for every $j\ge0$. In particular the series $\sum_j h_jz^j$ converges for $|z|<\rho$.

## Depends on

- [Indicial equation and characteristic exponents of a second-order equation](../indicial-equation-and-characteristic-exponents.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.2, the recursion (4.39), p. 118, and the proof of Theorem 4.5, p. 120 (the induction bounding $|h_j|R^j$).
