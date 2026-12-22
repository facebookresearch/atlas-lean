# Characteristic polynomial at the driving exponent

Fix $n\ge1$ and real or complex constants $c_0,\ldots,c_{n-1}$. Write $D=d/dt$ for differentiation in real time. The characteristic polynomial for the monic scalar equation

$$x^{(n)}+\sum_{j=0}^{n-1}c_jx^{(j)}=g$$

is $P(z)=z^n+\sum_{j=0}^{n-1}c_jz^j$. Thus $P(D)x$ denotes the left side, with $x^{(0)}=x$. For a driving term $p(t)e^{\beta t}$, the multiplicity $a$ at its exponent $\beta\in\mathbb C$ is the integer such that $P(z)=(z-\beta)^a R(z)$ and $R(\beta)\ne0$. In particular $a=0$ means $P(\beta)\ne0$.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Exp Solution](../../../stability-and-bifurcation/stability-of-linear-systems/instability-of-linear-delay-equations/exp-solution.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=85), AMS Graduate Studies in Mathematics 140, §3.3, p. 74, (3.49)–(3.53); p. 75, (3.56); p. 76, driving exponent in Lemma 3.8.
