# Normalized kernel as a companion evolution entry

**Lemma (Teschl, §3.3, (3.49)–(3.51), Theorem 3.7 proof, and the normalization following (3.57)).** Let $n\ge 1$, let $c_0,\ldots,c_{n-1}\in\mathbb C$, and put $P(z)=z^n+\sum_{j=0}^{n-1}c_jz^j$ and $D=d/dt$. Define the companion matrix $A$ by $(Av)_j=v_{j+1}$ for $1\le j<n$ and $(Av)_n=-\sum_{j=1}^n c_{j-1}v_j$ for $v\in\mathbb C^n$. Let $e_n$ have last coordinate $1$ and all other coordinates zero. If $Y:\mathbb R\to\mathbb C^n$ solves $Y'=AY$ with $Y(0)=e_n$, then $Y_1$ is the unique solution of $P(D)u=0$ with

$$u^{(j)}(0)=0\quad(0\le j<n-1),\qquad u^{(n-1)}(0)=1.$$

Indeed, the first $n-1$ rows give $Y_j=(Y_1)^{(j-1)}$ for $1\le j\le n$. The last row is then $P(D)Y_1=0$, and the initial vector gives the stated derivatives. Conversely, the vector of successive derivatives of any scalar solution with these data satisfies the same homogeneous system with initial value $e_n$, so uniqueness for the system gives uniqueness for the scalar equation. For $n=1$ only the last row and the condition $u(0)=1$ are needed.

## Depends on

- [Characteristic polynomial at the driving exponent](characteristic-polynomial-at-the-driving-exponent.md): notation for the monic scalar operator.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../exists-unique-has-deriv-at-eq-continuous.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=86), AMS Graduate Studies in Mathematics 140, §3.3: (3.49)–(3.51), p. 74, gives the scalar equation, initial derivatives, and companion matrix; the proof of Theorem 3.7, p. 75, identifies the first coordinate as the scalar solution; the paragraph following (3.57), p. 76, specifies the kernel's initial derivatives.
