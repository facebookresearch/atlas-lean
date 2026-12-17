# Squared residual for the square of a symmetric operator

Let $H_0$ be a nonzero complex inner-product space, not necessarily complete, with inner product conjugate-linear in the first variable and linear in the second, and norm $\|x\|=\sqrt{\langle x,x\rangle}$. Let $A:H_0\to H_0$ be a bounded linear operator that is symmetric, meaning $\langle v,Aw\rangle=\langle Av,w\rangle$ for all $v,w\in H_0$. Set $a=\|A\|$, the operator norm, and write $A^2=A\circ A$ and $I$ for the identity on $H_0$. For every $x\in H_0$ with $\|x\|=1$,

$$\|(A^2-a^2I)x\|^2=\|A^2x\|^2-2a^2\|Ax\|^2+a^4.$$

Compactness is not required for this identity.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=161), American Mathematical Society, Graduate Studies in Mathematics 140 (2012), author-hosted April 2012 preliminary version, §5.2, proof of Theorem 5.5, p. 150.
