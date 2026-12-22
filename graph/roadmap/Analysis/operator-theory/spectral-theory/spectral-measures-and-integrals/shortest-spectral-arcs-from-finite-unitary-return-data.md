# Shortest spectral arcs from finite unitary return data

Fix $n\ge1$ and a time step $T>0$. The exact complex data are $c_0=1,c_1,\ldots,c_n$, where $c_j=\langle v,e^{-ijTA}v\rangle$ for a unit vector $v$ and an unknown self-adjoint generator $A$; inner products are linear in the second variable. Neither a band center nor a dimension is prescribed. A *realization* of the data is a pair $(A,v)$ of this kind with these moments; the spectral law of the state is $\langle v,P_A(\cdot)v\rangle$.

Set $c_{-j}=\bar c_j$, $T_k=(c_{j-i})_{0\le i,j\le k}$, and assume $T_n\succ0$. Define the $n\times n$ matrices

$$ B=T_{n-1},\qquad D=(c_{j-i+1})_{0\le i,j<n},\qquad S=B^{-1/2}DB^{-1/2}, $$

and for $|u|=1$

$$\lambda(u)=\lambda_{\min}\big(\operatorname{Re}(\bar u S)\big),\qquad \operatorname{Re}M=(M+M^*)/2,\qquad \lambda_*=\max_{|u|=1}\lambda(u).$$

Then the least width of an interval of energies containing the spectral law of the state, over all realizations of the data, is $2\arccos(\lambda_*)/T$, and it is attained.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](unbounded-self-adjoint-and-trace-class-operators.md): the spectral law $\langle v,P_A(\cdot)v\rangle$ of the state for a possibly unbounded generator, and the moments $c_j$ as integrals of $e^{-ijTE}$ against it.

## Proof depends on

- [Spectrum of the Cayley transform](../cayley-transform/spectrum-cayley-transform.md): Step 6 uses $U=-u(X-iI)(X+iI)^{-1}$, so rotating the Cayley-transform spectrum by $-u$ gives the required spectral arc.

## Expansion

A good expansion links:

- The arc-supported truncated trigonometric moment criterion: for $|u|=1$ and $0<\alpha<\pi$, data with $T_n\succ0$ are the moments $c_0,\dots,c_n$ of a probability measure on the closed arc $\operatorname{Re}(\bar uz)\ge\cos\alpha$ of the unit circle exactly when $\operatorname{Re}(\bar uD)-\cos\alpha\,B\succeq0$.
- Self-adjoint extension of a symmetric partial operator of norm at most $b$ on a finite-dimensional inner product space to a self-adjoint operator of norm at most $b$.
- Lifting a circle law on an arc of length $l<2\pi$ to an energy interval of width $l/T$, and wrapping an energy interval back onto the circle.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for spectral expectations; §5.1, Theorem 5.1(i), printed pp. 145–146, for the unitary evolution.

The main result is derived here.
