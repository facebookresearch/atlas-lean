# Inversion of the prime-field number-theoretic transform

Let $p$ be prime, let $n$ be a positive divisor of $p-1$, and choose $r\in\mathbb F_p$ of order $n$. If $y=D_r(x)$ is the length-$n$ transform of $x\in\mathbb F_p^n$, with $y_j=\sum_{i=0}^{n-1}x_i r^{ij}$, then for every $0\le i<n$,

$$
x_i=n^{-1}D_{r^{-1}}(y)_i=n^{-1}\sum_{j=0}^{n-1}y_j r^{-ij}.
$$

The factor $n^{-1}$ is the inverse of $n$ in $\mathbb F_p$; it is applied once, not in the forward transform.

## Depends on

- [The number-theoretic transform over a prime field](prime-field-ntt.md)

## Proof depends on

- [Orthogonality of powers of a finite-field root of unity](finite-field-root-orthogonality.md)

## Sources

- J. M. Pollard, [“The Fast Fourier Transform in a Finite Field”](https://www.jstor.org/stable/2004932), *Mathematics of Computation* 25 (1971), §1, equations (1)–(3); §2, application of equation (8) to inversion.
