# The number-theoretic transform over a prime field

Let $p$ be prime, let $n$ be a positive divisor of $p-1$, and fix an element $r$ of multiplicative order $n$ in the field $\mathbb F_p$. The length-$n$ number-theoretic transform with root $r$ is the map $D_r:\mathbb F_p^n\to\mathbb F_p^n$ given by

$$
D_r(x)_j=\sum_{i=0}^{n-1}x_i r^{ij},\qquad 0\le j<n.
$$

The forward transform uses positive powers and no scale factor. For $n=1$ it returns the single input entry.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. M. Pollard, [“The Fast Fourier Transform in a Finite Field”](https://www.jstor.org/stable/2004932), *Mathematics of Computation* 25 (1971), §1, equation (1), specialized to a prime field.
