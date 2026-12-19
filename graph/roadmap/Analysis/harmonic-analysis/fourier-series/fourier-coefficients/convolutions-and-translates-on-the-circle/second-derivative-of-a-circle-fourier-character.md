# Second derivative of a circle Fourier character

Let $P>0$ and $n\in\mathbb Z$. Write the $n$-th character of period $P$ as
$X_n(x)=\exp(2\pi i n x/P)$. On one period it satisfies

$$
X_n''(x)=-\left(\frac{2\pi n}{P}\right)^2 X_n(x)\quad(0<x<P),
\qquad X_n(0)=X_n(P),\qquad X_n'(0)=X_n'(P).
$$

## Depends on

- [Partial Fourier sums](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/partial-fourier-sum.md): the characters of period $P$.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): put $b=2\pi i n/P$. Along the real axis the two derivatives of $e^{bx}$ are $be^{bx}$ and $b^2e^{bx}$. Since $e^{bP}=1$, the value and first derivative agree at the endpoints, also for $n=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=143), APM346, PDF snapshot of June 7, 2021, §4.2.1, Example 4.2.4, printed p. 133: (4.2.13)–(4.2.14) give the differential equation and both endpoint conditions; (4.2.19)–(4.2.20) give the integer-indexed complex eigenfunctions and eigenvalues. The calculation continues on p. 134.
