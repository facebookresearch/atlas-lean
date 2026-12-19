# Sine quotient for the Dirichlet kernel

For an integer $N\ge 0$, the Dirichlet kernel is the $2\pi$-periodic sum $D_N(t)=\sum_{j=-N}^{N}e^{ijt}$. For every real angle $t$ its value is

$$
D_N(t)=\begin{cases}
\dfrac{\sin((N+\tfrac12)t)}{\sin(t/2)}, & t\notin 2\pi\mathbb Z,\\[4pt]
2N+1, & t\in 2\pi\mathbb Z.
\end{cases}
$$

The second line gives the continuous value at each removable singularity of the quotient. At the opposite point of the circle, $D_N(\pi)=(-1)^N$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Symmetric Fourier partial sums](fourier-partial-sum.md): the kernel sums the same characters as the symmetric partial sum, with coefficient one at each frequency.

## Proof depends on

- [Fourier characters of the circle of length 2π at real points](fourier-coe-two-pi.md): at $t\in2\pi\mathbb Z$ each summand is one; away from these angles the sum has common ratio $e^{it}\ne1$.

## Expansion

Attach the symmetric finite geometric sum and its conversion to a quotient of sines in Kinnunen, §2.8, proof of Lemma 2.45, p. 30.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.8, definition before (2.44), p. 29](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=32) and [Lemma 2.45 and proof, p. 30](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=33) (quotient, periodicity, value and limit at zero, and value at $\pi$). The proof uses [§2.6, (2.40), p. 26](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=29).

## Related topics

- [The Dirichlet kernel has integral one](../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-dirichlet-sum.md)
