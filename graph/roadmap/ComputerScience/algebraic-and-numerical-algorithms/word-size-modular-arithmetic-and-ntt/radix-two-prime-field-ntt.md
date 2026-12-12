# The radix-two FFT computes the prime-field transform

Let $d\ge 0$ be an integer, $n=2^d$, and $p$ a prime with $n\mid p-1$. Choose $r\in\mathbb F_p$ of multiplicative order $n$ and a vector $x\in\mathbb F_p^n$. Run the radix-two FFT with root $r$: at length one it returns the input; at larger lengths it transforms the even and odd entries with root $r^2$ and combines those halves with the Cooley–Tukey butterfly. Its returned vector, in natural frequency order, is the length-$n$ number-theoretic transform $D_r(x)$. In particular, output entry $j$ is

$$
D_r(x)_j = \sum_{i=0}^{n-1}x_i r^{ij},\qquad 0\le j<n.
$$

## Depends on

- [Radix-two fast Fourier transform](../fast-fourier-transform/fft.md)
- [The number-theoretic transform over a prime field](prime-field-ntt.md)

## Proof depends on

- [The FFT of depth zero returns its input](../fast-fourier-transform/fft-ret-zero.md)
- [The FFT split extracts the even-indexed entries](../fast-fourier-transform/fft-split-ret-even.md)
- [The FFT split extracts the odd-indexed entries](../fast-fourier-transform/fft-split-ret-odd.md)
- [Low half of the FFT butterfly recurrence](../fast-fourier-transform/fft-ret-succ-low.md)
- [High half of the FFT butterfly recurrence](../fast-fourier-transform/fft-ret-succ-high.md)

## Sources

- J. M. Pollard, [“The Fast Fourier Transform in a Finite Field”](https://www.jstor.org/stable/2004932), *Mathematics of Computation* 25 (1971), §1, equation (1) and the discussion following equation (3): the FFT computes this transform with powers of the chosen field element.
- Z. Liang and Y. Zhao, [“Number Theoretic Transform and Its Applications in Lattice-based Cryptosystems: A Survey”](https://arxiv.org/pdf/2211.13546v1), Appendix D.1.1, equations (24)–(25): even and odd input subsequences, the squared root for the half-length transforms, and the sum and difference for the two output halves.
