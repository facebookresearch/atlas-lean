# Tracy–Widom edge scaling limit for the Gaussian unitary ensemble

For an $N \times N$ normalized GUE matrix $H_N$, the rescaled top eigenvalues $N^{2/3}(\lambda_i - 2)$ converge to the Airy determinantal point process, and the largest eigenvalue satisfies $N^{2/3}(\lambda_{\max}(H_N) - 2) \xrightarrow{d} F_2$.

Let $H_N$ be an $N \times N$ normalized GUE random matrix with ordered eigenvalues $\lambda_1 \le \dots \le \lambda_N$, and let $K_N$ be its Hermite determinantal kernel. Then:

1. **Airy kernel convergence:** uniformly on compact subsets of $\mathbb{R}^2$ (and in trace norm on $(s, \infty)$ for every fixed $s \in \mathbb{R}$),

    $$
    \lim_{N \to \infty} N^{-2/3} K_N\bigl(2 + u N^{-2/3},\; 2 + v N^{-2/3}\bigr) = K_{\mathrm{Ai}}(u, v).
    $$

2. **Tracy–Widom limit law:** for every $s \in \mathbb{R}$,

    $$
    \lim_{N \to \infty} \mathbb{P}\Bigl(N^{2/3}\bigl(\lambda_N(H_N) - 2\bigr) \le s\Bigr) = \det\bigl(I - K_{\mathrm{Ai}} \mathbf{1}_{(s, \infty)}\bigr) = F_2(s).
    $$

The analogous edge rescaling for GOE converges to the orthogonal Tracy–Widom law $F_1$.

## Depends on

- [GUE Hermite determinantal kernel and the Gaudin–Mehta sine-kernel bulk limit](gue-hermite-kernel-and-gaudin-mehta-sine-limit.md)
- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](airy-kernel-and-tracy-widom-f2-distribution.md)
- [Fredholm determinant formula for gap probabilities of determinantal point processes](fredholm-determinant-gap-probability.md)

## Proof depends on

- [GUE Hermite determinantal kernel and the Gaudin–Mehta sine-kernel bulk limit](gue-hermite-kernel-and-gaudin-mehta-sine-limit.md)
- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](airy-kernel-and-tracy-widom-f2-distribution.md)
- [Fredholm determinant formula for gap probabilities of determinantal point processes](fredholm-determinant-gap-probability.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 3, Section 3.1, Theorem 3.1.4 and Section 3.7, Theorem 3.7.2.
- C. A. Tracy and H. Widom, *Level-spacing distributions and the Airy kernel*, Comm. Math. Phys. 159 (1994), 151–174, [Project Euclid](https://projecteuclid.org/euclid.cmp/1104254495).
