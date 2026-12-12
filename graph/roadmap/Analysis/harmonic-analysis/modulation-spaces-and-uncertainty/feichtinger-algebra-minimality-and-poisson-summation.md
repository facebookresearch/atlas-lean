# Minimality and Poisson summation in Feichtinger's algebra

Feichtinger's algebra $S_0(\mathbb{R}^d)$ is the smallest nontrivial Banach space that is isometrically invariant under all time-frequency shifts, contains the Schwartz space densely, and supports the Poisson summation formula unconditionally on every full-rank lattice.

Let $d \ge 1$.

1. **Minimality.** Let $B$ be a Banach space embedded continuously into $\mathcal{S}'(\mathbb{R}^d)$ that contains a nonzero element $g \in S_0(\mathbb{R}^d)$ and satisfies $\|\pi(z) f\|_B = \|f\|_B$ for all $f \in B$ and $z \in \mathbb{R}^{2d}$. Then $S_0(\mathbb{R}^d) \subseteq B$ with continuous embedding $\|f\|_B \le C \|f\|_{S_0}$ for a constant $C > 0$ depending on $g$.

2. **Schwartz density.** The Schwartz space $\mathcal{S}(\mathbb{R}^d)$ is continuously and densely embedded in $S_0(\mathbb{R}^d)$.

3. **Unconditional Poisson summation.** Let $\Lambda = A \mathbb{Z}^d$ be any full-rank lattice in $\mathbb{R}^d$ ($A \in \mathrm{GL}_d(\mathbb{R})$) with covolume $|\Lambda| = |\det A| > 0$ and dual lattice $\Lambda^\perp = (A^T)^{-1} \mathbb{Z}^d$. For every $f \in S_0(\mathbb{R}^d)$ (taking its unique continuous representative) and every $x \in \mathbb{R}^d$, both series converge absolutely and satisfy

$$
\sum_{\lambda \in \Lambda} f(x + \lambda) = |\Lambda|^{-1} \sum_{\lambda^\perp \in \Lambda^\perp} \hat{f}(\lambda^\perp)\,e^{2\pi i \langle x, \lambda^\perp \rangle}.
$$

## Depends on

- [Feichtinger algebra](feichtinger-algebra.md)
- [Poisson summation formula in Euclidean space](../fourier-series/tsum-eq-tsum-fourier-euclidean-space.md)
- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)

## Proof depends on

- [Feichtinger algebra](feichtinger-algebra.md)
- [STFT inversion formula and reproducing-kernel range](../time-frequency-representations/stft-inversion-and-reproducing-kernel.md)
- [Poisson summation formula in Euclidean space](../fourier-series/tsum-eq-tsum-fourier-euclidean-space.md)

## Sources

- H. G. Feichtinger, *On a new Segal algebra*, Monatsh. Math. 92 (1981), 269–289, Theorems 1 and 7, [doi:10.1007/BF01320058](https://doi.org/10.1007/BF01320058).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 12, §12.1, Theorem 12.1.9 and Corollary 12.1.10, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
