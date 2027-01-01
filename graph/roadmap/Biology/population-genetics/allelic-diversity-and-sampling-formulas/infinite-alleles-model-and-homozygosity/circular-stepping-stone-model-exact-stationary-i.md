# Stationary identity by descent in the circular stepping-stone model

Let $D$ and $N$ be positive integers. Each deme on the cycle $\mathbb Z/D\mathbb Z$ has $2N$ gene copies.
In each generation, a copy mutates to a new allele with probability $u$, where $0 < u < 1$.
Otherwise it copies a uniformly chosen gene from the deme at offset $\xi$, where

$$\mathbb P(\xi = 0) = 1 - m, \qquad \mathbb P(\xi = 1) = \mathbb P(\xi = -1) = m/2, \qquad 0 \le m \le 1.$$

The choices are independent for distinct copies. Reduce the offsets modulo $D$: the two neighbours coincide for $D = 2$, and all offsets coincide for $D = 1$.
Let $P_2$ be the law on the cycle of $\xi_1 - \xi_2$ for two independent draws.

For two distinct gene copies sampled uniformly from demes at offset $k$, let $f(k)$ be the probability of identity by descent:
their ancestral lines meet before either encounters a mutation. Assume this probability depends only on the offset.
With $q = (1 - u)^2$, the update from one generation to the next is

$$(Tf)(k) = q \left[\sum_{j \in \mathbb Z/D\mathbb Z} P_2(j - k) f(j) + P_2(-k)\,\frac{1 - f(0)}{2N}\right].$$

The affine map $T$ on real-valued functions on the cycle is a contraction with constant $q$ in the sup norm.
It has a unique fixed point $\varphi$, and the iterates converge to $\varphi$ from every start.
For $c = q/(2N)$, put

$$\chi_j = \bigl(1 - m + m\cos(2\pi j/D)\bigr)^2, \qquad
S_k = \frac1D \sum_{j=0}^{D-1} \frac{\chi_j \cos(2\pi jk/D)}{1 - q\chi_j}.$$

The stationary probabilities are

$$\varphi(0) = \frac{c S_0}{1 + c S_0}, \qquad \varphi(k) = (1 - \varphi(0))\, c\, S_k .$$

For $D = 1$ this is the [infinite-alleles equilibrium homozygosity](eq-homozygosity.md) with $2N$ copies; for $m = 0$, $\varphi(k) = 0$ for $k \ne 0$.

## Depends on

- [Homozygosity recursion in the infinite-alleles model](homozygosity-step.md)
- [Equilibrium homozygosity in the infinite-alleles model](eq-homozygosity.md)
- [Contracting map](../../../../Analysis/fixed-point-theory/banach-contraction-principle/contracting-with.md)

## Proof depends on

- [Existence of a fixed point for a contraction](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Uniqueness of the fixed point](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)
- [Convergence of iterates to the fixed point](../../../../Analysis/fixed-point-theory/banach-contraction-principle/tendsto-iterate-fixed-point.md)
- [Convolution theorem for the discrete Fourier transform](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/inv-dft-mul-dft.md)
- [Fourier inversion on a finite abelian group](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md)

## Sources

- F. den Hollander and G. Pederzani, *Multi-colony Wright–Fisher with seed-bank*, Indagationes Mathematicae 28 (2017), 637–669, read in arXiv:1610.01911v1:
  §§3.1–3.2 (migration and mutation), Proposition 3.1, (3.12)–(3.14) (recursion and convergence), Remark 3.5 (general migration kernels),
  §4.1, (4.1)–(4.2) and Theorem 4.1, and §4.4, (4.35) (stationary probabilities for two active individuals without seed-bank exchange).
  The cycle has dimension one and length $D$; the authors' active population size is $2N$, their mutation probability is $u$ and their migration probability is $m$.
- M. Kimura and G. H. Weiss, "The stepping stone model of population structure and the decrease of genetic correlation with distance", Genetics 49 (1964), 561–576, <https://doi.org/10.1093/genetics/49.4.561>.
