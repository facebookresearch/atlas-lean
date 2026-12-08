# Meromorphic continuation of the three-dimensional Epstein zeta function

Let $\Lambda\subset\mathbb R^3$ be a Bravais lattice of covolume one. With $|p|$ the Euclidean norm and $|p|^{-s}=\exp(-s\log|p|)$ for $p\ne0$, the series

$$
Z_\Lambda(s)=\frac12\sum_{p\in\Lambda\setminus\{0\}} |p|^{-s}
$$

converges absolutely for $\operatorname{Re}s>3$. It extends to a meromorphic function of $s$ on $\mathbb C$, holomorphic off a simple pole at $s=3$ and unique on $\mathbb C\setminus\{3\}$. In particular, $Z_\Lambda(1)$ is a value of the continuation, not a value of the original series.

## Expansion

Statement prerequisites:

- [Bravais lattice](../part-02/bravais-lattices-and-lattice-relabeling/bravais-lattice.md)

Proof prerequisites:

- [Poisson summation](../../../Analysis/harmonic-analysis/fourier-series/poisson-summation-formula.md), the one-dimensional summation step in the Gaussian theta transformation after writing $\Lambda=A\mathbb Z^3$.
- The Mellin representation of the Gaussian sum and its split at $1$, which continues the integral after subtracting the constant terms.

## Sources

- Xavier Blanc and Mathieu Lewin, *The crystallization conjecture: a review*, EMS Surv. Math. Sci. **2** (2015), 255–306, §2.5, equations (26), (29), and (32)–(34), <https://doi.org/10.4171/EMSS/13>.
