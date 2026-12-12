# Hallgren: Pell's equation and the principal ideal problem in quantum polynomial time

Hallgren gave a bounded-error quantum algorithm that computes the regulator of a real quadratic number field, and hence solves Pell's equation in compact form, in time polynomial in the logarithm of the discriminant, and that solves the principal ideal problem in the same time.

**Theorem (Hallgren, 2002/2007).** Let $d > 1$ be a squarefree integer, let $K = \mathbb{Q}(\sqrt{d})$ with ring of integers $\mathcal{O}_K$, unit group $\mathcal{O}_K^{\times} = \{\pm \varepsilon^k : k \in \mathbb{Z}\}$ with fundamental unit $\varepsilon > 1$, and regulator $R = \ln \varepsilon$. There is a quantum algorithm that, on input $d$, runs in time polynomial in $\log d$ and with probability at least $2/3$ outputs the integer closest to $R$ (more generally an approximation of $R$ to within $2^{-m}$, in time polynomial in $\log d$ and $m$). Consequently a compact representation of the fundamental solution $(x_0, y_0)$ of Pell's equation $x^2 - d y^2 = 1$, whose size is polynomial in $\log d$ although $\log x_0$ can be as large as about $\sqrt{d}$, can be computed in quantum polynomial time. Moreover, given an invertible ideal $I$ of $\mathcal{O}_K$, deciding whether $I$ is principal, and if so computing a compact representation of a generator, is possible in time polynomial in $\log d$ and the size of $I$.

## Expansion

The proof reduces regulator computation to finding the period of a function on the real line: the map sending $t \in \mathbb{R}$ to a reduced ideal close to the infrastructure point at distance $t$ is periodic with irrational period $R$. One discretizes $t$, shows that the discretized function is "weakly periodic" with errors confined to a negligible set of points, and adapts quantum Fourier sampling over $\mathbb{Z}_N$ with $N$ much larger than $R$ to recover a good rational approximation of $R$ by continued fractions. The principal ideal problem is handled by a two-dimensional variant that finds the distance of $I$ from $\mathcal{O}_K$ in the infrastructure.

Key unstated prerequisites needed before this node is ready for formalization:

- Real quadratic fields, fundamental units, regulator, and the infrastructure of reduced principal ideals with Shanks' distance function.
- Compact representations of algebraic numbers and the polynomial bound on their size.
- Fourier sampling for functions with irrational period and its continued-fraction analysis.

## Depends on

- [Simon's algorithm](../../simon-s-algorithm.md)
- [Quantum phase estimation](../../quantum-phase-estimation.md)

## Proof depends on

- [Simon's algorithm](../../simon-s-algorithm.md)
- [Quantum phase estimation](../../quantum-phase-estimation.md)

## Sources

- S. Hallgren, “Polynomial-time quantum algorithms for Pell's equation and the principal ideal problem”, *Journal of the ACM* 54(1) (2007), 1–19, [doi:10.1145/1206035.1206039](https://doi.org/10.1145/1206035.1206039) (main results as stated in Section 1).
