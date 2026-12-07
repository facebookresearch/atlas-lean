# Generic $4n - 4$ injectivity bound for complex phase retrieval

In complex dimension $n \ge 2$, a generic family of $m \ge 4n - 4$ measurement vectors in $\mathbb{C}^n$ is injective for complex phase retrieval modulo global phase, settling the $4n - 4$ sufficiency conjecture via projective algebraic geometry; the bound $4n - 4$ is sharp whenever $n = 2^k + 1$.

Let $n \ge 2$ and let $m \ge 4n - 4$. Consider the parameter space $(\mathbb{C}^n)^m$ of $m$-tuples $\Phi = (f_1, \dots, f_m)$ of measurement vectors in $\mathbb{C}^n$.

1. **Generic $4n - 4$ sufficiency (Conca–Edidin–Hering–Vinzant).** There exists a nonempty Zariski-open subset (hence dense of full Lebesgue measure) of $(\mathbb{C}^n)^m$ on which every frame $\Phi = (f_1, \dots, f_m)$ does complex phase retrieval: $|\langle x, f_j \rangle| = |\langle y, f_j \rangle|$ for all $j = 1, \dots, m$ implies $x = e^{i\theta} y$ for some $\theta \in \mathbb{R}$.
2. **Sharpness and dimension dependence.** For $n = 2^k + 1$ ($k \ge 0$), no family of fewer than $4n - 4$ vectors in $\mathbb{C}^n$ can do complex phase retrieval (by topological obstruction via Stiefel–Whitney classes of the tautological bundle on $\mathbb{C}\mathbb{P}^{n-1}$). For $n = 4$, however, there exist explicit injective frames of size $m = 11 = 4n - 5$, showing that $4n - 4$ is generically sufficient in every dimension $n \ge 2$ rather than universally necessary for all $n$.

## Expansion

Decomposing this result into self-contained sub-theorems requires: (i) the algebraic characterization that $\Phi$ is injective if and only if no nonzero Hermitian matrix of rank at most $2$ lies in $\ker(\mathcal{A})$ where $\mathcal{A}(H)_j = \langle H f_j, f_j \rangle$; (ii) complexification to the projective variety $Y \subset \mathbb{P}(\mathbb{C}^{n \times n})$ of $n \times n$ matrices of rank at most $2$ (of complex dimension $4n - 5$) and verification that its real locus corresponds to rank-$\le 2$ Hermitian matrices; (iii) computing the cohomology class and non-vanishing degree / ideal membership showing that $m \ge 4n - 4$ generic rank-$1$ linear sections miss the variety of rank-$\le 2$ nonzero Hermitian matrices (improving the elementary dimension-count bound $4n - 2$ of Balan–Casazza–Edidin); and (iv) for sharpness at $n = 2^k + 1$, the embedding obstruction of $\mathbb{C}\mathbb{P}^{n-1}$ into $\mathbb{R}^{m-1}$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Real complement property and the $2n - 1$ injectivity threshold](real-complement-property-characterization.md)

## Proof depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Real complement property and the $2n - 1$ injectivity threshold](real-complement-property-characterization.md)
- [Finite frame](../../hilbert-spaces/frames-in-hilbert-spaces/is-frame.md)

## Sources

- A. Conca, D. Edidin, M. Hering, and C. Vinzant, *An algebraic characterization of injectivity in phase retrieval*, Appl. Comput. Harmon. Anal. 38 (2015), 346–356, Theorem 1.1 and Corollary 2.7, [doi:10.1016/j.acha.2014.06.005](https://doi.org/10.1016/j.acha.2014.06.005).
- R. Balan, P. Casazza, and D. Edidin, *On signal reconstruction without phase*, Appl. Comput. Harmon. Anal. 20 (2006), 345–356, Theorem 3.3, [doi:10.1016/j.acha.2005.07.001](https://doi.org/10.1016/j.acha.2005.07.001).
- T. Heinosaari, L. Mazzarella, and M. M. Wolf, *Quantum tomography under prior information*, Comm. Math. Phys. 318 (2013), 355–374, [doi:10.1007/s00220-013-1671-8](https://doi.org/10.1007/s00220-013-1671-8).
- C. Vinzant, *A small frame and a certificate of its injectivity*, in Proc. 2015 Int. Conf. Sampling Theory and Applications (SampTA), 2015, 197–200, [doi:10.1109/SAMPTA.2015.7148879](https://doi.org/10.1109/SAMPTA.2015.7148879).
