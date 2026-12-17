# Generic $4n - 4$ injectivity bound for complex phase retrieval

In complex dimension $n \ge 2$, a generic family of $m \ge 4n - 4$ measurement vectors in $\mathbb{C}^n$ is injective for complex phase retrieval modulo global phase, settling the $4n - 4$ sufficiency conjecture via projective algebraic geometry; the bound $4n - 4$ is sharp whenever $n = 2^k + 1$.

Let $n \ge 2$ and let $m \ge 4n - 4$. Consider the parameter space $(\mathbb{C}^n)^m$ of $m$-tuples $\Phi = (f_1, \dots, f_m)$ of measurement vectors in $\mathbb{C}^n$.

1. **Generic $4n - 4$ sufficiency (Conca–Edidin–Hering–Vinzant).** Identifying $(\mathbb{C}^n)^m \cong \mathbb{C}^{n \times m}$ with $(\mathbb{R}^{n \times m})^2$, there exists a nonempty Zariski-open subset of $(\mathbb{R}^{n \times m})^2$ (hence open and dense in the Euclidean topology, of full Lebesgue measure) on which every frame $\Phi = (f_1, \dots, f_m)$ does complex phase retrieval: $|\langle x, f_j \rangle| = |\langle y, f_j \rangle|$ for all $j = 1, \dots, m$ implies $x = e^{i\theta} y$ for some $\theta \in \mathbb{R}$.
2. **Sharpness and dimension dependence.** For $n = 2^k + 1$ ($k \ge 0$), no family of fewer than $4n - 4$ vectors in $\mathbb{C}^n$ can do complex phase retrieval (Conca–Edidin–Hering–Vinzant, Proposition 5.4, by an algebro-geometric argument: the variety of $n \times n$ matrices of rank at most $2$ has odd degree when $n = 2^k + 1$; the topological bound of Heinosaari–Mazzarella–Wolf gives only $m \le 4n - 6$ here). For $n = 4$, however, there exist explicit injective frames of size $m = 11 = 4n - 5$, showing that $4n - 4$ is generically sufficient in every dimension $n \ge 2$ rather than universally necessary for all $n$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Real complement property and the $2n - 1$ injectivity threshold](real-complement-property-characterization.md)

## Proof depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Real complement property and the $2n - 1$ injectivity threshold](real-complement-property-characterization.md)
- [Finite frame](../../hilbert-spaces/frames-and-riesz-bases/frames-in-hilbert-spaces/is-frame.md)

## Sources

- A. Conca, D. Edidin, M. Hering, and C. Vinzant, *An algebraic characterization of injectivity in phase retrieval*, Appl. Comput. Harmon. Anal. 38 (2015), 346–356, Theorem 1.1 and Corollary 2.7, [doi:10.1016/j.acha.2014.06.005](https://doi.org/10.1016/j.acha.2014.06.005).
- R. Balan, P. Casazza, and D. Edidin, *On signal reconstruction without phase*, Appl. Comput. Harmon. Anal. 20 (2006), 345–356, Theorem 3.3, [doi:10.1016/j.acha.2005.07.001](https://doi.org/10.1016/j.acha.2005.07.001).
- T. Heinosaari, L. Mazzarella, and M. M. Wolf, *Quantum tomography under prior information*, Comm. Math. Phys. 318 (2013), 355–374, [doi:10.1007/s00220-013-1671-8](https://doi.org/10.1007/s00220-013-1671-8).
- C. Vinzant, *A small frame and a certificate of its injectivity*, in Proc. 2015 Int. Conf. Sampling Theory and Applications (SampTA), 2015, 197–200, [doi:10.1109/SAMPTA.2015.7148879](https://doi.org/10.1109/SAMPTA.2015.7148879).
