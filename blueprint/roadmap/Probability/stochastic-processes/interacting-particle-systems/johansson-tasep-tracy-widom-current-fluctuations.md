# Johansson's theorem: Tracy–Widom $F_2$ current fluctuations in step-initial TASEP

For TASEP on $\mathbb{Z}$ started from step initial condition ($\eta_0(x) = \mathbf{1}_{\{x \le 0\}}$), the integrated particle current across the origin at time $t$ fluctuates on scale $t^{1/3}$ with limiting GUE Tracy–Widom distribution $F_2$.

Let $(\eta_t)_{t \ge 0}$ be 1D TASEP ($p = 1, q = 0$) started from the deterministic step configuration $\eta_0(x) = 1$ for $x \le 0$ and $\eta_0(x) = 0$ for $x \ge 1$, and let $N_t$ denote the number of particles that have jumped from $0$ to $1$ during $[0, t]$. Then for every $s \in \mathbb{R}$,

$$
\lim_{t \to \infty} \mathbb{P}\left(\frac{N_t - t/4}{-2^{-4/3} t^{1/3}} \le s\right) = F_2(s),
$$

where $F_2(s) = \exp(-\int_s^\infty (x - s)\, q(x)^2\, dx)$ is the GUE Tracy–Widom distribution defined via the Hastings–McLeod solution $q$ of Painlevé II ($q'' = sq + 2q^3$). Equivalently, under the exact bijection between step TASEP and exponential last-passage percolation $G(M, N) = \max_{\pi} \sum_{(i,j)\in\pi} w_{ij}$ with i.i.d. $\operatorname{Exp}(1)$ weights, $N_t \ge m$ iff $G(m, m) \le t$, and $(G(N, N) - 4N) / (2^{4/3} N^{1/3}) \xrightarrow{d} F_2$.

## Depends on

- [Johnstone's Tracy–Widom limit](../../high-dimensional-probability/johnstone-largest-eigenvalue-tracy-widom.md)
- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)

## Proof depends on

- [Johnstone's Tracy–Widom limit](../../high-dimensional-probability/johnstone-largest-eigenvalue-tracy-widom.md)
- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)

## Expansion

Decompose Johansson's theorem into three integrable-probability stages:
1. **TASEP to exponential last-passage percolation bijection:** equate the particle jumping times $T(i, j)$ of particle $i$ to site $j - i$ with the max-plus recursion of directed last-passage percolation.
2. **RSK correspondence and Laguerre orthogonal polynomial ensemble:** prove that $G(N, N)$ has the exact distribution of the largest eigenvalue of the $N \times N$ complex Laguerre (Wishart) ensemble via Robinson–Schensted–Knuth.
3. **Steepest-descent Airy asymptotics:** derive convergence of the rescaled Laguerre determinantal kernel to the Airy kernel, yielding $F_2$.

## Sources

- K. Johansson, *Shape fluctuations and random matrices*, Comm. Math. Phys. 209 (2000), 437–476, Theorem 1.6, [Springer](https://doi.org/10.1007/s002200050027).
- D. Romik, *The Surprising Mathematics of Longest Increasing Subsequences*, IMS Textbooks 4, Cambridge University Press (2015), Chapter 5, [Cambridge University Press](https://doi.org/10.1017/CBO9781139872003).
