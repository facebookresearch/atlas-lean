# Learning juntas in time n^{ωk/(ω+1)}

Mossel, O'Donnell and Servedio gave the first algorithm learning k-juntas under the uniform distribution in time noticeably below n to the k, by combining Fourier sampling with solving linear systems over the two-element field.

**Theorem (Mossel–O'Donnell–Servedio, 2004).** Let $0 \le k \le n$ and let $f : \{0,1\}^n \to \{0,1\}$ depend on at most $k$ of its variables (a $k$-junta). There is an algorithm that, given $n$, $k$, $0 < \delta < 1$ and i.i.d. uniformly random labeled examples $(x, f(x))$, outputs with probability at least $1 - \delta$ the set of relevant variables of $f$ and the truth table of $f$ on them, in time $n^{\omega k/(\omega + 1)}\cdot\mathrm{poly}(n, 2^k, \log(1/\delta))$, where $\omega < 2.376$ is an exponent of matrix multiplication; in particular in time $n^{0.704k}\cdot\mathrm{poly}(n, 2^k, \log(1/\delta))$.

## Expansion

Write $f$ in the Fourier basis $\chi_S(x) = (-1)^{\sum_{i \in S}x_i}$ of $\pm1$-valued functions after mapping $f$ to $F = (-1)^f$. A structural lemma states that for every nonconstant $k$-junta $F$, at least one of the following holds for a threshold $1 \le t \le k$: some nonempty set $S$ with $|S| \le t$ has $\hat F(S) \ne 0$, or the restriction obtained by fixing variables has $\mathbb{F}_2$-degree at most $k - t$ (a function with no nonzero Fourier coefficient of size $1, \ldots, t$ is $\mathbb{F}_2$-close to low degree). In the first case, estimating all coefficients of size at most $t$ in time $n^{t}\mathrm{poly}(2^k)$ reveals a relevant variable (every nonzero coefficient on a nonempty $S$ consists of relevant variables; the empty coefficient is never used). In the second case, learning a polynomial of $\mathbb{F}_2$-degree $k - t$ reduces to solving a linear system over $\mathbb{F}_2$ in $n^{k-t}$ unknowns, in time $n^{\omega(k-t)}$. Balancing $t = \omega k/(\omega+1)$, finding all relevant variables one at a time by restriction, and amplifying confidence by repetition gives the bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Fourier expansion of $\pm1$-valued functions and estimation of low-degree coefficients from uniform samples.
- The structural dichotomy between nonzero low-order nonempty Fourier coefficients and low $\mathbb{F}_2$-degree.
- Learning $\mathbb{F}_2$-polynomials of bounded degree by Gaussian elimination.

## Depends on

- [The low-degree algorithm as a statistical query learner](../statistical-query-dimension/low-degree-algorithm-statistical-queries.md)

## Proof depends on

- [The low-degree algorithm as a statistical query learner](../statistical-query-dimension/low-degree-algorithm-statistical-queries.md)
- [Parities are not learnable from statistical queries](../statistical-query-dimension/parities-not-sq-learnable.md)

## Sources

- E. Mossel, R. O'Donnell and R. A. Servedio, "Learning functions of k relevant variables", Journal of Computer and System Sciences 69(3) (2004), 421–434, [doi:10.1016/j.jcss.2004.04.002](https://doi.org/10.1016/j.jcss.2004.04.002) (main theorem on learning juntas).
