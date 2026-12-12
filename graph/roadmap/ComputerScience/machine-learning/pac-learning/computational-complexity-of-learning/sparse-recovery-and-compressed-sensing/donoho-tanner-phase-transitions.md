# Donoho-Tanner phase transitions for l1 recovery via polytope neighborliness

When $N/n \to \infty$ but $\log N = o(n)$, Gaussian projections of the cross-polytope keep all $k$-faces for $k$ up to about $n/(2e\log(N/(n\sqrt\pi)))$ and almost all for $k$ up to about $n/(2\log(N/n))$, giving strong and weak thresholds for $\ell_1$ recovery.

Let $A \in \mathbb{R}^{n \times N}$ have i.i.d. Gaussian entries and let $C^N$ be the cross-polytope with vertices $\pm e_i$; $f_\ell(\cdot)$ counts $\ell$-dimensional faces. An $\ell$-face of $C^N$ is the convex hull of $\ell + 1$ signed vertices $\sigma_ie_i$ with distinct $i$, and it survives if its image is a face of $AC^N$. By Donoho's correspondence, $f_\ell(AC^N) = f_\ell(C^N)$ for all $\ell < k$ if and only if every $k$-sparse $x$ is the unique minimizer of $\|u\|_1$ subject to $Au = Ax$, and survival of a typical $(k-1)$-face corresponds to recovery of a typical vector with $k$ nonzeros (a vector with $k$ nonzeros, after normalization, lies in the relative interior of a $(k-1)$-face). Let $\rho^\pm_W(\delta)$ and $\rho^\pm_S(\delta)$ be the weak and strong cross-polytope thresholds of the proportional-growth regime $n/N \to \delta$.

**Theorem (Donoho-Tanner).** (i) As $\delta \to 0$, $\rho^\pm_W(\delta) \sim |2\log\delta|^{-1}$ and $\rho^\pm_S(\delta) \sim |2e\log(\delta\sqrt\pi)|^{-1}$. (ii) Let $(n, N_n)$ satisfy $N_n/n \to \infty$ and $\log N_n = o(n)$, and fix $\epsilon > 0$. If $k_n < (1 - \epsilon)\rho^\pm_W(n/N_n)\,n$ for all large $n$, then $\mathbb{E}f_{k_n}(AC^N) = f_{k_n}(C^N)(1 - o(1))$; if $k_n < (1 - \epsilon)\rho^\pm_S(n/N_n)\,n$ for all large $n$, then with overwhelming probability $f_\ell(AC^N) = f_\ell(C^N)$ for $\ell = 0, \dots, k_n - 1$. Combining (i) and (ii), all vectors with at most $k_n$ nonzeros are recovered when $k_n \le (1-\epsilon)\,n/(2e\log(N_n/(n\sqrt\pi)))$, and typical ones when $k_n \le (1-\epsilon)\,n/(2\log(N_n/n))$, for $n$ large.

## Expansion

The expected number of lost faces is a sum over faces of the probability that the random projection maps the face into the interior of the projected polytope; by integral geometry (the Affentranger-Schneider and Vershik-Sporyshev formula) this is a sum of products of internal and external angles of the cross-polytope. Asymptotic evaluation of these angles gives exponents that change sign at the stated thresholds; a union bound over faces gives the strong statement, and the nonproportional transfer uses $\log N_n = o(n)$ to control remainders. Later convex-geometric descriptions of the same transitions (statistical dimension, Gaussian width) are related context but are not used. A good expansion adds pages for neighborliness and $\ell_1$ recovery, and for the angle-sum formula for random projections of polytopes.

## Depends on

None.

## Proof depends on

None.

## Sources

- David L. Donoho, Jared Tanner, *Counting faces of randomly projected polytopes when the projection radically lowers dimension*, Journal of the American Mathematical Society 22(1) (2009), Theorems 1.4, 1.5 and 1.6. <https://doi.org/10.1090/s0894-0347-08-00600-0>
