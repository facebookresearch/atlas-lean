# Quantitative eigenvalue and eigenvector convergence rates for graph Laplacians

For $n$ i.i.d. points on a compact $m$-dimensional embedded Riemannian submanifold $M \subset \mathbb{R}^D$, the eigenvalues and eigenspaces of the geometric graph Laplacian converge to those of the weighted Laplace–Beltrami operator at explicit non-asymptotic rates depending only on the intrinsic dimension $m$.

Let $M \subset \mathbb{R}^D$ be a smooth, compact, connected $m$-dimensional Riemannian submanifold without boundary ($m \ge 2$), let $X_1, \dots, X_n$ be i.i.d. samples from a smooth strictly positive density $p \in C^2(M)$, and let $\delta_n = W_\infty(\mu_n, \mu)$ be the $\infty$-Wasserstein transport distance between the empirical measure $\mu_n$ and $d\mu = p\,d\mathrm{vol}_M$ (which satisfies $\delta_n = O((\log n)^{p_m} n^{-1/m})$ with high probability). Under the variational error analysis of García Trillos–Gerlach–Hein–Slepčev (2020), for every fixed eigenvalue index $k \ge 1$, with high probability as $n \to \infty$ and $\delta_n \ll \varepsilon_n \ll 1$,

$$\bigl|\lambda_k^{(n)} - \lambda_k\bigr| \le C_k\left(\varepsilon_n + \frac{\delta_n}{\varepsilon_n}\right), \qquad d_{TL^2}\bigl(u_k^{(n)},\, \mathcal{E}_k\bigr) \le C_k'\left(\sqrt{\varepsilon_n} + \sqrt{\frac{\delta_n}{\varepsilon_n}}\right),$$

where $\mathcal{E}_k$ is the unit sphere of the continuum eigenspace for $\lambda_k$. Optimizing $\varepsilon_n \asymp \delta_n^{1/2}$ yields an eigenvalue error of $O((\log n)^{p_m/2} n^{-1/(2m)})$ via $W_\infty$ coupling, while the refined analysis of Calder–García Trillos (2022) combining pointwise concentration and variational bounds improves the eigenvalue and $L^2$-eigenvector convergence rate to $O(n^{-1/(m+4)})$ (up to logarithmic factors).

## Depends on

- [García Trillos–Slepčev variational spectral convergence of graph Laplacians](garcia-trillos-slepcev-spectral-convergence.md)
- [Belkin–Niyogi pointwise convergence of the Gaussian graph Laplacian](belkin-niyogi-pointwise-convergence.md)

## Proof depends on

- [Gamma-convergence of random geometric graph Dirichlet energies](graph-dirichlet-energy-gamma-convergence.md)
- [García Trillos–Slepčev variational spectral convergence of graph Laplacians](garcia-trillos-slepcev-spectral-convergence.md)

## Expansion

To decompose this frontier quantitative spectral-convergence umbrella into formalizable leaves:
1. Non-asymptotic $\infty$-Wasserstein transport bound $W_\infty(\mu_n, \mu) \le C (\log n)^{p_m} n^{-1/m}$ on a compact $m$-dimensional Riemannian manifold (García Trillos–Slepčev 2015).
2. Discrete-to-continuum interpolation operator $I \colon L^2(\mu_n) \to H^1(M)$ and discretization operator $P \colon L^2(\mu) \to L^2(\mu_n)$ with explicit Dirichlet-energy distortion bounds $E(I u) \le (1 + C(\varepsilon + \delta/\varepsilon)) E_{n,\varepsilon}(u)$ and $E_{n,\varepsilon}(P f) \le (1 + C(\varepsilon + \delta/\varepsilon)) E(f)$.
3. Courant–Fischer min-max comparison translating two-sided energy distortion into eigenvalue error bounds $|\lambda_k^{(n)} - \lambda_k|$.
4. Variational Davis–Kahan eigenspace perturbation lemma yielding $L^2(\mu_n)$ eigenspace error rates and the Calder–García Trillos (2022) concentration refinement to $O(n^{-1/(m+4)})$.

## Sources

- N. García Trillos, M. Gerlach, M. Hein, and D. Slepčev, [Error estimates for spectral convergence of the graph Laplacian on random geometric graphs toward the Laplace–Beltrami operator](https://doi.org/10.1007/s10208-019-09436-w), *Foundations of Computational Mathematics* 20 (2020), 827–887, §2 (Theorems 1–6 in the arXiv version).
- J. Calder and N. García Trillos, [Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs](https://doi.org/10.1016/j.acha.2022.02.004), *Applied and Computational Harmonic Analysis* 60 (2022), 123–175, Theorems 2.4–2.6.
