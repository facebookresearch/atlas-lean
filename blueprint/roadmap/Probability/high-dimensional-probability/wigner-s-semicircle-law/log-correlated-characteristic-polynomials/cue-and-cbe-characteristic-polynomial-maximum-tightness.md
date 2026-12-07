# Tightness of the centered maximum of the CUE and circular beta-ensemble characteristic polynomial

For Haar-distributed $U_N \in U(N)$ and more generally for the circular $\beta$-ensemble ($\beta > 0$), the centered maximum $\max_{\theta \in [0, 2\pi]} \log|\det(I - e^{-i\theta} U_N)| - \sqrt{\frac{2}{\beta}}\bigl(\log N - \frac{3}{4}\log\log N\bigr)$ is tight as $N \to \infty$.

Fix an inverse temperature $\beta > 0$, and let $e^{i\theta_1}, \dots, e^{i\theta_N}$ be distributed according to the circular $\beta$-ensemble $\mathrm{C}\beta\mathrm{E}_N$ ($N \ge 3$; for $\beta = 2$, the eigenvalues of a Haar-distributed $U_N \in U(N)$). Consider the maximum of the real (or imaginary) part of the log-characteristic polynomial around the unit circle,

$$
M_{N,\beta}^{\mathrm{circ}} := \max_{\theta \in [0, 2\pi]} \log\bigl|\det(I - e^{-i\theta} U_N)\bigr| = \max_{\theta \in [0, 2\pi]} \sum_{j=1}^N \log\bigl|1 - e^{i(\theta_j - \theta)}\bigr|.
$$

Then the sequence of centered maxima

$$
\left(M_{N,\beta}^{\mathrm{circ}} - \sqrt{\frac{2}{\beta}}\left(\log N - \frac{3}{4} \log\log N\right)\right)_{N \ge 3}
$$

is tight as $N \to \infty$; specifically, for $\beta = 2$ (CUE), $\bigl(M_{N,2}^{\mathrm{circ}} - \log N + \frac{3}{4}\log\log N\bigr)_{N \ge 3}$ is tight with upper tail $\mathbb{P}\bigl(M_{N,2}^{\mathrm{circ}} \ge \log N - \frac{3}{4}\log\log N + y\bigr) \le C y e^{-2y}$ for $y \ge 1$ (and analogous tightness holds for the imaginary part $\max_{\theta} \operatorname{Im} \log\det(I - e^{-i\theta} U_N)$).

## Depends on

- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)
- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)
- [Fyodorov–Hiary–Keating maximum conjecture for characteristic polynomials](fyodorov-hiary-keating-maximum-conjecture.md)

## Proof depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)
- [Fisher–Hartwig Toeplitz determinant asymptotics for CUE characteristic polynomials](fisher-hartwig-toeplitz-asymptotics-for-cue-moments.md)
- [Bramson–Aïdékon convergence of the branching random walk extremum](bramson-aidekon-maximum-of-branching-random-walk.md)
- [Modified second-moment and ballot-barrier method for log-correlated maxima](modified-second-moment-barrier-method-for-extrema.md)

## Expansion

Decompose the CUE / $\mathrm{C}\beta\mathrm{E}$ tightness proof into four stages following Paquette–Zeitouni (2018) and Chhaibi–Madaule–Najnudel (2018):

1. **Prüfer-phase branching decomposition:** split $\log \Phi_N^*(e^{i\theta}) = \sum_{k=0}^{N-1} \log(1 - \alpha_k e^{i\Psi_k(\theta)})$ into dyadic blocks $k \in [2^j, 2^{j+1})$ and prove that angles separated by $\gg 2^{-j}$ have nearly orthogonal Prüfer phases at scale $j$.
2. **Continuous-to-discrete reduction:** bound the Bernstein derivative of the degree-$N$ trigonometric polynomial $\det(I - e^{-i\theta} U_N)$ to reduce the continuum maximum over $[0, 2\pi]$ to a discrete mesh of size $O(N \log N)$ with $O(1)$ error.
3. **Barrier upper bound:** couple the dyadic block increments with Gaussian random walks via Skorokhod / KMT or martingale exponential tilting and apply the ballot-barrier first-moment bound to obtain the $y e^{-2y}$ upper tail.
4. **Modified second-moment lower bound:** compute the truncated second moment of barrier-satisfying high points on the mesh (using Fisher–Hartwig asymptotics for CUE or Prüfer phase decoupling for general $\beta > 0$) to establish tightness from below.

## Sources

- R. Chhaibi, T. Madaule, and J. Najnudel, *On the maximum of the $\mathrm{C}\beta\mathrm{E}$ field*, Duke Math. J. 167 (2018), no. 12, 2243–2345, [DOI](https://doi.org/10.1215/00127094-2018-0016), Section 1, Theorem 1.1.
- E. Paquette and O. Zeitouni, *The maximum of the CUE field*, Int. Math. Res. Not. IMRN 2018 (2018), no. 16, 5028–5119, [DOI](https://doi.org/10.1093/imrn/rnx033), Section 1, Theorem 1.1.
- L.-P. Arguin, D. Belius, and P. Bourgade, *Maximum of the characteristic polynomial of random unitary matrices*, Comm. Math. Phys. 349 (2017), no. 2, 703–751, [DOI](https://doi.org/10.1007/s00220-016-2740-6), Theorem 1.1 (subleading $\frac{3}{4}\log\log N$ order).
