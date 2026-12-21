# Guaranteed distance decoding problem

**Guaranteed distance decoding problem** $\mathrm{GDD}^{\phi}_\gamma$. Let $\gamma \ge 1$ be
a real number, let $\phi$ be a lattice function, here any real-valued function on the
$\mathbb{Z}$-submodules of $\mathbb{R}^n$, and let $b$ be a basis of $\mathbb{R}^n$, with the
Euclidean norm, generating the lattice $L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$. A vector
$v \in \mathbb{R}^n$ is an acceptable output of $\mathrm{GDD}^{\phi}_\gamma$ on the input $b$ and
the target $t \in \mathbb{R}^n$ exactly when

$$v \in L, \qquad \operatorname{dist}(v, t) = \|v - t\| \le \gamma\,\phi(L).$$

The hypothesis $\gamma \ge 1$ is a convention of this page: the conditions above do not involve
it.

## Sources

- D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian Measures*, SIAM Journal on Computing 37(1), 2007, Definition 2.7 (numbered as in the authors' version of December 14, 2005).
