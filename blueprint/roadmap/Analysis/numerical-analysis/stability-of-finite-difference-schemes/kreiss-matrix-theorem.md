# Kreiss matrix theorem

Let $A$ be a complex $N \times N$ matrix and $\|\cdot\|$ the operator norm induced by the Euclidean norm on $\mathbb{C}^N$.

1. If $\|A^n\| \le C$ for all $n \ge 0$, then

    $$\|(zI - A)^{-1}\| \le \frac{C}{|z| - 1} \qquad \text{for all } z \in \mathbb{C} \text{ with } |z| > 1 .$$

2. Conversely, if $\|(zI - A)^{-1}\| \le C/(|z| - 1)$ for all $|z| > 1$, then

    $$\|A^n\| \le e\, C \min\{N, n + 1\} \qquad \text{for all } n \ge 0 .$$


Equivalently, in terms of pseudospectra, where the $\varepsilon$-pseudospectrum of $A$ is the set of $z \in \mathbb{C}$ with $\|(zI - A)^{-1}\| \ge 1/\varepsilon$, with the convention $\|(zI - A)^{-1}\| = \infty$ at the eigenvalues, so that it contains the spectrum: $\|A^n\| \le C$ for all $n$ implies $|z| \le 1 + C\varepsilon$ for every $\varepsilon > 0$ and every $z$ in the $\varepsilon$-pseudospectrum of $A$. Since the constants are explicit, the theorem applies uniformly to a family of matrices of one fixed dimension, which makes it a criterion for the stability of finite-difference schemes whose matrices are not normal, where the eigenvalues alone do not decide.

For part 1, when $|z| > 1$ the series $\sum_{n \ge 0} A^n z^{-n-1}$ converges absolutely because $\|A^n\| \le C$; its partial sums $P_m = \sum_{n=0}^{m} A^n z^{-n-1}$ satisfy $(zI - A) P_m = I - A^{m+1} z^{-m-1} \to I$, so it is $(zI - A)^{-1}$, with norm at most $\sum_n C |z|^{-n-1} = C/(|z| - 1)$. The bound $e C (n + 1)$ in part 2 follows from the Cauchy integral $A^n = \frac{1}{2\pi i}\oint z^n (zI - A)^{-1}\, dz$ over the circle of radius $1 + 1/(n+1)$; the bound $e C N$ is due to Spijker and LeVeque–Trefethen.

## Depends on

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): applied to $w \mapsto (I - wA)^{-1}$, whose power-series coefficients $A^n$ are given by Cauchy integrals.

## Related topics

- [Von Neumann stability criterion](von-neumann-stability-criterion.md): the scalar case, where powers and resolvents of a $1 \times 1$ symbol agree.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 4.5, "Resolvents, pseudospectra, and the Kreiss matrix theorem": the definition of pseudospectra and the Kreiss matrix theorem, (4.5.6)–(4.5.9), with the remarks on families of matrices and on the dimension-dependent constant. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
