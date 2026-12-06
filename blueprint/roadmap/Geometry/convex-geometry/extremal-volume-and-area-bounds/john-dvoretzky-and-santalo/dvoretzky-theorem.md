# Dvoretzky's theorem on almost-Euclidean sections

Every origin-symmetric convex body $K \subset \mathbb{R}^n$ (equivalently every $n$-dimensional real normed space) admits a $k$-dimensional central section with $k \ge c(\varepsilon)\log n$ that is $(1 + \varepsilon)$-isomorphic to a Euclidean ball.

For every $\varepsilon \in (0, 1)$, there exists a positive constant $c(\varepsilon) > 0$ (Milman's proof achieves $c(\varepsilon) = c_0 \varepsilon^2 / \log(1/\varepsilon)$ for an absolute constant $c_0 > 0$) such that for every integer $n \ge 2$ and every $n$-dimensional real normed space $X = (\mathbb{R}^n, \|\cdot\|)$ (equivalently every origin-symmetric compact convex body $K = \{x : \|x\| \le 1\} \subset \mathbb{R}^n$), there exist an integer $k \ge c(\varepsilon) \log n$, a $k$-dimensional linear subspace $E \subseteq \mathbb{R}^n$, and a Euclidean norm $|\cdot|$ on $E$ such that

$$(1 - \varepsilon)|x| \le \|x\| \le (1 + \varepsilon)|x| \qquad \text{for all } x \in E.$$

In particular, the Banach–Mazur distance satisfies $d_{\mathrm{BM}}(E, \ell_2^k) \le (1 + \varepsilon)/(1 - \varepsilon)$. The logarithmic dimension $k = \Theta(\log n)$ is sharp for $X = \ell_\infty^n$ (the $n$-cube $[-1, 1]^n$).

## Depends on

- [John's theorem and Banach–Mazur distance to the Euclidean ball](john-theorem-and-banach-mazur-distance.md)
- [Lévy's spherical isoperimetric and concentration of measure inequality](levy-spherical-concentration-of-measure.md)

## Proof depends on

- [John's theorem and Banach–Mazur distance to the Euclidean ball](john-theorem-and-banach-mazur-distance.md)
- [Lévy's spherical isoperimetric and concentration of measure inequality](levy-spherical-concentration-of-measure.md)

## Expansion

A complete expansion of Milman's concentration proof (1971) should establish:

1. Putting the norm $\|\cdot\|$ in John's position (via John's theorem) so that $n^{-1/2} |x| \le \|x\| \le |x|$ and $b = \max_{x \in S^{n-1}} \|x\| = 1$.
2. Applying the Dvoretzky–Rogers lemma (from the isotropic contact decomposition) to lower-bound the spherical expectation $M = \int_{S^{n-1}} \|x\|\,d\sigma(x) \ge c_2 \sqrt{(\log n)/n}$, yielding the Dvoretzky critical dimension $k^*(K) = n (M / b)^2 \ge c_1 \log n$.
3. Applying Lévy's spherical concentration inequality (or Gaussian concentration via Gordon's min-max / Sudakov–Fernique) on $S^{n-1}$ together with an $\varepsilon$-net argument over $S^{k-1}$ in a random $k$-dimensional subspace $E \in G_{n, k}$ (Haar measure on the Grassmannian).
4. Showing that for $k \le c(\varepsilon) k^*(K)$, a random subspace $E \in G_{n, k}$ satisfies $(1 - \varepsilon) M |x| \le \|x\| \le (1 + \varepsilon) M |x|$ for all $x \in E$ with positive probability.

## Sources

- A. Dvoretzky, *Some results on convex bodies and Banach spaces*, in *Proc. Internat. Sympos. Linear Spaces (Jerusalem, 1960)*, Jerusalem Academic Press / Pergamon, 1961, 123–160.
- V. D. Milman, [*A new proof of A. Dvoretzky's theorem on cross-sections of convex bodies*](https://doi.org/10.1007/BF01086740), Funct. Anal. Appl. 5 (1971), 288–295.
- S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, [*Asymptotic Geometric Analysis, Part I*](https://doi.org/10.1090/surv/202), AMS, 2015, Ch. 5, §5.3, Theorem 5.3.1, pp. 176–182.
