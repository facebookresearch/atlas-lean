# Zador's asymptotic quantization theorem

For an absolutely continuous probability distribution on $\mathbb{R}^d$ with density $\rho$ and finite $(2 + \delta)$-moment, the optimal $k$-point $L^2$ quantization energy $e_k^2(\rho)$ scales as $Q_2(d)\, k^{-2/d} \|\rho\|_{L^{d/(d+2)}}$, where $Q_2(d) > 0$ is a universal geometric constant depending only on the dimension $d$.

Let $d \ge 1$, let $P$ be a Borel probability measure on $\mathbb{R}^d$ with Lebesgue density $\rho$ ($\int_{\mathbb{R}^d} \rho(y)\,dy = 1$), and suppose there exists $\delta > 0$ such that

$$
\int_{\mathbb{R}^d} |y|^{2 + \delta}\, \rho(y)\,dy < \infty.
$$

For each $k \ge 1$, let

$$
e_k^2(\rho) = \inf_{Z \in (\mathbb{R}^d)^k} \int_{\mathbb{R}^d} \rho(y) \min_{1 \le i \le k} |y - z_i|^2\,dy
$$

denote the minimal $k$-point $L^2$ quantization energy. Then there exists a finite universal constant $Q_2(d) \in (0, \infty)$, depending only on the dimension $d$ (with $Q_2(1) = \frac{1}{12}$), such that

$$
\lim_{k \to \infty} k^{2/d} \, e_k^2(\rho) = Q_2(d) \left( \int_{\mathbb{R}^d} \rho(y)^{\frac{d}{d + 2}}\,dy \right)^{\frac{d + 2}{d}}.
$$

(Separately, Graf–Luschgy Theorem 7.5 shows that the empirical measures of asymptotically optimal $k$-point quantizers converge weakly to the probability measure with density proportional to $\rho(y)^{d/(d+2)}$.)

## Depends on

- [Centroidal Voronoi tessellation and quantization energy](centroidal-voronoi-tessellation-and-energy.md)

## Proof depends on

- [Centroidal Voronoi tessellation and quantization energy](centroidal-voronoi-tessellation-and-energy.md)

## Expansion

A complete breakdown of this frontier node should separate the following sub-results:

1. Existence and finiteness of the uniform-cube quantization constant $Q_2(d) = \lim_{k\to\infty} k^{2/d} e_k^2(\mathbf{1}_{[0,1]^d})$ by subadditivity over dyadic cube partitions.
2. Extension to piecewise-constant step densities via optimal cell-count allocation $k_j \propto |C_j|\rho_j^{d/(d+2)}$ using Hölder's inequality.
3. Approximation of general densities $\rho \in L^1(\mathbb{R}^d)$ with finite $(2 + \delta)$-moment by compactly supported step densities, controlling tail contributions (Graf–Luschgy 2000, Chapter II, Section 6).
4. Explicit evaluation $Q_2(1) = 1/12$ on the unit interval.

## Sources

- [S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*, Lecture Notes in Mathematics 1730, Springer, 2000](https://doi.org/10.1007/bfb0103945), Chapter II, Section 6, Theorem 6.2 and Section 7, Theorem 7.5.
- [P. L. Zador, *Asymptotic quantization error of continuous signals and the quantization dimension*, IEEE Trans. Inform. Theory 28(2) (1982), 139–149](https://doi.org/10.1109/tit.1982.1056490), Section II, Theorem 1.
