# Wigner's semicircle law via the Stieltjes transform and Schur complement

For Hermitian Wigner matrices $W_N / \sqrt{N}$ whose independent upper-triangular entries have mean $0$, variance $1$, and satisfy a Lindeberg condition, the empirical spectral measure converges weakly in probability to the semicircle law via the resolvent equation.

For each $N \ge 1$, let $W_N = (X_{ij})_{1 \le i, j \le N}$ be an $N \times N$ Hermitian random matrix with independent upper-triangular entries $(X_{ij})_{i \le j}$ satisfying $\mathbb{E}[X_{ij}] = 0$, $\mathbb{E}[|X_{ij}|^2] = 1$ for $i < j$, $\sup_i \mathbb{E}[|X_{ii}|^2] < \infty$, and the uniform Lindeberg condition

$$
\lim_{N \to \infty} \frac{1}{N^2} \sum_{i,j=1}^N \mathbb{E}\bigl[|X_{ij}|^2 \mathbf{1}_{\{|X_{ij}| > \eta \sqrt{N}\}}\bigr] = 0
$$

for every $\eta > 0$. Let $\mu_N$ be the empirical spectral measure of $N^{-1/2} W_N$ and let $m_N(z) = N^{-1} \operatorname{tr}((N^{-1/2} W_N - zI)^{-1})$ be its Stieltjes transform for $z \in \mathbb{C}_+$. Then for every $z \in \mathbb{C}_+$, $m_N(z)$ converges in probability to the unique solution $m_\sigma(z)$ with $\operatorname{Im} m_\sigma(z) > 0$ of the quadratic fixed-point equation

$$
m_\sigma(z)^2 + z\, m_\sigma(z) + 1 = 0, \qquad m_\sigma(z) = \frac{-z + \sqrt{z^2 - 4}}{2},
$$

taking the analytic branch of $\sqrt{z^2 - 4}$ on $\mathbb{C} \setminus [-2, 2]$ asymptotic to $z$ as $|z| \to \infty$ (so $m_\sigma(z) \sim -1/z$), which is the Stieltjes transform of the semicircle distribution $\sigma$. Consequently, $\mu_N \to \sigma$ weakly in probability (and almost surely when the entries are drawn from a fixed infinite array with finite variance, which is [Wigner's semicircle law](../wigner-semicircle.md) in the i.i.d. case).

## Depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Wigner's semicircle law](../wigner-semicircle.md)
- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)

## Proof depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Concentration of linear spectral statistics](../concentration-trace-lipschitz.md)
- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)
- [Stieltjes–Perron inversion and the weak-convergence criterion](stieltjes-perron-inversion-and-weak-convergence.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 2, Section 2.4 (the proof of Wigner's Theorem 2.1.1 by Stieltjes transforms, Subsections 2.4.1 and 2.4.2).
- Z. Bai and J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed., Springer Series in Statistics, Springer (2010), [Springer](https://link.springer.com/book/10.1007/978-1-4419-0661-8), Chapter 2, Theorem 2.5 and Section 2.4.
