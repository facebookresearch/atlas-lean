# Hydrodynamic limit of Dyson Brownian motion and free convolution

As $N \to \infty$, the empirical eigenvalue measure $\mu_t^{(N)}$ of Dyson Brownian motion converges almost surely to the deterministic free additive convolution $\mu_0 \boxplus \sigma_{\sqrt{t}}$, whose Stieltjes transform solves complex Burgers' equation.

Fix $\beta \ge 1$ and $T > 0$. Let $\lambda^{(N)}(t)$ be $N$-particle Dyson Brownian motion started from $\lambda^{(N)}(0) \in \overline{\Delta_N}$, where the initial configurations satisfy $\sup_{N} \frac{1}{N}\sum_{i=1}^N \log\bigl(\lambda_i^{(N)}(0)^2 + 1\bigr) < \infty$ and the initial empirical measures $\mu_0^{(N)} = N^{-1}\sum_{i=1}^N \delta_{\lambda_i^{(N)}(0)}$ converge weakly to a compactly supported probability measure $\mu_0$ on $\mathbb{R}$. Then as $N \to \infty$, the measure-valued empirical spectral measure process $t \mapsto \mu_t^{(N)}$ converges almost surely in $C([0, T], \mathcal{P}(\mathbb{R}))$ to the deterministic flow $\mu_t = \mu_0 \boxplus \sigma_{\sqrt{t}}$ (free additive convolution with the semicircle law of variance $t$), whose Stieltjes transform $m_t(z)$ solves the complex inviscid Burgers equation

$$
\partial_t m_t(z) = m_t(z)\, \partial_z m_t(z), \qquad z \in \mathbb{C}_+,\; t > 0.
$$

## Depends on

- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](dyson-non-collision-and-matrix-brownian-motion.md)
- [Free additive convolution and additivity of the analytic $R$-transform](../../free-probability/free-convolution-and-asymptotic-freeness/free-additive-convolution-and-r-transform-additivity.md)

## Proof depends on

- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Multidimensional Itô formula and covariation](../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)
- [Stieltjes–Perron inversion and the weak-convergence criterion](stieltjes-perron-inversion-and-weak-convergence.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](dyson-non-collision-and-matrix-brownian-motion.md)
- [Free additive convolution and additivity of the analytic $R$-transform](../../free-probability/free-convolution-and-asymptotic-freeness/free-additive-convolution-and-r-transform-additivity.md)

## Expansion

Decompose the hydrodynamic limit into three steps following Anderson–Guionnet–Zeitouni Section 4.3:
1. **Itô formula for empirical Stieltjes transforms:** apply Itô's formula to $m_t^{(N)}(z) = N^{-1} \sum_i (\lambda_i(t) - z)^{-1}$ to isolate the Burgers drift $m_t^{(N)}(z) \partial_z m_t^{(N)}(z)$, the $O(N^{-1})$ vanishing correction, and an $O(N^{-1/2})$ martingale.
2. **Tightness in $C([0, T], \mathcal{P}(\mathbb{R}))$:** bound the martingale via BDG/Doob and control high-energy tails of $\mu_t^{(N)}$ using the Lyapunov function $\sum \lambda_i^2$.
3. **Uniqueness via method of characteristics:** show every subsequential limit solves the characteristic equation $m_t(z) = m_0(z + t m_t(z))$, uniquely identifying $\mu_0 \boxplus \sigma_{\sqrt{t}}$.

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 4, Section 4.3, Proposition 4.3.10 and Corollary 4.3.11.
- P. Biane, *Processes with free increments*, Math. Z. 227 (1998), 143–174, [Springer](https://doi.org/10.1007/PL00004363).
