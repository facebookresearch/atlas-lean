# Local saddle expansion at a partial intersection

Let $p$ be a transverse intersection with $1\le k<d$ ordered divisors. In the mixed chart suppose $F=P/\prod_{j=1}^kQ_j^{m_j}$ near $p$, with positive integers $m_1,\dots,m_k$ and holomorphic $P$ satisfying $P(p)\ne0$. Write $S=\{Q_1=\cdots=Q_k=0\}$ and let $z(\theta)$ be its chart restricted to $z_{\pi_j}=p_{\pi_j}e^{i\theta_j}$ for $\theta$ in a small compact neighbourhood $N$ of $0$ in $\mathbb R^{d-k}$. Use increasing angles to orient this tangential patch $\gamma$. Fix an $\ell^1$-unit direction $\rho$, take $r=\lambda\rho\in\mathbb Z^d$, $\lambda\to\infty$, and use the phase $\phi(\theta)=\sum_{l=1}^d\rho_l\log(z_l(\theta)/p_l)$ with the logarithms zero at $\theta=0$.

Assume $p$ is stationary for the height on $S$, $\operatorname{Re}\phi>0$ on $N\setminus\{0\}$, and the complex $(d-k)\times(d-k)$ Hessian $D^2\phi(0)$ in angular coordinates is nonsingular. On the normal-first lift of the product of the normal circles and $\gamma$, the integral of $F(z)z^{-r-\mathbf 1}dz/(2\pi i)^d$ has an additive expansion of the form

$$p^{-r}\lambda^{\sum_{j=1}^k(m_j-1)-(d-k)/2}\sum_{e\ge0} c_e\lambda^{-e}.$$

That is, retaining indices $0\le e<L$ leaves an error bounded by a constant times $|p^{-r}|\lambda^{\sum_j(m_j-1)-(d-k)/2-L}$ for each $L\ge1$. The expansion is for the specified local contour, not for Laurent coefficients.



## Expansion


The normal-first contour integral reduces exactly to an angular integral with amplitude polynomial in $\lambda$. The remaining step is to apply the Gaussian saddle expansion to each fixed coefficient of that polynomial and collect the powers of $\lambda$ with an additive remainder bound.

## Depends on

- [Mixed coordinates for transverse divisors](mixed-coordinates-for-transverse-divisors.md)
- [Directional logarithmic height](../smooth-point-asymptotics/directional-logarithmic-height.md)

## Proof depends on

- [Normal torus integral at transverse poles](normal-torus-integral-at-transverse-poles.md)
- [Gaussian expansion at a complex stationary saddle](../smooth-point-asymptotics/stationary-saddle-gaussian-expansion.md)
- [Polynomial angular amplitude at a partial intersection](polynomial-angular-amplitude-at-a-partial-intersection.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §10.2, Theorem 10.15, the powers in (10.7) and the proof via the angular integral, printed pp. 317–318; §8.4.1, (8.6) and Lemma 8.21, printed pp. 254–256; §5.1, Theorem 5.2 in its normalized stationary case, printed pp. 131–132. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=318).
